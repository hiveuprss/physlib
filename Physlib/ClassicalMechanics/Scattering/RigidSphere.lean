/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!

# Scattering off a perfectly rigid sphere

## i. Overview

A particle moving in a straight line with impact parameter `b` strikes a perfectly rigid sphere
of radius `a` (when `b ≤ a`) and is reflected elastically: the angle of reflection equals the
angle of incidence `φ₀`, measured from the normal at the point of impact, and `sin φ₀ = b / a`.
The particle is therefore deflected through the scattering angle `χ = π - 2 φ₀`. Inverting,
the impact parameter that produces the scattering angle `χ ∈ [0, π]` is `b = a cos (χ / 2)`.

The differential cross section for scattering into angles between `χ` and `χ + dχ` is
`dσ = 2π b |db/dχ| dχ`, which here is `(π a² / 2) sin χ dχ`. Per unit solid angle
`dΩ = 2π sin χ dχ` this is the constant `a² / 4`: the scattering is isotropic. Integrating over
all angles gives the total cross section `π a²`, the geometric cross section of the sphere.

## ii. Key results

- `RigidSphere.scatteringAngle` is the deflection `π - 2 arcsin (b / a)` of a particle with
  impact parameter `b`, and `RigidSphere.impactParameter χ = a cos (χ / 2)` inverts it
  (`scatteringAngle_impactParameter`, `impactParameter_scatteringAngle`).
- `RigidSphere.differentialCrossSection_eq`: `dσ/dχ = (π a² / 2) sin χ`.
- `RigidSphere.differentialCrossSection_div_solidAngle`: `dσ/dΩ = a² / 4`, independent of the
  angle.
- `RigidSphere.integral_differentialCrossSection`: the total cross section is `π a²`.

## iii. Table of contents

- A. The rigid sphere
- B. The scattering angle and the impact parameter
- C. The differential cross section
- D. The total cross section

## iv. References

* Landau and Lifshitz, Mechanics, page 50, Section 18, Problem 1. [ref: landau_mechanics]
-/

@[expose] public section

namespace ClassicalMechanics

open Real

/-!

## A. The rigid sphere

-/

/-- A perfectly rigid sphere of radius `a > 0`, off which point particles scatter elastically. -/
structure RigidSphere where
  /-- The radius of the sphere. -/
  a : ℝ
  a_pos : 0 < a

namespace RigidSphere

variable (S : RigidSphere)

/-!

## B. The scattering angle and the impact parameter

A particle with impact parameter `0 ≤ b ≤ a` meets the sphere at the angle of incidence
`φ₀ = arcsin (b / a)` from the normal and leaves at the same angle on the other side of it, so
its direction turns through `π - 2 φ₀`.

-/

/-- The scattering angle `χ = π - 2 arcsin (b / a)` of a particle with impact parameter `b`,
  reflected elastically at the angle of incidence `arcsin (b / a)`. -/
noncomputable def scatteringAngle (b : ℝ) : ℝ := π - 2 * arcsin (b / S.a)

/-- The impact parameter `a cos (χ / 2)` of the particles scattered through the angle `χ`. -/
noncomputable def impactParameter (χ : ℝ) : ℝ := S.a * cos (χ / 2)

/-- A head-on particle, `b = 0`, is reflected straight back. -/
@[simp]
lemma scatteringAngle_zero : S.scatteringAngle 0 = π := by
  simp [scatteringAngle]

/-- A grazing particle, `b = a`, is not deflected. -/
@[simp]
lemma scatteringAngle_a : S.scatteringAngle S.a = 0 := by
  simp [scatteringAngle, div_self S.a_pos.ne']
  ring

/-- The impact parameter `a cos (χ / 2)` produces the scattering angle `χ`, for `χ ∈ [0, π]`. -/
lemma scatteringAngle_impactParameter {χ : ℝ} (hχ : χ ∈ Set.Icc 0 π) :
    S.scatteringAngle (S.impactParameter χ) = χ := by
  have h := arccos_eq_pi_div_two_sub_arcsin (cos (χ / 2))
  rw [arccos_cos (by linarith [hχ.1]) (by linarith [hχ.2, pi_pos])] at h
  rw [scatteringAngle, impactParameter, mul_div_cancel_left₀ _ S.a_pos.ne']
  linarith

/-- The particles scattered through the angle `scatteringAngle b` have impact parameter `b`, for
  `0 ≤ b ≤ a`. -/
lemma impactParameter_scatteringAngle {b : ℝ} (hb : b ∈ Set.Icc 0 S.a) :
    S.impactParameter (S.scatteringAngle b) = b := by
  have ha := S.a_pos
  have h0 : -1 ≤ b / S.a := by
    rw [le_div_iff₀ ha]; linarith [hb.1]
  have h1 : b / S.a ≤ 1 := by
    rw [div_le_iff₀ ha]; linarith [hb.2]
  rw [impactParameter, scatteringAngle, show (π - 2 * arcsin (b / S.a)) / 2 =
    π / 2 - arcsin (b / S.a) by ring, cos_pi_div_two_sub, sin_arcsin h0 h1]
  field_simp

/-- The impact parameter `a cos (χ / 2)` has derivative `-(a / 2) sin (χ / 2)` in the scattering
  angle. -/
lemma hasDerivAt_impactParameter (χ : ℝ) :
    HasDerivAt S.impactParameter (-(S.a / 2) * sin (χ / 2)) χ := by
  have := ((hasDerivAt_id' χ).div_const 2).cos.const_mul S.a
  exact this.congr_deriv (by ring)

/-!

## C. The differential cross section

The particles scattered into the angles between `χ` and `χ + dχ` are those whose impact
parameters lie between `b (χ)` and `b (χ + dχ)`, a ring of area `2π b |db/dχ| dχ`.

-/

/-- The differential cross section `dσ/dχ = 2π b(χ) |db/dχ|` of the rigid sphere, per unit
  scattering angle. -/
noncomputable def differentialCrossSection (χ : ℝ) : ℝ :=
  2 * π * S.impactParameter χ * |deriv S.impactParameter χ|

/-- The differential cross section of the rigid sphere is `(π a² / 2) sin χ` for
  `χ ∈ [0, π]`. -/
lemma differentialCrossSection_eq {χ : ℝ} (hχ : χ ∈ Set.Icc 0 π) :
    S.differentialCrossSection χ = π * S.a ^ 2 / 2 * sin χ := by
  have ha := S.a_pos
  have hs : 0 ≤ sin (χ / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hχ.1]) (by linarith [hχ.2, pi_pos])
  rw [differentialCrossSection, (S.hasDerivAt_impactParameter χ).deriv, impactParameter,
    abs_of_nonpos (by nlinarith), show χ = 2 * (χ / 2) by ring, sin_two_mul]
  ring_nf

/-- Per unit solid angle `dΩ = 2π sin χ dχ` the cross section is the constant `a² / 4`: a rigid
  sphere scatters isotropically. -/
lemma differentialCrossSection_div_solidAngle {χ : ℝ} (hχ : χ ∈ Set.Ioo 0 π) :
    S.differentialCrossSection χ / (2 * π * sin χ) = S.a ^ 2 / 4 := by
  have hs : sin χ ≠ 0 := (sin_pos_of_pos_of_lt_pi hχ.1 hχ.2).ne'
  rw [S.differentialCrossSection_eq (Set.Ioo_subset_Icc_self hχ)]
  field_simp
  ring

/-!

## D. The total cross section

-/

/-- The total cross section of a rigid sphere, the integral of the differential cross section over
  all scattering angles, is its geometric cross section `π a²`. -/
lemma integral_differentialCrossSection :
    ∫ χ in (0 : ℝ)..π, S.differentialCrossSection χ = π * S.a ^ 2 := by
  rw [intervalIntegral.integral_congr (g := fun χ => π * S.a ^ 2 / 2 * sin χ) fun χ hχ =>
    S.differentialCrossSection_eq (by rwa [Set.uIcc_of_le pi_pos.le] at hχ),
    intervalIntegral.integral_const_mul, integral_sin, cos_pi, cos_zero]
  ring

end RigidSphere

end ClassicalMechanics
