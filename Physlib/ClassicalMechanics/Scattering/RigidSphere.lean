/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
/-!

# Scattering off a perfectly rigid sphere

## i. Overview

A particle moving in a straight line with impact parameter `b` strikes a perfectly rigid sphere
of radius `a` (when `b ≤ a`) and is reflected elastically: the angle of reflection equals the
angle of incidence `φ₀`, measured from the normal at the point of impact, and `sin φ₀ = b / a`.
The particle is therefore deflected through the scattering angle `χ = π - 2 φ₀`. Inverting,
the impact parameter that produces the scattering angle `χ ∈ [0, π]` is `b = a cos (χ / 2)`.
As the impact parameter grows from `0` to `a` the scattering angle falls strictly from `π` to
`0`, and every angle in `[0, π]` occurs. The final section derives the scattering angle from the
reflection law itself: in the plane of the scattering, the reflected velocity is the mirror
reflection of the incoming velocity in the tangent line to the sphere at the point of impact,
and the angle between the two velocities is `χ`.

The differential cross section for scattering into angles between `χ` and `χ + dχ` is
`dσ = 2π b |db/dχ| dχ`, which here is `(π a² / 2) sin χ dχ`. Per unit solid angle
`dΩ = 2π sin χ dχ` this is the constant `a² / 4`: the scattering is isotropic. Integrating over
all angles gives the total cross section `π a²`, the geometric cross section of the sphere.

## ii. Key results

- `RigidSphere.scatteringAngle` is the deflection `π - 2 arcsin (b / a)` of a particle with
  impact parameter `b`, and `RigidSphere.impactParameter χ = a cos (χ / 2)` inverts it
  (`scatteringAngle_impactParameter`, `impactParameter_scatteringAngle`).
- `RigidSphere.strictAntiOn_scatteringAngle`: the scattering angle decreases strictly as the
  impact parameter goes from `0` to `a`, and `RigidSphere.image_scatteringAngle` shows that its
  range is all of `[0, π]`.
- `RigidSphere.angle_incomingVelocity_reflectedVelocity`: the angle between the incoming velocity
  and the velocity after mirror reflection at the sphere, `reflectedVelocity v b`, is
  `scatteringAngle b`, for `0 ≤ b ≤ a` and speed `v > 0`.
- `RigidSphere.differentialCrossSection_eq`: `dσ/dχ = (π a² / 2) sin χ`.
- `RigidSphere.differentialCrossSection_div_solidAngle`: `dσ/dΩ = a² / 4`, independent of the
  angle.
- `RigidSphere.integral_differentialCrossSection`: the total cross section is `π a²`.

## iii. Table of contents

- A. The rigid sphere
- B. The scattering angle and the impact parameter
- C. The differential cross section
- D. The total cross section
- E. The scattering angle from the reflection law

## iv. References

* Landau and Lifshitz, Mechanics, page 50, Section 18, Problem 1. [ref: landau_mechanics]
-/

@[expose] public section

namespace ClassicalMechanics

open Real InnerProductGeometry InnerProductSpace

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

This is the reflection law in angle form; section E derives it from the reflection of the
velocity vector at the sphere. As the impact parameter grows from `0` to `a`, the scattering
angle falls strictly from `π` to `0`, and every angle between them occurs.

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

/-- The scattering angle, as a function of the impact parameter, decreases strictly on `[0, a]`:
  the more off-centre the particle, the less it is deflected. -/
lemma strictAntiOn_scatteringAngle : StrictAntiOn S.scatteringAngle (Set.Icc 0 S.a) := by
  intro b₁ hb₁ b₂ hb₂ h
  have ha := S.a_pos
  have h₁ : -1 ≤ b₁ / S.a := by rw [le_div_iff₀ ha]; linarith [hb₁.1]
  have h₁' : b₁ / S.a ≤ 1 := by rw [div_le_iff₀ ha]; linarith [hb₁.2]
  have h₂ : b₂ / S.a ≤ 1 := by rw [div_le_iff₀ ha]; linarith [hb₂.2]
  have hlt : b₁ / S.a < b₂ / S.a := by gcongr
  have := strictMonoOn_arcsin (Set.mem_Icc.mpr ⟨h₁, h₁'⟩) (Set.mem_Icc.mpr ⟨h₁.trans hlt.le, h₂⟩)
    hlt
  simp only [scatteringAngle]
  linarith

/-- The scattering angle of a particle with impact parameter `0 ≤ b ≤ a` lies in `[0, π]`. -/
lemma scatteringAngle_mem_Icc {b : ℝ} (hb : b ∈ Set.Icc 0 S.a) :
    S.scatteringAngle b ∈ Set.Icc 0 π := by
  have ha := S.a_pos
  have h0 : 0 ≤ arcsin (b / S.a) := by
    rw [← arcsin_zero]
    exact arcsin_le_arcsin (div_nonneg hb.1 S.a_pos.le)
  have h1 : arcsin (b / S.a) ≤ π / 2 := by
    rw [← arcsin_one]
    refine arcsin_le_arcsin ?_
    rw [div_le_iff₀ ha]; linarith [hb.2]
  simp only [scatteringAngle]
  constructor <;> linarith

/-- Every angle in `[0, π]` is the scattering angle of some impact parameter in `[0, a]`: the
  range of the scattering angle is `[0, π]`. -/
lemma image_scatteringAngle : S.scatteringAngle '' Set.Icc 0 S.a = Set.Icc 0 π := by
  refine Set.Subset.antisymm (fun χ ⟨b, hb, h⟩ => h ▸ S.scatteringAngle_mem_Icc hb) fun χ hχ => ?_
  refine ⟨S.impactParameter χ, ?_, S.scatteringAngle_impactParameter hχ⟩
  exact ⟨mul_nonneg S.a_pos.le (cos_nonneg_of_mem_Icc ⟨by linarith [hχ.1, pi_pos],
      by linarith [hχ.2, pi_pos]⟩),
    mul_le_of_le_one_right S.a_pos.le (cos_le_one _)⟩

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

/-!

## E. The scattering angle from the reflection law

The scattering angle `χ = π - 2 arcsin (b / a)` of section B is the angle read off the mirror
reflection of the particle at the sphere. The scattering takes place in a plane containing the
particle's trajectory and the centre of the sphere, modelled as `EuclideanSpace ℝ (Fin 2)`. The
particle moves in the `+x` direction at height `b`, so it meets the sphere at
`(-√(a² - b²), b)`. At that point the outward normal is the radial direction, and the reflected
velocity is the reflection of the incoming velocity in the tangent line. Its angle with the
incoming velocity, Mathlib's `InnerProductGeometry.angle`, is `scatteringAngle b`.

-/

/-- The plane of the scattering: the particle's trajectory and the centre of the sphere lie in
  it, and it is modelled as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The incoming velocity of a particle moving in the `+x` direction with speed `v`. -/
noncomputable def incomingVelocity (v : ℝ) : Plane := v • EuclideanSpace.single 0 1

/-- The point at which a particle with impact parameter `b` first meets the sphere. -/
noncomputable def impactPoint (b : ℝ) : Plane :=
  !₂[-√(S.a ^ 2 - b ^ 2), b]

/-- The outward normal to the sphere at the point of impact. -/
noncomputable def impactNormal (b : ℝ) : Plane := S.a⁻¹ • S.impactPoint b

/-- The velocity of a particle with incoming speed `v` and impact parameter `b` after elastic
  reflection at the sphere: the mirror reflection of the incoming velocity in the tangent line
  to the sphere at the point of impact, the orthogonal complement of the normal. -/
noncomputable def reflectedVelocity (v b : ℝ) : Plane :=
  (ℝ ∙ S.impactNormal b).orthogonal.reflection (incomingVelocity v)

/-- The point of impact lies on the sphere, for `0 ≤ b ≤ a`. -/
lemma norm_impactPoint {b : ℝ} (hb : b ∈ Set.Icc 0 S.a) : ‖S.impactPoint b‖ = S.a := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, impactPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, neg_sq]
  rw [Real.sq_sqrt (by nlinarith [hb.1, hb.2, S.a_pos])]
  rw [show S.a ^ 2 - b ^ 2 + b ^ 2 = S.a ^ 2 by ring, Real.sqrt_sq S.a_pos.le]

/-- The outward normal at the point of impact is a unit vector, for `0 ≤ b ≤ a`. -/
lemma norm_impactNormal {b : ℝ} (hb : b ∈ Set.Icc 0 S.a) : ‖S.impactNormal b‖ = 1 := by
  rw [impactNormal, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos S.a_pos,
    S.norm_impactPoint hb, inv_mul_cancel₀ S.a_pos.ne']

/-- The reflection law in coordinates: the reflected velocity is the incoming velocity minus
  twice its component along the normal. -/
lemma reflectedVelocity_eq {b : ℝ} (hb : b ∈ Set.Icc 0 S.a) (v : ℝ) :
    S.reflectedVelocity v b = incomingVelocity v -
      (2 * ⟪S.impactNormal b, incomingVelocity v⟫_ℝ) • S.impactNormal b := by
  have hn : ‖S.impactNormal b‖ ^ 2 = 1 := by rw [S.norm_impactNormal hb, one_pow]
  rw [reflectedVelocity, Submodule.reflection_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, hn]
  module

/-- The component of the incoming velocity along the outward normal. -/
lemma inner_impactNormal_incomingVelocity (v b : ℝ) :
    ⟪S.impactNormal b, incomingVelocity v⟫_ℝ = -(v / S.a) * √(S.a ^ 2 - b ^ 2) := by
  rw [impactNormal, impactPoint, incomingVelocity, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_right]
  simp only [Fin.isValue, Matrix.cons_val_zero, conj_trivial, mul_neg, one_mul, neg_mul, neg_inj]
  ring

/-- The reflected velocity of a particle with impact parameter `b ∈ [0, a]`:
  `v (2 (b/a)² - 1, 2 (b/a) √(a² - b²)/a)`. -/
lemma reflectedVelocity_eq_smul {b : ℝ} (hb : b ∈ Set.Icc 0 S.a) (v : ℝ) :
    S.reflectedVelocity v b =
      v • !₂[2 * (b / S.a) ^ 2 - 1, 2 * (b / S.a) * (√(S.a ^ 2 - b ^ 2) / S.a)] := by
  have ha := S.a_pos
  have hab : 0 ≤ S.a ^ 2 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have hs2 : √(S.a ^ 2 - b ^ 2) ^ 2 = S.a ^ 2 - b ^ 2 := Real.sq_sqrt hab
  rw [S.reflectedVelocity_eq hb, S.inner_impactNormal_incomingVelocity]
  ext i
  fin_cases i
  all_goals simp [incomingVelocity, impactNormal, impactPoint]; field_simp
  linear_combination (-2 * v) * hs2

/-- The incoming velocity has speed `|v|`. -/
lemma norm_incomingVelocity (v : ℝ) : ‖incomingVelocity v‖ = |v| := by
  rw [incomingVelocity, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

/-- The reflection is elastic: the reflected velocity has the same speed `|v|`, for
  `b ∈ [0, a]`. -/
lemma norm_reflectedVelocity {b : ℝ} (hb : b ∈ Set.Icc 0 S.a) (v : ℝ) :
    ‖S.reflectedVelocity v b‖ = |v| := by
  have ha := S.a_pos
  have hab : 0 ≤ S.a ^ 2 - b ^ 2 := by nlinarith [hb.1, hb.2]
  have hs2 : √(S.a ^ 2 - b ^ 2) ^ 2 = S.a ^ 2 - b ^ 2 := Real.sq_sqrt hab
  have hunit : (2 * (b / S.a) ^ 2 - 1) ^ 2 + (2 * (b / S.a) * (√(S.a ^ 2 - b ^ 2) / S.a)) ^ 2
      = 1 := by
    field_simp [ha.ne']
    linear_combination (4 * b ^ 2) * hs2
  rw [S.reflectedVelocity_eq_smul hb, norm_smul, Real.norm_eq_abs, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    sq_abs]
  rw [hunit]
  simp

/-- **The scattering angle from the reflection law.** The angle between the incoming and the
  reflected velocity of a particle with impact parameter `b ∈ [0, a]` and speed `v > 0` is
  `scatteringAngle b = π - 2 arcsin (b / a)`. -/
lemma angle_incomingVelocity_reflectedVelocity {b : ℝ} (hb : b ∈ Set.Icc 0 S.a) {v : ℝ}
    (hv : 0 < v) :
    angle (incomingVelocity v) (S.reflectedVelocity v b) = S.scatteringAngle b := by
  have ha := S.a_pos
  have hcos : cos (angle (incomingVelocity v) (S.reflectedVelocity v b)) =
      cos (S.scatteringAngle b) := by
    rw [cos_angle, norm_incomingVelocity, S.norm_reflectedVelocity hb, abs_of_pos hv,
      S.reflectedVelocity_eq_smul hb, scatteringAngle, Real.cos_pi_sub, Real.cos_two_mul',
      Real.sin_arcsin (by rw [le_div_iff₀ ha]; linarith [hb.1])
        (by rw [div_le_iff₀ ha]; linarith [hb.2])]
    simp only [incomingVelocity, PiLp.inner_apply, Fin.sum_univ_two,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Matrix.cons_val_zero]
    simp only [↓reduceIte, mul_one, RCLike.inner_apply, conj_trivial, Fin.isValue, one_ne_zero,
      mul_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, neg_sub]
    have hsa : sin (arcsin (b / S.a)) = b / S.a :=
      Real.sin_arcsin (by rw [le_div_iff₀ ha]; linarith [hb.1])
        (by rw [div_le_iff₀ ha]; linarith [hb.2])
    have hpy := Real.sin_sq_add_cos_sq (arcsin (b / S.a))
    rw [hsa] at hpy
    field_simp at hpy ⊢
    linarith

  have h1 := angle_nonneg (incomingVelocity v) (S.reflectedVelocity v b)
  have h2 := angle_le_pi (incomingVelocity v) (S.reflectedVelocity v b)
  have h3 := S.scatteringAngle_mem_Icc hb
  exact Real.injOn_cos ⟨h1, h2⟩ ⟨h3.1, h3.2⟩ hcos

end RigidSphere

end ClassicalMechanics
