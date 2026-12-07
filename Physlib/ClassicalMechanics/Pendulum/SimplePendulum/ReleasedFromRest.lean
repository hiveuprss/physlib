/-
Copyright (c) 2026 Rithwik Ranganathan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rithwik Ranganathan
-/
module

public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.SmallAngle
/-!

# The simple pendulum released from rest

## i. Overview

This module collects what is known about the simple pendulum released from rest at an angle
`θ₀`, across both the exact nonlinear dynamics and the small-angle approximation.

For the exact equation of motion, this module carries out the first steps of the identification
of `SimplePendulum.periodFormula` with the actual period of the nonlinear pendulum, completed in
`Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`. The classical
argument (Landau & Lifshitz, §11, Problem 1) starts from the energy first integral: multiplying
the equation of motion by the angular velocity and integrating once, using energy conservation,
gives `θ̇² = (2g/ℓ)(cos θ - cos θ₀)` along a solution released from rest at the angle `θ₀`. That
identity follows from energy conservation and the initial data. When `|θ₀| < π`, it combines
with continuity to show that `|θ| ≤ |θ₀|` at all times, with equality exactly when the angular
velocity vanishes. When `0 < θ₀ < π`, the angular acceleration `-ω² sin θ` is negative while the
angle is positive, so the descent from `θ₀` is strictly monotone and reaches the bottom `θ = 0`
in finite time; the first such time is the quarter period, characterized here as a first hitting
time. Changing variables from time to angle along this descent turns the quarter period into
the definite integral `√(ℓ/(2g)) ∫ θ in 0..θ₀, (cos θ - cos θ₀)^(-1/2)`. The module `PeriodFormula`
evaluates this integral and shows that the motion is periodic with period `periodFormula θ₀`.

For the small-angle approximation, this module also records the linearized motion released from
rest, the cosine `θ₀ cos (ω t)`: its identification with the small-angle trajectory of the
corresponding initial data, its initial angle and vanishing initial angular velocity, and its
dynamics — satisfying the linearized equation of motion and being periodic with the small-angle
period.

## ii. Key results

- `SimplePendulum.inertia_mul_sq_deriv_eq_of_isSolution_of_deriv_zero`: along a solution `θ` of
  the exact equation of motion with `θ 0 0 = θ₀` and released from rest,
  `I θ̇² = 2 m g ℓ (cos θ - cos θ₀)` at every instant.
- `SimplePendulum.sq_deriv_eq_of_isSolution_of_deriv_zero`: the same identity with the mass and
  moment of inertia cancelled, `θ̇² = 2 ω² (cos θ - cos θ₀)`.
- `SimplePendulum.sq_deriv_eq_of_isSolution_of_deriv_zero'`: the classical form,
  `θ̇² = (2 g / ℓ) (cos θ - cos θ₀)`.
- `SimplePendulum.abs_angle_le_abs_initial_of_isSolution_of_deriv_zero` bounds the absolute angle
  by its initial value when `|θ₀| < π`.
- `SimplePendulum.deriv_eq_zero_iff_abs_angle_eq_abs_initial` characterizes zero angular velocity
  by equality in that bound.
- `SimplePendulum.strictAntiOn_velocity_of_forall_pos_of_isSolution_of_deriv_zero`,
  `SimplePendulum.deriv_neg_of_forall_pos_of_isSolution_of_deriv_zero` and
  `SimplePendulum.strictAntiOn_angle_of_forall_pos_of_isSolution_of_deriv_zero`: released from
  rest at `0 < θ₀ < π`, while the angle stays positive the angular velocity is negative and the
  angle decreases strictly.
- `SimplePendulum.exists_angle_nonpos_of_isSolution_of_deriv_zero`: the descent reaches the
  bottom of the swing in finite time.
- `SimplePendulum.quarterPeriod` is the first nonnegative time at which the angle vanishes;
  `SimplePendulum.isLeast_quarterPeriod`, `SimplePendulum.quarterPeriod_pos`,
  `SimplePendulum.angle_quarterPeriod`, `SimplePendulum.angle_pos_of_lt_quarterPeriod` and
  `SimplePendulum.quarterPeriod_eq_of_forall_pos` characterize it as the first hitting time of
  `θ = 0`, `SimplePendulum.strictAntiOn_angle_quarterPeriod` and
  `SimplePendulum.deriv_neg_of_mem_Ioc_quarterPeriod` record the monotone descent up to it, and
  `SimplePendulum.deriv_quarterPeriod` the angular velocity `-2 ω sin (θ₀/2)` at the bottom.
- `SimplePendulum.quarterPeriod_eq_integral`: the quarter period is
  `√(ℓ/(2g)) ∫ θ in 0..θ₀, (cos θ - cos θ₀)^(-1/2)`, by the change of variables from time to angle
  along the descent (`SimplePendulum.image_angle_Ioc_quarterPeriod`,
  `SimplePendulum.abs_deriv_mul_rpow_eq_of_abs_lt`,
  `SimplePendulum.setIntegral_Ico_rpow_eq_quarterPeriod`).
- `SimplePendulum.releasedFromRest` is the small-angle motion released from rest at angle `θ₀`,
  the cosine `θ₀ cos (ω t)`, identified with the small-angle trajectory of the corresponding
  initial data by `releasedFromRest_eq`, with its initial data recorded by
  `releasedFromRest_at_zero` and `releasedFromRest_velocity_at_zero`, and its dynamics by
  `releasedFromRest_linearizedEquationOfMotion` and `releasedFromRest_periodic`.

## iii. Table of contents

- A. The nonlinear motion released from rest
  - A.1. The energy first integral
  - A.2. Amplitude bound and turning points
  - A.3. The descent and the quarter period
  - A.4. The quarter period as a definite integral
- B. The linearized motion released from rest
  - B.1. The motion and its identification with the small-angle trajectory
  - B.2. Initial data and dynamics

## iv. References

- Landau & Lifshitz, Mechanics, 3rd ed., §11, Problem 1 (the quadrature of the energy first
  integral on the descent).
- The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`, for the theorem
  this quadrature is a first step towards.
- The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.SmallAngle`, for the small-angle
  approximation and its solution theory, of which section B is a specialization.

-/

@[expose] public section

namespace ClassicalMechanics
open Real InnerProductSpace Time
open scoped ContDiff

namespace SimplePendulum

variable (S : SimplePendulum)

/-!

## A. The nonlinear motion released from rest

-/

/-!

### A.1. The energy first integral

A solution released from rest at the angle `θ₀` has, at the initial instant, vanishing kinetic
energy and potential energy `m g ℓ (1 - cos θ₀)`; by energy conservation this total is carried
unchanged to every later instant, and reading off the kinetic energy there gives the quadrature.
The computation is the same rearrangement used throughout `SimplePendulum.Basic`, so no new
analytic input is needed here, only the two special values of the energy at time `0`.

-/

/-- Along a solution of the simple pendulum with `θ 0 0 = θ₀` and released from rest,
  `∂ₜ θ 0 = 0`, the energy first integral holds at every instant in the form
  `I θ̇² = 2 m g ℓ (cos θ - cos θ₀)`, with the moment of inertia `I` and the mass `m` not yet
  cancelled. This is read off from energy conservation (`IsSolution.energy_eq`) at the two
  special values of the energy at time `0`: zero kinetic energy and potential energy
  `m g ℓ (1 - cos θ₀)`. -/
lemma inertia_mul_sq_deriv_eq_of_isSolution_of_deriv_zero
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (t : Time) :
    S.inertia * (∂ₜ θ t 0) ^ 2 = 2 * (S.m * S.g * S.ℓ) * (Real.cos (θ t 0) - Real.cos θ₀) := by
  have hE := h.energy_eq t
  simp only [energy_eq, kineticEnergy_eq, potentialEnergy_eq, hv0, hx0, inner_zero_left,
    mul_zero, zero_add] at hE
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial] at hE
  linear_combination 2 * hE

/-- Along a solution of the simple pendulum with `θ 0 0 = θ₀` and released from rest,
  `∂ₜ θ 0 = 0`, the energy first integral holds with the mass cancelled,
  `θ̇² = 2 ω² (cos θ - cos θ₀)`, where `ω = √(g/ℓ)`. -/
lemma sq_deriv_eq_of_isSolution_of_deriv_zero
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (t : Time) :
    (∂ₜ θ t 0) ^ 2 = 2 * S.ω ^ 2 * (Real.cos (θ t 0) - Real.cos θ₀) := by
  have hkey := S.inertia_mul_sq_deriv_eq_of_isSolution_of_deriv_zero h hx0 hv0 t
  have h' : S.inertia * ((∂ₜ θ t 0) ^ 2 - 2 * S.ω ^ 2 * (Real.cos (θ t 0) - Real.cos θ₀)) = 0 := by
    linear_combination hkey - 2 * (Real.cos (θ t 0) - Real.cos θ₀) * S.ω_sq_mul_inertia
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left S.inertia_ne_zero)

/-- Along a solution of the simple pendulum with `θ 0 0 = θ₀` and released from rest,
  `∂ₜ θ 0 = 0`, the energy first integral in the classical `g / ℓ` form:
  `θ̇² = (2 g / ℓ) (cos θ - cos θ₀)`. -/
lemma sq_deriv_eq_of_isSolution_of_deriv_zero'
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (t : Time) :
    (∂ₜ θ t 0) ^ 2 = 2 * (S.g / S.ℓ) * (Real.cos (θ t 0) - Real.cos θ₀) := by
  rw [S.sq_deriv_eq_of_isSolution_of_deriv_zero h hx0 hv0 t, S.ω_sq]

/-!

### A.2. Amplitude bound and turning points

Below the inverted position, the initial energy is smaller than the potential energy at either
angle `±π`. By continuity the angle stays in `(-π, π)`. On this interval the cosine decreases
as the absolute angle increases, so the first integral bounds the absolute angle by its initial
value and determines when the angular velocity vanishes.

-/

/-- A nonlinear pendulum released from rest at an absolute angle less than `π` stays within
  its initial amplitude. -/
lemma abs_angle_le_abs_initial_of_isSolution_of_deriv_zero
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : |θ₀| < π) (t : Time) : |θ t 0| ≤ |θ₀| := by
  have hω : 0 < 2 * S.ω ^ 2 := mul_pos (by norm_num) (pow_pos S.ω_pos 2)
  have hcos (u : Time) : cos θ₀ ≤ cos (θ u 0) := by
    have hsq := sq_nonneg (∂ₜ θ u 0)
    rw [S.sq_deriv_eq_of_isSolution_of_deriv_zero h hx0 hv0 u] at hsq
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsq hω)
  have hcos₀ : -1 < cos θ₀ := by
    simpa only [Real.cos_pi, Real.cos_abs] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ₀) le_rfl hθ₀
  have hcont : Continuous (fun u : Time => |θ u 0|) :=
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp h.contDiff.continuous).abs
  have hangle : |θ t 0| < π := by
    by_contra! ht
    have hmem : π ∈ Set.Icc (|θ 0 0|) (|θ t 0|) :=
      ⟨by simpa only [hx0] using hθ₀.le, ht⟩
    obtain ⟨u, hu⟩ := intermediate_value_univ 0 t hcont hmem
    change |θ u 0| = π at hu
    have hle : cos θ₀ ≤ cos |θ u 0| := by
      simpa only [Real.cos_abs] using hcos u
    rw [hu, Real.cos_pi] at hle
    exact hcos₀.not_ge hle
  apply (Real.strictAntiOn_cos.le_iff_ge
    ⟨abs_nonneg θ₀, hθ₀.le⟩ ⟨abs_nonneg _, hangle.le⟩).mp
  simpa only [Real.cos_abs] using hcos t

/-- For a nonlinear pendulum released from rest at an absolute angle less than `π`, the angular
  velocity vanishes exactly when the absolute angle equals its initial value. -/
lemma deriv_eq_zero_iff_abs_angle_eq_abs_initial
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : |θ₀| < π) (t : Time) :
    ∂ₜ θ t 0 = 0 ↔ |θ t 0| = |θ₀| := by
  have hbound := S.abs_angle_le_abs_initial_of_isSolution_of_deriv_zero h hx0 hv0 hθ₀ t
  have hmem : |θ t 0| ∈ Set.Icc 0 π := ⟨abs_nonneg _, hbound.trans hθ₀.le⟩
  have hω : 2 * S.ω ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ S.ω_ne_zero)
  calc
    ∂ₜ θ t 0 = 0 ↔ (∂ₜ θ t 0) ^ 2 = 0 := sq_eq_zero_iff.symm
    _ ↔ cos (θ t 0) = cos θ₀ := by
      rw [S.sq_deriv_eq_of_isSolution_of_deriv_zero h hx0 hv0 t, mul_eq_zero,
        or_iff_right hω, sub_eq_zero]
    _ ↔ |θ t 0| = |θ₀| := by
      rw [← Real.cos_abs (x := θ t 0), ← Real.cos_abs (x := θ₀)]
      exact ⟨Real.strictAntiOn_cos.injOn hmem ⟨abs_nonneg _, hθ₀.le⟩, congrArg Real.cos⟩

/-!

### A.3. The descent and the quarter period

Released from rest at an angle `θ₀` with `0 < θ₀ < π`, the pendulum descends towards the bottom
of its swing. As long as the angle stays positive it lies in `(0, θ₀]`, by the amplitude bound of
section A.2, so the angular acceleration `-ω² sin θ` is negative there: the angular velocity
decreases strictly from its initial value `0`, it is negative at every positive time of the
descent, and the angle itself decreases strictly. A positive angle for all later times is
therefore impossible: after the time `1` the angular velocity stays below its negative value at
that time, and the mean value theorem drives the angle below zero in finite time. The first time
the angle vanishes is the quarter period, `SimplePendulum.quarterPeriod`, defined as the infimum
of the nonnegative zeros of the angle and characterized below as the first hitting time of the
bottom: it is positive, the angle vanishes there, it is positive strictly before it, and the
descent on `[0, quarterPeriod θ]` is strictly monotone. By the time-reversal symmetry
`SimplePendulum.releasedFromRest_even` the motion released from rest is even in time, and the
period of the libration is four times this time of descent.

`Time` carries only a partial order, so these statements are made about the real curve
`τ ↦ θ ⟨τ⟩ 0`, the angle read along the real line of times, and the quarter period is a real
number. As everywhere in this module the motion is a hypothesis, a solution defined for all
time; such a solution exists for every amplitude (`SimplePendulum.exists_isSolution`), and the
results are restated for it in `SimplePendulum.PeriodFormula`.

-/

/-- Along a solution, the angle read as a curve `τ ↦ θ ⟨τ⟩ 0` on the real line has derivative
  the angular velocity `∂ₜ θ ⟨τ⟩ 0`. -/
lemma hasDerivAt_angle_of_isSolution {θ : Time → EuclideanSpace ℝ (Fin 1)}
    (h : S.IsSolution θ) (τ : ℝ) :
    HasDerivAt (fun σ : ℝ => θ ⟨σ⟩ 0) (∂ₜ θ ⟨τ⟩ 0) τ := by
  have hd := (EuclideanSpace.proj (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt τ
    (hasDerivAt_comp_toRealCLE_symm θ τ (h.contDiff.differentiable (by simp) _))
  exact hd

/-- Along a solution, the angular velocity read as a curve `τ ↦ ∂ₜ θ ⟨τ⟩ 0` on the real line
  has derivative `-ω² sin θ`, by the equation of motion in scalar form. -/
lemma hasDerivAt_velocity_of_isSolution {θ : Time → EuclideanSpace ℝ (Fin 1)}
    (h : S.IsSolution θ) (τ : ℝ) :
    HasDerivAt (fun σ : ℝ => ∂ₜ θ ⟨σ⟩ 0) (-(S.ω ^ 2 * sin (θ ⟨τ⟩ 0))) τ := by
  have hd := (EuclideanSpace.proj (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt τ
    (hasDerivAt_comp_toRealCLE_symm (∂ₜ θ) τ (deriv_differentiable_of_contDiff θ h.contDiff _))
  rw [← eq_neg_of_add_eq_zero_left
    ((S.equationOfMotion_iff_scalar θ).mp h.equationOfMotion ⟨τ⟩)]
  exact hd

/-- For a pendulum released from rest at an angle `θ₀` with `|θ₀| < π`, if the angle is positive
  at every time in `(a, b)` then the angular velocity decreases strictly on `[a, b]`: there the
  angle lies in `(0, |θ₀|]`, by the amplitude bound, so the angular acceleration `-ω² sin θ` is
  negative. -/
lemma strictAntiOn_velocity_of_forall_pos_of_isSolution_of_deriv_zero
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : |θ₀| < π) {a b : ℝ} (hpos : ∀ τ ∈ Set.Ioo a b, 0 < θ ⟨τ⟩ 0) :
    StrictAntiOn (fun σ : ℝ => ∂ₜ θ ⟨σ⟩ 0) (Set.Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun σ _ => (S.hasDerivAt_velocity_of_isSolution h σ).continuousAt.continuousWithinAt)
    fun σ hσ => ?_
  rw [interior_Icc] at hσ
  rw [(S.hasDerivAt_velocity_of_isSolution h σ).deriv, neg_lt_zero]
  have hp := hpos σ hσ
  have hle := S.abs_angle_le_abs_initial_of_isSolution_of_deriv_zero h hx0 hv0 hθ₀ ⟨σ⟩
  rw [abs_of_pos hp] at hle
  exact mul_pos (pow_pos S.ω_pos 2) (sin_pos_of_pos_of_lt_pi hp (hle.trans_lt hθ₀))

/-- For a pendulum released from rest at an angle `θ₀ < π`, if the angle stays positive on
  `[0, T)` then the angular velocity is negative on `(0, T]`: on the descent the angle lies in
  `(0, θ₀]`, where the angular acceleration `-ω² sin θ` is negative, so the angular velocity
  decreases strictly from its initial value `0`. -/
lemma deriv_neg_of_forall_pos_of_isSolution_of_deriv_zero
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) {T : ℝ}
    (hpos : ∀ τ ∈ Set.Ico 0 T, 0 < θ ⟨τ⟩ 0) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 T) :
    ∂ₜ θ ⟨τ⟩ 0 < 0 := by
  have hanti := S.strictAntiOn_velocity_of_forall_pos_of_isSolution_of_deriv_zero h hx0 hv0
    (by rwa [abs_of_pos hθ₀]) fun σ hσ => hpos σ ⟨hσ.1.le, hσ.2⟩
  have h0 : (⟨0⟩ : Time) = 0 := (Time.eq_zero_iff _).2 rfl
  have hlt := hanti ⟨le_rfl, hτ.1.le.trans hτ.2⟩ ⟨hτ.1.le, hτ.2⟩ hτ.1
  simpa only [h0, hv0, PiLp.zero_apply] using hlt

/-- For a pendulum released from rest at an angle `θ₀ < π`, if the angle stays positive on
  `[0, T)` then it decreases strictly on `[0, T]`: the descent is monotone. -/
lemma strictAntiOn_angle_of_forall_pos_of_isSolution_of_deriv_zero
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) {T : ℝ}
    (hpos : ∀ τ ∈ Set.Ico 0 T, 0 < θ ⟨τ⟩ 0) :
    StrictAntiOn (fun σ : ℝ => θ ⟨σ⟩ 0) (Set.Icc 0 T) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 T)
    (fun σ _ => (S.hasDerivAt_angle_of_isSolution h σ).continuousAt.continuousWithinAt)
    fun σ hσ => ?_
  rw [interior_Icc] at hσ
  rw [(S.hasDerivAt_angle_of_isSolution h σ).deriv]
  exact S.deriv_neg_of_forall_pos_of_isSolution_of_deriv_zero h hx0 hv0 hθ₀ hθ₀π hpos
    ⟨hσ.1, hσ.2.le⟩

/-- A pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π` reaches the bottom of its
  swing: at some positive time the angle is not positive. Were it positive for all time, the
  angular velocity would stay below its negative value `v` at the time `1`, and the angle would
  fall at least as fast as `|v|` from then on, eventually below zero. -/
lemma exists_angle_nonpos_of_isSolution_of_deriv_zero
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) :
    ∃ τ : ℝ, 0 < τ ∧ θ ⟨τ⟩ 0 ≤ 0 := by
  by_contra! hall
  have h0 : (⟨0⟩ : Time) = 0 := (Time.eq_zero_iff _).2 rfl
  have hpos (T : ℝ) : ∀ τ ∈ Set.Ico 0 T, 0 < θ ⟨τ⟩ 0 := fun τ hτ => by
    rcases hτ.1.eq_or_lt with h' | h'
    · rw [← h', h0, hx0]
      exact hθ₀
    · exact hall τ h'
  set v := ∂ₜ θ ⟨1⟩ 0 with hv
  have hvneg : v < 0 := S.deriv_neg_of_forall_pos_of_isSolution_of_deriv_zero h hx0 hv0 hθ₀ hθ₀π
    (hpos 1) ⟨one_pos, le_rfl⟩
  set b := 2 + θ ⟨1⟩ 0 / (-v) with hb
  have hb1 : 1 < b := by
    have : 0 < θ ⟨1⟩ 0 / (-v) := div_pos (hall 1 one_pos) (neg_pos.2 hvneg)
    linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun σ : ℝ => θ ⟨σ⟩ 0)
    (fun σ => ∂ₜ θ ⟨σ⟩ 0) hb1
    (fun σ _ => (S.hasDerivAt_angle_of_isSolution h σ).continuousAt.continuousWithinAt)
    (fun σ _ => S.hasDerivAt_angle_of_isSolution h σ)
  have hanti := S.strictAntiOn_velocity_of_forall_pos_of_isSolution_of_deriv_zero h hx0 hv0
    (a := 0) (b := b) (by rwa [abs_of_pos hθ₀]) fun σ hσ => hall σ hσ.1
  have hcv : ∂ₜ θ ⟨c⟩ 0 < v :=
    hanti ⟨zero_le_one, hb1.le⟩ ⟨zero_le_one.trans hc.1.le, hc.2.le⟩ hc.1
  have hbpos := hall b (zero_lt_one.trans hb1)
  have hsub : 0 < b - 1 := sub_pos.2 hb1
  rw [hslope, div_lt_iff₀ hsub] at hcv
  have hkey : θ ⟨1⟩ 0 / (-v) * (-v) = θ ⟨1⟩ 0 := div_mul_cancel₀ _ (neg_ne_zero.2 hvneg.ne)
  nlinarith

/-- The quarter period of a motion `θ` of the pendulum released from rest: the first time
  `τ ≥ 0` at which the angle vanishes, defined as the infimum of the nonnegative zeros of the
  angle. For a solution released from rest at an angle `θ₀` with `0 < θ₀ < π` this infimum is
  attained and positive, and it is the first hitting time of the bottom of the swing
  (`isLeast_quarterPeriod`, `quarterPeriod_eq_of_forall_pos`); it is a quarter of the period
  `periodFormula θ₀` (`SimplePendulum.periodFormula_eq_four_mul_quarterPeriod`). -/
noncomputable def quarterPeriod (θ : Time → EuclideanSpace ℝ (Fin 1)) : ℝ :=
  sInf {τ : ℝ | 0 ≤ τ ∧ θ ⟨τ⟩ 0 = 0}

/-- For a pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π`, the quarter period is
  the least nonnegative time at which the angle vanishes: the set of such times is nonempty, by
  `exists_angle_nonpos_of_isSolution_of_deriv_zero` and the intermediate value theorem, closed,
  by continuity, and bounded below by `0`. -/
lemma isLeast_quarterPeriod
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) :
    IsLeast {τ : ℝ | 0 ≤ τ ∧ θ ⟨τ⟩ 0 = 0} (quarterPeriod θ) := by
  have hcont : Continuous (fun σ : ℝ => θ ⟨σ⟩ 0) :=
    continuous_iff_continuousAt.2 fun σ => (S.hasDerivAt_angle_of_isSolution h σ).continuousAt
  have h0 : (⟨0⟩ : Time) = 0 := (Time.eq_zero_iff _).2 rfl
  obtain ⟨τ₁, hτ₁, hneg⟩ := S.exists_angle_nonpos_of_isSolution_of_deriv_zero h hx0 hv0 hθ₀ hθ₀π
  have hne : {τ : ℝ | 0 ≤ τ ∧ θ ⟨τ⟩ 0 = 0}.Nonempty := by
    have hmem : (0 : ℝ) ∈ Set.Icc (θ ⟨τ₁⟩ 0) (θ ⟨0⟩ 0) := ⟨hneg, by rw [h0, hx0]; exact hθ₀.le⟩
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hτ₁.le hcont.continuousOn hmem
    exact ⟨s, hs.1, hs0⟩
  have hclosed : IsClosed {τ : ℝ | 0 ≤ τ ∧ θ ⟨τ⟩ 0 = 0} :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_eq hcont continuous_const)
  have hbdd : BddBelow {τ : ℝ | 0 ≤ τ ∧ θ ⟨τ⟩ 0 = 0} := ⟨0, fun _ hτ => hτ.1⟩
  exact ⟨hclosed.csInf_mem hne hbdd, fun _ hτ => csInf_le hbdd hτ⟩

/-- For a pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π`, the angle vanishes at
  the quarter period. -/
lemma angle_quarterPeriod
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) :
    θ ⟨quarterPeriod θ⟩ 0 = 0 :=
  (S.isLeast_quarterPeriod h hx0 hv0 hθ₀ hθ₀π).1.2

/-- For a pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π`, the quarter period is
  positive: the angle at time `0` is `θ₀ ≠ 0`. -/
lemma quarterPeriod_pos
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) :
    0 < quarterPeriod θ := by
  obtain ⟨⟨hnn, hzero⟩, _⟩ := S.isLeast_quarterPeriod h hx0 hv0 hθ₀ hθ₀π
  refine hnn.lt_of_ne fun heq => ?_
  have h0 : (⟨quarterPeriod θ⟩ : Time) = 0 := (Time.eq_zero_iff _).2 heq.symm
  rw [h0, hx0] at hzero
  exact hθ₀.ne' hzero

/-- For a pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π`, the angle is positive
  at every time in `[0, quarterPeriod θ)`: an earlier nonpositive value would give, by the
  intermediate value theorem, an earlier zero. -/
lemma angle_pos_of_lt_quarterPeriod
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) {τ : ℝ}
    (hτ : τ ∈ Set.Ico 0 (quarterPeriod θ)) : 0 < θ ⟨τ⟩ 0 := by
  by_contra! hle
  have hcont : Continuous (fun σ : ℝ => θ ⟨σ⟩ 0) :=
    continuous_iff_continuousAt.2 fun σ => (S.hasDerivAt_angle_of_isSolution h σ).continuousAt
  have h0 : (⟨0⟩ : Time) = 0 := (Time.eq_zero_iff _).2 rfl
  have hmem : (0 : ℝ) ∈ Set.Icc (θ ⟨τ⟩ 0) (θ ⟨0⟩ 0) := ⟨hle, by rw [h0, hx0]; exact hθ₀.le⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hτ.1 hcont.continuousOn hmem
  have hQ := (S.isLeast_quarterPeriod h hx0 hv0 hθ₀ hθ₀π).2 ⟨hs.1, hs0⟩
  exact absurd (hQ.trans_lt (hs.2.trans_lt hτ.2)) (lt_irrefl _)

/-- The quarter period is the first hitting time of the bottom of the swing: for a pendulum
  released from rest at an angle `θ₀` with `0 < θ₀ < π`, any positive time `T` at which the
  angle vanishes, the angle being positive on `[0, T)`, is the quarter period. -/
lemma quarterPeriod_eq_of_forall_pos
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) {T : ℝ} (hT : 0 ≤ T)
    (hzero : θ ⟨T⟩ 0 = 0) (hpos : ∀ τ ∈ Set.Ico 0 T, 0 < θ ⟨τ⟩ 0) :
    quarterPeriod θ = T := by
  have hQ := S.isLeast_quarterPeriod h hx0 hv0 hθ₀ hθ₀π
  refine le_antisymm (hQ.2 ⟨hT, hzero⟩) (not_lt.1 fun hlt => ?_)
  exact (hpos _ ⟨hQ.1.1, hlt⟩).ne' hQ.1.2

/-- The descent is monotone: for a pendulum released from rest at an angle `θ₀` with
  `0 < θ₀ < π`, the angle decreases strictly on `[0, quarterPeriod θ]`, from `θ₀` to `0`. -/
lemma strictAntiOn_angle_quarterPeriod
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) :
    StrictAntiOn (fun σ : ℝ => θ ⟨σ⟩ 0) (Set.Icc 0 (quarterPeriod θ)) :=
  S.strictAntiOn_angle_of_forall_pos_of_isSolution_of_deriv_zero h hx0 hv0 hθ₀ hθ₀π
    fun _ hτ => S.angle_pos_of_lt_quarterPeriod h hx0 hv0 hθ₀ hθ₀π hτ

/-- For a pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π`, the angular velocity
  is negative at every time in `(0, quarterPeriod θ]`. -/
lemma deriv_neg_of_mem_Ioc_quarterPeriod
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) {τ : ℝ}
    (hτ : τ ∈ Set.Ioc 0 (quarterPeriod θ)) : ∂ₜ θ ⟨τ⟩ 0 < 0 :=
  S.deriv_neg_of_forall_pos_of_isSolution_of_deriv_zero h hx0 hv0 hθ₀ hθ₀π
    (fun _ hσ => S.angle_pos_of_lt_quarterPeriod h hx0 hv0 hθ₀ hθ₀π hσ) hτ

/-- For a pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π`, the angular velocity
  at the bottom of the swing, reached at the quarter period, is `-2 ω sin (θ₀/2)`: the energy
  first integral gives its square `2 ω² (1 - cos θ₀) = 4 ω² sin² (θ₀/2)`, and it is negative. -/
lemma deriv_quarterPeriod
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) :
    ∂ₜ θ ⟨quarterPeriod θ⟩ 0 = -(2 * S.ω * sin (θ₀ / 2)) := by
  have hneg := S.deriv_neg_of_mem_Ioc_quarterPeriod h hx0 hv0 hθ₀ hθ₀π
    ⟨S.quarterPeriod_pos h hx0 hv0 hθ₀ hθ₀π, le_rfl⟩
  have hsq := S.sq_deriv_eq_of_isSolution_of_deriv_zero h hx0 hv0 ⟨quarterPeriod θ⟩
  rw [S.angle_quarterPeriod h hx0 hv0 hθ₀ hθ₀π, cos_zero] at hsq
  have hcos : cos θ₀ = 1 - 2 * sin (θ₀ / 2) ^ 2 := by
    rw [show θ₀ = 2 * (θ₀ / 2) by ring, cos_two_mul, cos_sq', show 2 * (θ₀ / 2) / 2 = θ₀ / 2 by
      ring]
    ring
  have hs : 0 < sin (θ₀ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hpos : 0 < 2 * S.ω * sin (θ₀ / 2) := mul_pos (mul_pos two_pos S.ω_pos) hs
  rw [hcos] at hsq
  have hsq' : (-∂ₜ θ ⟨quarterPeriod θ⟩ 0) ^ 2 = (2 * S.ω * sin (θ₀ / 2)) ^ 2 := by
    rw [neg_sq, hsq]
    ring
  linarith [(pow_left_inj₀ (neg_pos.2 hneg).le hpos.le two_ne_zero).1 hsq']

/-!

### A.4. The quarter period as a definite integral

The energy first integral gives the speed of the descent as a function of the angle alone:
`|θ̇| = √2 ω √(cos θ - cos θ₀)` whenever `|θ| < |θ₀|`. On `(0, quarterPeriod θ]` the descent is
strictly monotone and sweeps out the angles `[0, θ₀)`, so the change of variables from time to
angle (the one-dimensional change of variables formula
`integral_image_eq_integral_abs_deriv_smul`, which asks only for injectivity and a derivative,
not for integrability) turns the length of that time interval into an integral over the angle:

`quarterPeriod θ = √(ℓ/(2g)) ∫ θ in 0..θ₀, (cos θ - cos θ₀)^(-1/2)`.

The integrand blows up at the turning point `θ = θ₀`, so the integral is improper there; the
change of variables formula also transfers integrability, and the integral converges because the
time it measures is finite.

-/

/-- For a pendulum released from rest at an angle `θ₀` with `|θ₀| < π`, at any instant where the
  angle is strictly inside the amplitude, `|θ| < |θ₀|`, the speed of the motion times
  `(cos θ - cos θ₀)^(-1/2)` is the constant `√2 ω`: by the energy first integral
  `θ̇² = 2 ω² (cos θ - cos θ₀)`, with `cos θ - cos θ₀ > 0` there. -/
lemma abs_deriv_mul_rpow_eq_of_abs_lt
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : |θ₀| < π) {t : Time} (ht : |θ t 0| < |θ₀|) :
    |∂ₜ θ t 0| * (cos (θ t 0) - cos θ₀) ^ (-(1 / 2 : ℝ)) = √2 * S.ω := by
  have hc : 0 < cos (θ t 0) - cos θ₀ := by
    rw [sub_pos, ← cos_abs (θ t 0), ← cos_abs θ₀]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ₀.le ht
  have hlhs : 0 ≤ |∂ₜ θ t 0| * (cos (θ t 0) - cos θ₀) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (abs_nonneg _) (rpow_nonneg hc.le _)
  refine (pow_left_inj₀ hlhs (mul_nonneg (sqrt_nonneg _) S.ω_pos.le) two_ne_zero).1 ?_
  have hr : ((cos (θ t 0) - cos θ₀) ^ (-(1 / 2 : ℝ))) ^ 2 = (cos (θ t 0) - cos θ₀)⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hc.le]
    norm_num [rpow_neg_one]
  rw [mul_pow, mul_pow, sq_abs, hr, S.sq_deriv_eq_of_isSolution_of_deriv_zero h hx0 hv0 t,
    sq_sqrt zero_le_two]
  field_simp

/-- For a pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π`, the descent on
  `(0, quarterPeriod θ]` sweeps out exactly the angles `[0, θ₀)`: it is strictly decreasing from
  `θ₀` at time `0` to `0` at the quarter period, and continuous. -/
lemma image_angle_Ioc_quarterPeriod
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) :
    (fun σ : ℝ => θ ⟨σ⟩ 0) '' Set.Ioc 0 (quarterPeriod θ) = Set.Ico 0 θ₀ := by
  have hanti := S.strictAntiOn_angle_quarterPeriod h hx0 hv0 hθ₀ hθ₀π
  have hQ := S.quarterPeriod_pos h hx0 hv0 hθ₀ hθ₀π
  have hzero := S.angle_quarterPeriod h hx0 hv0 hθ₀ hθ₀π
  have h0 : θ ⟨0⟩ 0 = θ₀ := by rw [show (⟨0⟩ : Time) = 0 from (Time.eq_zero_iff _).2 rfl, hx0]
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa only [hzero] using hanti.antitoneOn ⟨hτ.1.le, hτ.2⟩ ⟨hQ.le, le_rfl⟩ hτ.2
    · simpa only [h0] using hanti ⟨le_rfl, hQ.le⟩ ⟨hτ.1.le, hτ.2⟩ hτ.1
  · rintro ⟨hy0, hyθ⟩
    have hcont : ContinuousOn (fun σ : ℝ => θ ⟨σ⟩ 0) (Set.Icc 0 (quarterPeriod θ)) :=
      fun σ _ => (S.hasDerivAt_angle_of_isSolution h σ).continuousAt.continuousWithinAt
    obtain ⟨τ, hτ, hτy⟩ := intermediate_value_Icc' hQ.le hcont
      (show y ∈ Set.Icc (θ ⟨quarterPeriod θ⟩ 0) (θ ⟨0⟩ 0) by rw [hzero, h0]; exact ⟨hy0, hyθ.le⟩)
    refine ⟨τ, ⟨hτ.1.lt_of_ne fun h' => ?_, hτ.2⟩, hτy⟩
    rw [← h'] at hτy
    change θ ⟨0⟩ 0 = y at hτy
    rw [h0] at hτy
    exact hyθ.ne' hτy

/-- For a pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π`, the integral of
  `(cos θ - cos θ₀)^(-1/2)` over the angles `[0, θ₀)` swept out by the descent is
  `√2 ω quarterPeriod θ`: the change of variables from time to angle along the descent, whose
  Jacobian `|θ̇|` turns the integrand into the constant `√2 ω`
  (`abs_deriv_mul_rpow_eq_of_abs_lt`). -/
lemma setIntegral_Ico_rpow_eq_quarterPeriod
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) :
    ∫ x in Set.Ico 0 θ₀, (cos x - cos θ₀) ^ (-(1 / 2 : ℝ)) =
      √2 * S.ω * quarterPeriod θ := by
  have hanti := S.strictAntiOn_angle_quarterPeriod h hx0 hv0 hθ₀ hθ₀π
  have himg := S.image_angle_Ioc_quarterPeriod h hx0 hv0 hθ₀ hθ₀π
  have hQ := S.quarterPeriod_pos h hx0 hv0 hθ₀ hθ₀π
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun σ _ => (S.hasDerivAt_angle_of_isSolution h σ).hasDerivWithinAt)
    (hanti.injOn.mono Set.Ioc_subset_Icc_self)
    (fun x : ℝ => (cos x - cos θ₀) ^ (-(1 / 2 : ℝ)))
  rw [himg] at hjac
  rw [hjac, MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (g := fun _ => √2 * S.ω)
    fun σ hσ => ?_]
  · simp [Real.volume_real_Ioc, hQ.le, mul_comm]
  have hσ' : θ ⟨σ⟩ 0 ∈ Set.Ico 0 θ₀ := himg ▸ Set.mem_image_of_mem _ hσ
  exact S.abs_deriv_mul_rpow_eq_of_abs_lt h hx0 hv0 (by rwa [abs_of_pos hθ₀])
    (by rw [abs_of_nonneg hσ'.1, abs_of_pos hθ₀]; exact hσ'.2)

/-- `√(ℓ/(2g))` is the reciprocal of `√2 ω`, with `ω = √(g/ℓ)`. -/
lemma sqrt_ℓ_div_two_g_mul_sqrt_two_mul_ω : √(S.ℓ / (2 * S.g)) * (√2 * S.ω) = 1 := by
  have := S.ℓ_ne_zero
  have := S.g_ne_zero
  rw [show S.ω = √(S.g / S.ℓ) from rfl, ← sqrt_mul zero_le_two,
    ← sqrt_mul (div_nonneg S.ℓ_pos.le (by linarith [S.g_pos])),
    show S.ℓ / (2 * S.g) * (2 * (S.g / S.ℓ)) = 1 by field_simp, sqrt_one]

/-- The quarter period as a definite integral over the angle: for a pendulum released from rest
  at an angle `θ₀` with `0 < θ₀ < π`,
  `quarterPeriod θ = √(ℓ/(2g)) ∫ θ in 0..θ₀, (cos θ - cos θ₀)^(-1/2)`
  (Landau & Lifshitz, §11, Problem 1). -/
lemma quarterPeriod_eq_integral
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < π) :
    quarterPeriod θ =
      √(S.ℓ / (2 * S.g)) * ∫ x in (0 : ℝ)..θ₀, (cos x - cos θ₀) ^ (-(1 / 2 : ℝ)) := by
  rw [intervalIntegral.integral_of_le hθ₀.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Ico_eq_integral_Ioo,
    S.setIntegral_Ico_rpow_eq_quarterPeriod h hx0 hv0 hθ₀ hθ₀π,
    ← mul_assoc, S.sqrt_ℓ_div_two_g_mul_sqrt_two_mul_ω, one_mul]

/-!

## B. The linearized motion released from rest

The classical small-angle experiment: the pendulum is displaced to an angle `θ₀` and released
from rest. Its small-angle motion is the cosine `θ₀ cos (ω t)`, the small-angle trajectory of
the initial conditions with initial angle `θ₀` and zero initial angular velocity; it starts at
the angle `θ₀` with vanishing angular velocity, and satisfies the linearized equation of
motion.

-/

/-!

### B.1. The motion and its identification with the small-angle trajectory

-/

/-- The small-angle motion of the pendulum released from rest at initial angle `θ₀`: the
  cosine `θ₀ cos (ω t)` of angular frequency `ω`. -/
noncomputable def releasedFromRest (θ₀ : ℝ) : Time → EuclideanSpace ℝ (Fin 1) :=
  fun t => Real.cos (S.ω * t.val) • EuclideanSpace.single (0 : Fin 1) θ₀

/-- The motion released from rest at angle `θ₀` is the small-angle trajectory of the initial
  conditions with initial angle `θ₀` and zero initial angular velocity. -/
lemma releasedFromRest_eq (θ₀ : ℝ) :
    S.releasedFromRest θ₀ = S.smallAngleTrajectory ⟨EuclideanSpace.single 0 θ₀, 0⟩ := by
  funext t
  ext i
  simp [releasedFromRest, smallAngleTrajectory,
    HarmonicOscillator.InitialConditions.trajectory, toHarmonicOscillator_ω]

/-!

### B.2. Initial data and dynamics

-/

/-- At time `0` the motion released from rest at angle `θ₀` is at the angle `θ₀`. -/
@[simp]
lemma releasedFromRest_at_zero (θ₀ : ℝ) :
    S.releasedFromRest θ₀ 0 = EuclideanSpace.single 0 θ₀ := by
  simp [releasedFromRest]

/-- The motion released from rest at angle `θ₀` is genuinely released from rest: its angular
  velocity at time `0` vanishes. -/
@[simp]
lemma releasedFromRest_velocity_at_zero (θ₀ : ℝ) : ∂ₜ (S.releasedFromRest θ₀) 0 = 0 := by
  rw [S.releasedFromRest_eq θ₀]
  exact S.smallAngleTrajectory_velocity_at_zero ⟨EuclideanSpace.single 0 θ₀, 0⟩

/-- The motion released from rest at angle `θ₀` satisfies the linearized equation of
  motion. -/
lemma releasedFromRest_linearizedEquationOfMotion (θ₀ : ℝ) :
    S.LinearizedEquationOfMotion (S.releasedFromRest θ₀) := by
  rw [S.releasedFromRest_eq θ₀]
  exact S.smallAngleTrajectory_linearizedEquationOfMotion ⟨EuclideanSpace.single 0 θ₀, 0⟩

/-- The motion released from rest at angle `θ₀` is periodic with the small-angle period: after
  each time `2π √(ℓ/g)` the motion returns to the angle `θ₀` with zero angular velocity. -/
lemma releasedFromRest_periodic (θ₀ : ℝ) :
    Function.Periodic (S.releasedFromRest θ₀) (S.smallAnglePeriod : Time) := by
  rw [S.releasedFromRest_eq θ₀]
  exact S.smallAngleTrajectory_periodic ⟨EuclideanSpace.single 0 θ₀, 0⟩

end SimplePendulum

end ClassicalMechanics

end
