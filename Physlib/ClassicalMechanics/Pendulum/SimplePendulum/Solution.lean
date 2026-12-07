/-
Copyright (c) 2026 Aadarsh Agarwal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aadarsh Agarwal
-/
module

public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
/-!

# Existence and uniqueness of the solutions of the simple pendulum

## i. Overview

The equation of motion of the simple pendulum, `θ̈ + ω² sin θ = 0`, is nonlinear, and unlike the
harmonic oscillator it has no solution in closed elementary form. Whatever is to be proved about
"the" motion of the pendulum released with a given angle and angular velocity must therefore rest
on the general theory of ordinary differential equations rather than on an explicit formula. This
module supplies that foundation: two smooth solutions of the equation of motion with the same
initial angle and the same initial angular velocity coincide for all time, and for any initial
angle and angular velocity there is a solution with that initial data defined for all time.

The argument is the one used for the damped harmonic oscillator. The second-order equation is
rewritten as the first-order system `(θ, θ̇)' = (θ̇, -ω² sin θ)` on the phase space, whose
right-hand side, the phase-space vector field of the pendulum, is globally Lipschitz because `sin`
is. The global uniqueness theorem for Lipschitz first-order systems, Mathlib's
`ODE_solution_unique_univ`, then gives the uniqueness. The uniqueness is global in time and does
not depend on the size of the motion: it holds for librations and rotations alike. Existence comes
from the Picard–Lindelöf theorem applied to the same first-order system, the phase-space vector
field being smooth. The theorem is local, but the field being globally Lipschitz, the local
solutions live for a time independent of the initial data, and they extend to all time.

The equation of motion contains no first derivative of the angle: there is no damping. Reversing
the direction of time therefore carries solutions to solutions, and combined with uniqueness this
shows that a pendulum released from rest retraces its path, the angle being an even function of
the time since release.

## ii. Key results

- `SimplePendulum.phaseVectorField` is the phase-space vector field `(θ, θ̇) ↦ (θ̇, -ω² sin θ)`,
  and `SimplePendulum.phaseVectorField_lipschitz` proves that it is globally Lipschitz, with
  constant `1 + ω²`.
- `SimplePendulum.acceleration_eq_of_equationOfMotion` solves the equation of motion for the
  angular acceleration, and `SimplePendulum.phaseCurve_hasDerivAt` shows that the phase curve
  `(θ, θ̇)` of a smooth solution is an integral curve of the phase-space vector field.
- `SimplePendulum.equationOfMotion_unique` proves that two smooth solutions of the equation of
  motion with the same initial angle and angular velocity are equal, and
  `SimplePendulum.IsSolution.eq_of_initial` is the same statement for solutions.
- `SimplePendulum.isSolution_comp_neg` proves that the time reversal `t ↦ θ (-t)` of a solution
  is a solution, and `SimplePendulum.releasedFromRest_even` that a solution released from rest is
  an even function of time.
- `SimplePendulum.isSolution_comp_add_const` and `SimplePendulum.isSolution_neg` prove that the
  time translation `t ↦ θ (t + c)` and the reflection `t ↦ -θ t` of a solution are solutions.
- `SimplePendulum.exists_local_solution` proves, from the Picard–Lindelöf theorem, that for any
  initial angle and angular velocity there is a curve with that initial data, differentiable
  together with its velocity and satisfying the equation of motion at all times within some
  `ε > 0` of the initial instant.
- `SimplePendulum.exists_isSolution` proves global existence: for any initial angle and angular
  velocity there is a solution defined for all time with that initial data, and
  `SimplePendulum.solution` is this motion, with `SimplePendulum.IsSolution.eq_solution` saying
  that every solution is of this form.

## iii. Table of contents

- A. The phase-space vector field
  - A.1. The definition of the vector field
  - A.2. The Lipschitz bound
- B. The phase curve of a solution
  - B.1. The angular acceleration along a solution
  - B.2. The phase curve as an integral curve
- C. Uniqueness of the solutions
- D. Time-reversal symmetry
  - D.1. Time reversal of solutions
  - D.2. Motions released from rest
  - D.3. Time translation and reflection of the angle
- E. Local existence
  - E.1. Smoothness of the phase-space vector field
  - E.2. Local existence of solutions
- F. Global existence
  - F.1. Integral curves for a uniform time
  - F.2. Global integral curves
  - F.3. Global solutions

## iv. References

References for the motion of the pendulum, its phase plane, and the existence and uniqueness
theorem for ordinary differential equations include:

* Landau & Lifshitz, Mechanics, 3rd ed., §11, for motion in one dimension. [ref: landau_mechanics]
* Arnold, Mathematical Methods of Classical Mechanics, 2nd ed., §4, for the phase plane of the
  pendulum. [ref: arnold_mechanics]
* Arnold, Ordinary Differential Equations, Chapter 4 (Proofs of the main theorems), for the
  existence and uniqueness theorem by Picard iteration. [ref: arnold_ode]

The reduction to a first-order system on the phase space follows
`DampedHarmonicOscillator.equationOfMotion_unique`.
-/

@[expose] public section

open Real Time
open scoped ContDiff Manifold NNReal

namespace ClassicalMechanics.SimplePendulum

variable (S : SimplePendulum)

/-!

## A. The phase-space vector field

The equation of motion `θ̈ + ω² sin θ = 0` is of second order. Taking the angular velocity as a
second unknown turns it into the first-order system `(θ, θ̇)' = (θ̇, -ω² sin θ)` on the phase
space, the product of two copies of the one-dimensional Euclidean space carrying the angle and its
rate of change. The right-hand side of this system is the phase-space vector field of the
pendulum. Its first component is the projection onto the angular velocity, and its second is `-ω²`
times the sine of the angle; as the derivative of `sin` is bounded by one, the field is globally
Lipschitz on the phase space. This is the hypothesis under which the general uniqueness theorem
for first-order systems applies with no restriction on the time interval or on the size of the
motion.

-/

/-!

### A.1. The definition of the vector field

-/

/-- The phase-space vector field of the simple pendulum, sending `(θ, θ̇)` to
  `(θ̇, -ω² sin θ)`. It is the right-hand side of the first-order system on the phase space
  equivalent to the equation of motion `θ̈ + ω² sin θ = 0`. -/
noncomputable def phaseVectorField (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  (p.2, -(S.ω ^ 2 * Real.sin (p.1 0)) • EuclideanSpace.single 0 1)

/-!

### A.2. The Lipschitz bound

-/

/-- The phase-space vector field of the simple pendulum is globally Lipschitz, with constant
  `1 + ω²`: the first component is the projection onto the angular velocity, and the second is
  `-ω²` times `sin` of the angle, and `sin` is Lipschitz with constant one. -/
lemma phaseVectorField_lipschitz :
    LipschitzWith (Real.toNNReal (1 + S.ω ^ 2)) S.phaseVectorField := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.coe_toNNReal _ (by positivity), Prod.dist_eq, add_mul, one_mul]
  apply max_le _ _
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    exact le_max_right _ _
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    apply le_trans (dist_pair_smul _ _ _)
    rw [dist_neg_neg, dist_eq_norm, norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _),
      mul_assoc, mul_le_mul_iff_right₀ (pow_succ_pos S.ω_pos _), dist_zero_right, PiLp.norm_single,
      norm_one, mul_one]
    apply le_trans _ (le_max_left _ _)
    apply le_trans (Real.abs_sin_sub_sin_le _ _)
    rw [dist_eq_norm, ← Real.norm_eq_abs, ← PiLp.sub_apply]
    exact PiLp.norm_apply_le _ _

/-!

## B. The phase curve of a solution

A smooth lift `θ` of the angle satisfying the equation of motion determines the phase curve
`t ↦ (θ t, θ̇ t)` in the phase space. Solving the equation of motion for the angular acceleration
shows that this curve is an integral curve of the phase-space vector field: its velocity at every
instant is the value of the field at its position. The curve is parametrised here by a real
variable through the canonical equivalence `Time.toRealCLE.symm : ℝ ≃L[ℝ] Time`, as the
uniqueness theorem of Mathlib is stated for curves on `ℝ`.

-/

/-!

### B.1. The angular acceleration along a solution

-/

/-- Solving the equation of motion for the angular acceleration: along a solution the second
  derivative of the angle is `-ω² sin θ` times the unit vector of the angular coordinate, the
  mass having cancelled. -/
lemma acceleration_eq_of_equationOfMotion (θ : Time → EuclideanSpace ℝ (Fin 1))
    (h : S.EquationOfMotion θ) (t : Time) :
    ∂ₜ (∂ₜ θ) t = -(S.ω ^ 2 * Real.sin (θ t 0)) • EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i
  simpa using eq_neg_of_add_eq_zero_left ((S.equationOfMotion_iff_scalar θ).mp h t)

/-- The pointwise equation of motion in terms of the angular frequency: the moment of inertia
  times the acceleration `-ω² sin θ` is the torque. This reads the equation of motion back off
  the second component of the phase-space vector field. -/
lemma inertia_smul_eq_torque (x : EuclideanSpace ℝ (Fin 1)) :
    S.inertia • (-(S.ω ^ 2 * Real.sin (x 0)) • EuclideanSpace.single 0 1) = S.torque x := by
  rw [torque_eq, smul_smul, ← neg_smul, ← S.ω_sq_mul_inertia]
  congr
  ring

/-!

### B.2. The phase curve as an integral curve

-/

/-- The phase curve `τ ↦ (θ t, θ̇ t)` (with `t = toRealCLE.symm τ`) of a smooth solution `θ`
  solves the first-order phase-space ODE with vector field `phaseVectorField`. -/
lemma phaseCurve_hasDerivAt {θ : Time → EuclideanSpace ℝ (Fin 1)}
    (hθ : ContDiff ℝ ∞ θ) (h : S.EquationOfMotion θ) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => (θ (toRealCLE.symm τ), ∂ₜ θ (toRealCLE.symm τ)))
      (S.phaseVectorField (θ (toRealCLE.symm τ), ∂ₜ θ (toRealCLE.symm τ))) τ := by
  rw [phaseVectorField, ← S.acceleration_eq_of_equationOfMotion θ h (Time.toRealCLE.symm τ)]
  exact (hasDerivAt_comp_toRealCLE_symm θ τ (hθ.differentiable (by simp) _)).prodMk
    (hasDerivAt_comp_toRealCLE_symm (∂ₜ θ) τ (deriv_differentiable_of_contDiff θ hθ _))

/-!

## C. Uniqueness of the solutions

The phase curves of two smooth solutions with the same initial angle and angular velocity are two
integral curves of the same globally Lipschitz vector field through the same point at time zero.
By the global uniqueness theorem `ODE_solution_unique_univ` they coincide, and reading off the
first component the two solutions are equal. The energy is conserved along a solution, but it is
not used here: the nonlinear equation of motion is handled exactly as the linear damped one, by the
first-order reduction alone.

-/

/-- Any two smooth solutions of the equation of motion of the simple pendulum with the same
  initial angle and angular velocity are equal. -/
lemma equationOfMotion_unique {x y : Time → EuclideanSpace ℝ (Fin 1)}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hEOMx : S.EquationOfMotion x) (hEOMy : S.EquationOfMotion y)
    (h0 : x 0 = y 0) (hv0 : ∂ₜ x 0 = ∂ₜ y 0) : x = y := by
  have hEq := ODE_solution_unique_univ (t₀ := (0 : ℝ))
    (f := fun τ : ℝ => (x (Time.toRealCLE.symm τ), ∂ₜ x (Time.toRealCLE.symm τ)))
    (g := fun τ : ℝ => (y (Time.toRealCLE.symm τ), ∂ₜ y (Time.toRealCLE.symm τ)))
    (fun _ => S.phaseVectorField_lipschitz.lipschitzOnWith)
    (fun τ => ⟨S.phaseCurve_hasDerivAt hx hEOMx τ, Set.mem_univ _⟩)
    (fun τ => ⟨S.phaseCurve_hasDerivAt hy hEOMy τ, Set.mem_univ _⟩)
    (by simp [h0, hv0])
  funext t
  rw [funext_iff] at hEq
  exact (Prod.ext_iff.mp (hEq (toRealCLE t))).1

/-- Two solutions of the simple pendulum with the same initial angle and angular velocity are
  equal. -/
lemma IsSolution.eq_of_initial {S : SimplePendulum} {x y : Time → EuclideanSpace ℝ (Fin 1)}
    (hx : S.IsSolution x) (hy : S.IsSolution y) (h0 : x 0 = y 0) (hv0 : ∂ₜ x 0 = ∂ₜ y 0) :
    x = y :=
  S.equationOfMotion_unique hx.contDiff hy.contDiff hx.equationOfMotion hy.equationOfMotion
    h0 hv0

/-!

## D. Time-reversal symmetry

The equation of motion `I θ̈ = τ(θ)` is of second order and contains no first derivative of the
angle: there is no damping. Under the reversal of time `t ↦ -t` the angular velocity changes sign
and the angular acceleration does not, so the reversed curve `t ↦ θ (-t)` of a solution is again a
solution. Together with the uniqueness of section C this has a physical consequence: a pendulum
released from rest at the instant `0` retraces its path, the angle at time `-t` being the angle at
time `t`. The bookkeeping of the derivatives under the reflection of `Time` is done by the chain
rule `Time.deriv_comp_neg` and its second-order form `Time.deriv_deriv_comp_neg`.

-/

/-!

### D.1. Time reversal of solutions

-/

/-- The time reversal `t ↦ θ (-t)` of a solution of the simple pendulum is a solution: the
  equation of motion has no velocity term, and the angular acceleration is unchanged by the
  reversal. -/
lemma isSolution_comp_neg {S : SimplePendulum} {θ : Time → EuclideanSpace ℝ (Fin 1)}
    (h : S.IsSolution θ) : S.IsSolution (fun t => θ (-t)) := by
  refine ⟨h.contDiff.comp contDiff_neg, fun t => ?_⟩
  rw [Time.deriv_deriv_comp_neg θ (h.contDiff.of_le (by norm_cast)) t]
  exact h.equationOfMotion (-t)

/-!

### D.2. Motions released from rest

-/

/-- A solution of the simple pendulum released from rest at the instant `0` is an even function
  of time: it retraces its path, `θ (-t) = θ t`. The time reversal of the solution has the same
  initial angle and, the initial angular velocity being zero, the same initial angular velocity,
  so the two coincide by uniqueness. -/
lemma releasedFromRest_even {S : SimplePendulum} {θ : Time → EuclideanSpace ℝ (Fin 1)}
    (h : S.IsSolution θ) (hv : ∂ₜ θ 0 = 0) (t : Time) : θ (-t) = θ t := by
  apply congrFun (IsSolution.eq_of_initial (isSolution_comp_neg h) h _ _) t
  · rw [neg_zero]
  · rw [Time.deriv_comp_neg θ 0 (h.contDiff.differentiable (by simp) _), neg_zero, hv, neg_zero]

/-!

### D.3. Time translation and reflection of the angle

The equation of motion does not depend on the instant at which it is read, so translating a
solution in time gives a solution; and the torque `-m g ℓ sin θ` is odd in the angle, so
reflecting a solution through the bottom of the swing, `θ ↦ -θ`, gives a solution as well.

-/

/-- The time derivative commutes with a translation of time: the derivative of `t ↦ f (t + c)`
  at `t` is the derivative of `f` at `t + c`. -/
lemma deriv_comp_add_const_time {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (f : Time → M) (c : Time) : ∂ₜ (fun t => f (t + c)) = fun t => ∂ₜ f (t + c) := by
  funext t
  simp only [Time.deriv_eq]
  rw [fderiv_comp_add_right]

/-- The time translation `t ↦ θ (t + c)` of a solution of the simple pendulum is a solution: the
  equation of motion holds at every instant. -/
lemma isSolution_comp_add_const {S : SimplePendulum} {θ : Time → EuclideanSpace ℝ (Fin 1)}
    (h : S.IsSolution θ) (c : Time) : S.IsSolution (fun t => θ (t + c)) := by
  refine ⟨h.contDiff.comp (contDiff_id.add contDiff_const), fun t => ?_⟩
  rw [deriv_comp_add_const_time, deriv_comp_add_const_time]
  exact h.equationOfMotion (t + c)

/-- The reflection `t ↦ -θ t` of a solution of the simple pendulum through the bottom of the
  swing is a solution: the torque is odd in the angle. -/
lemma isSolution_neg {S : SimplePendulum} {θ : Time → EuclideanSpace ℝ (Fin 1)}
    (h : S.IsSolution θ) : S.IsSolution (fun t => -θ t) := by
  refine ⟨h.contDiff.neg, (S.equationOfMotion_iff_scalar _).2 fun t => ?_⟩
  have hd : ∂ₜ (fun t => -θ t) = fun t => -∂ₜ θ t := funext fun _ => Time.deriv_neg θ
  have hd2 : ∂ₜ (fun t => -∂ₜ θ t) = fun t => -∂ₜ (∂ₜ θ) t :=
    funext fun _ => Time.deriv_neg (∂ₜ θ)
  have hEOM := (S.equationOfMotion_iff_scalar θ).1 h.equationOfMotion t
  rw [hd, hd2]
  simp only [PiLp.neg_apply, Real.sin_neg]
  linarith

/-!

## E. Local existence

The uniqueness of section C says that a solution with given initial angle and angular velocity is
unique if it exists. Existence comes from the Picard–Lindelöf theorem, in the form Mathlib states
it for a time-independent `C¹` vector field: the field admits an integral curve through any point,
defined on an open interval about the initial instant. Applied to the phase-space vector field of
the pendulum, which is smooth, this gives a curve `(θ, θ̇)` in the phase space through the initial
data, and its first component is the required angle. Mathlib's curve is parametrised by `ℝ`, so it
is pulled back to `Time` through `Time.toRealCLE`; its derivative is read off through
`Time.deriv_comp_toRealCLE_of_hasDerivAt`, the converse of the bridge lemma
`Time.hasDerivAt_comp_toRealCLE_symm`.

The statement is local: at the times within `ε` of the initial instant, for some `ε > 0`, the
angle and its velocity are differentiable and the equation of motion holds, and nothing is claimed
about the curve outside that interval. The differentiability is part of the conclusion so that
the equation of motion there is a statement about genuine derivatives, and not about the value
`0` that `∂ₜ` assigns to a curve where it is not differentiable. Global existence, which the
global Lipschitz bound of section A makes true, is proved in section F.

-/

/-!

### E.1. Smoothness of the phase-space vector field

-/

/-- The phase-space vector field of the simple pendulum is smooth: its components are the
  projection onto the angular velocity and `sin` of the angle. -/
@[fun_prop]
lemma phaseVectorField_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n S.phaseVectorField := by
  unfold phaseVectorField
  fun_prop

/-!

### E.2. Local existence of solutions

-/

/-- **Local existence** of solutions of the simple pendulum: for any initial angle `x₀` and
  angular velocity `v₀` there are `ε > 0` and a curve `θ` with `θ 0 = x₀` and `∂ₜ θ 0 = v₀` which,
  at every time within `ε` of the initial instant, is differentiable together with its velocity
  `∂ₜ θ` and satisfies the equation of motion. This is the Picard–Lindelöf theorem applied to the
  phase-space vector field, the first component of the integral curve through `(x₀, v₀)` being
  the angle. -/
lemma exists_local_solution (x₀ v₀ : EuclideanSpace ℝ (Fin 1)) :
    ∃ ε > (0 : ℝ), ∃ θ : Time → EuclideanSpace ℝ (Fin 1), θ 0 = x₀ ∧ ∂ₜ θ 0 = v₀ ∧
      ∀ t : Time, |t.val| ≤ ε → DifferentiableAt ℝ θ t ∧ DifferentiableAt ℝ (∂ₜ θ) t ∧
        S.inertia • ∂ₜ (∂ₜ θ) t = S.torque (θ t) := by
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      ((S.phaseVectorField_contDiff 1).contDiffAt (x := (x₀, v₀))) 0
  have hmem : ∀ t : Time, |t.val| ≤ ε / 2 → Time.toRealCLE t ∈ Set.Ioo (0 - ε) (0 + ε) := by
    intro t ht
    have := abs_le.mp ht
    change t.val ∈ Set.Ioo (0 - ε) (0 + ε)
    constructor <;> linarith
  have hd1 : ∀ t : Time, Time.toRealCLE t ∈ Set.Ioo (0 - ε) (0 + ε) →
      ∂ₜ (fun s => (α (Time.toRealCLE s)).1) t = (α (Time.toRealCLE t)).2 := by
    intro t ht
    have hfst := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.comp_hasDerivAt (Time.toRealCLE t) (hα _ ht)
    apply Time.deriv_comp_toRealCLE_of_hasDerivAt (fun τ => (α τ).1) t
    simpa [Function.comp_def, phaseVectorField] using hfst
  have hev : ∀ t : Time, Time.toRealCLE t ∈ Set.Ioo (0 - ε) (0 + ε) →
      ∂ₜ (fun s => (α (Time.toRealCLE s)).1) =ᶠ[nhds t] fun s => (α (Time.toRealCLE s)).2 := by
    intro t ht
    have hU : IsOpen {s : Time | Time.toRealCLE s ∈ Set.Ioo (0 - ε) (0 + ε)} :=
      isOpen_Ioo.preimage Time.toRealCLE.continuous
    exact Filter.eventuallyEq_of_mem (hU.mem_nhds ht) fun s hs => hd1 s hs
  have hd2 : ∀ t : Time, Time.toRealCLE t ∈ Set.Ioo (0 - ε) (0 + ε) →
      ∂ₜ (∂ₜ (fun s => (α (Time.toRealCLE s)).1)) t =
        (S.phaseVectorField (α (Time.toRealCLE t))).2 := by
    intro t ht
    have hsnd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.comp_hasDerivAt (Time.toRealCLE t) (hα _ ht)
    have h2 : ∂ₜ (fun s => (α (Time.toRealCLE s)).2) t =
        (S.phaseVectorField (α (Time.toRealCLE t))).2 := by
      apply Time.deriv_comp_toRealCLE_of_hasDerivAt (fun τ => (α τ).2) t
      simpa [Function.comp_def] using hsnd
    rw [Time.deriv_eq, (hev t ht).fderiv_eq, ← Time.deriv_eq, h2]
  have h0 : Time.toRealCLE (0 : Time) ∈ Set.Ioo (0 - ε) (0 + ε) := by
    rw [map_zero]
    constructor <;> linarith
  refine ⟨ε / 2, half_pos hε, fun t => (α (Time.toRealCLE t)).1, ?_, ?_, fun t ht => ?_⟩
  · show (α (Time.toRealCLE 0)).1 = x₀
    rw [map_zero, hα0]
  · rw [hd1 0 h0, map_zero, hα0]
  · have hαt := (hα _ (hmem t ht)).differentiableAt
    refine ⟨hαt.fst.comp t Time.toRealCLE.differentiableAt, ?_, ?_⟩
    · exact (hev t (hmem t ht)).differentiableAt_iff.mpr
        (hαt.snd.comp t Time.toRealCLE.differentiableAt)
    · rw [hd2 t (hmem t ht)]
      exact S.inertia_smul_eq_torque _

/-!

## F. Global existence

The phase-space vector field is globally Lipschitz (section A), so the Picard–Lindelöf theorem
gives, through every point of the phase space, an integral curve defined on an interval of time
whose length does not depend on the point: on the closed ball of radius `a = ‖F(x)‖` about the
point `x`, the field `F` is bounded by `(1 + K) a`, `K = 1 + ω²` its Lipschitz constant, so the
solution stays in the ball for a time `1/(1 + K)`. A vector field on a manifold whose local
integral curves all live for a uniform time has global integral curves (Mathlib's
`exists_isMIntegralCurve_of_isMIntegralCurveOn`, applied to the phase space as a manifold
modelled on itself). The global integral curve is smooth, its velocity being the smooth field
evaluated along it, and its first component is a solution of the simple pendulum defined for all
time, with any prescribed initial angle and angular velocity. With the uniqueness of section C,
this defines `SimplePendulum.solution`, the motion with given initial data.

-/

/-!

### F.1. Integral curves for a uniform time

-/

/-- Through every point `x` of the phase space the phase-space vector field has an integral curve
  defined for times in `(-ε, ε)`, with `ε = 1/(2 + ω²)` independent of `x`: the Picard–Lindelöf
  theorem on the closed ball of radius `‖F(x)‖` about `x`, on which the field is bounded by
  `(2 + ω²) ‖F(x)‖`. -/
lemma exists_hasDerivAt_phaseVectorField_of_mem_Ioo
    (x : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), γ 0 = x ∧
      ∀ t ∈ Set.Ioo (-(1 + (1 + S.ω ^ 2))⁻¹) (1 + (1 + S.ω ^ 2))⁻¹,
        HasDerivAt γ (S.phaseVectorField (γ t)) t := by
  set K : ℝ≥0 := Real.toNNReal (1 + S.ω ^ 2) with hK
  have hKr : (K : ℝ) = 1 + S.ω ^ 2 := Real.coe_toNNReal _ (by positivity)
  set ε : ℝ := (1 + (1 + S.ω ^ 2))⁻¹ with hε
  have hεpos : 0 < ε := by positivity
  set a : ℝ≥0 := ‖S.phaseVectorField x‖₊ with ha
  have hpl : IsPicardLindelof (fun _ => S.phaseVectorField) (tmin := -ε) (tmax := ε)
      ⟨0, by constructor <;> linarith⟩ x a 0 ((1 + K) * a) K := by
    refine ⟨fun _ _ => S.phaseVectorField_lipschitz.lipschitzOnWith,
      fun _ _ => continuousOn_const, fun _ _ y hy => ?_, ?_⟩
    · have hl := S.phaseVectorField_lipschitz.dist_le_mul y x
      rw [Metric.mem_closedBall] at hy
      have h1 : ‖S.phaseVectorField y‖ ≤ ‖S.phaseVectorField x‖ + K * a := by
        calc ‖S.phaseVectorField y‖
            ≤ ‖S.phaseVectorField x‖ + dist (S.phaseVectorField y) (S.phaseVectorField x) := by
              rw [dist_eq_norm]
              linarith [norm_sub_norm_le (S.phaseVectorField y) (S.phaseVectorField x)]
          _ ≤ _ := by gcongr; exact hl.trans (by gcongr)
      simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, ha, coe_nnNorm] at h1 ⊢
      linarith
    · simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, sub_zero, NNReal.coe_zero,
        ha, coe_nnNorm, hKr]
      rw [max_eq_left (by linarith), hε, mul_comm, ← mul_assoc, ← div_eq_inv_mul,
        div_self (by positivity), one_mul]
  obtain ⟨α, hα0, hα⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, fun t ht => (hα t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

/-!

### F.2. Global integral curves

-/

/-- Through every point `x` of the phase space the phase-space vector field has an integral curve
  defined for all time: the uniform time of `exists_hasDerivAt_phaseVectorField_of_mem_Ioo` and
  Mathlib's uniform time lemma `exists_isMIntegralCurve_of_isMIntegralCurveOn`, for the phase
  space as a manifold modelled on itself. -/
lemma exists_hasDerivAt_phaseVectorField
    (x : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), γ 0 = x ∧
      ∀ t, HasDerivAt γ (S.phaseVectorField (γ t)) t := by
  have hv := (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := 1)
    (V := (S.phaseVectorField : (y : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) y))).2
    (S.phaseVectorField_contDiff 1)
  have hε : 0 < (1 + (1 + S.ω ^ 2))⁻¹ := by positivity
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn hv hε (fun y => by
    obtain ⟨γ, hγ0, hγ⟩ := S.exists_hasDerivAt_phaseVectorField_of_mem_Ioo y
    exact ⟨γ, hγ0, fun t ht => (hasMFDerivAt_iff_hasFDerivAt.2
      (hasDerivAt_iff_hasFDerivAt.1 (hγ t ht))).hasMFDerivWithinAt⟩) x
  exact ⟨γ, hγ0, fun t => hasDerivAt_iff_hasFDerivAt.2 (hasMFDerivAt_iff_hasFDerivAt.1 (hγ t))⟩

/-- A global integral curve of the phase-space vector field is smooth: its derivative is the
  smooth field evaluated along it, so each degree of smoothness of the curve gives one more. -/
lemma contDiff_of_hasDerivAt_phaseVectorField
    {γ : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (h : ∀ t, HasDerivAt γ (S.phaseVectorField (γ t)) t) : ContDiff ℝ ∞ γ := by
  have hd : deriv γ = fun t => S.phaseVectorField (γ t) := funext fun t => (h t).deriv
  have hdiff : Differentiable ℝ γ := fun t => (h t).differentiableAt
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.2 hdiff.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, hd]
    exact ⟨hdiff, by simp, (S.phaseVectorField_contDiff n).comp ih⟩

/-!

### F.3. Global solutions

-/

/-- **Global existence** of solutions of the simple pendulum: for any initial angle `x₀` and
  angular velocity `v₀` there is a solution `θ`, smooth and satisfying the equation of motion at
  every time, with `θ 0 = x₀` and `∂ₜ θ 0 = v₀`. It is the first component of the global integral
  curve of the phase-space vector field through `(x₀, v₀)`. -/
lemma exists_isSolution (x₀ v₀ : EuclideanSpace ℝ (Fin 1)) :
    ∃ θ : Time → EuclideanSpace ℝ (Fin 1), S.IsSolution θ ∧ θ 0 = x₀ ∧ ∂ₜ θ 0 = v₀ := by
  obtain ⟨γ, hγ0, hγ⟩ := S.exists_hasDerivAt_phaseVectorField (x₀, v₀)
  have hd1 : ∂ₜ (fun t => (γ (Time.toRealCLE t)).1) = fun t => (γ (Time.toRealCLE t)).2 := by
    funext t
    apply Time.deriv_comp_toRealCLE_of_hasDerivAt (fun τ => (γ τ).1) t
    simpa [Function.comp_def, phaseVectorField] using
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.comp_hasDerivAt _ (hγ (Time.toRealCLE t))
  have hd2 (t : Time) : ∂ₜ (fun t => (γ (Time.toRealCLE t)).2) t =
      (S.phaseVectorField (γ (Time.toRealCLE t))).2 := by
    apply Time.deriv_comp_toRealCLE_of_hasDerivAt (fun τ => (γ τ).2) t
    simpa [Function.comp_def] using
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.comp_hasDerivAt _ (hγ (Time.toRealCLE t))
  refine ⟨fun t => (γ (Time.toRealCLE t)).1, ⟨?_, fun t => ?_⟩, ?_, ?_⟩
  · exact (contDiff_fst.comp (S.contDiff_of_hasDerivAt_phaseVectorField hγ)).comp
      Time.toRealCLE.contDiff
  · rw [hd1, hd2]
    exact S.inertia_smul_eq_torque _
  · simp only [map_zero, hγ0]
  · rw [hd1]
    simp only [map_zero, hγ0]

/-- The motion of the simple pendulum with initial angle `x₀` and initial angular velocity `v₀`:
  the solution defined for all time given by `exists_isSolution`, unique by
  `IsSolution.eq_of_initial`. -/
noncomputable def solution (x₀ v₀ : EuclideanSpace ℝ (Fin 1)) :
    Time → EuclideanSpace ℝ (Fin 1) :=
  Classical.choose (S.exists_isSolution x₀ v₀)

/-- The motion `solution x₀ v₀` is a solution of the simple pendulum. -/
lemma isSolution_solution (x₀ v₀ : EuclideanSpace ℝ (Fin 1)) :
    S.IsSolution (S.solution x₀ v₀) :=
  (Classical.choose_spec (S.exists_isSolution x₀ v₀)).1

/-- The motion `solution x₀ v₀` starts at the angle `x₀`. -/
@[simp]
lemma solution_zero (x₀ v₀ : EuclideanSpace ℝ (Fin 1)) : S.solution x₀ v₀ 0 = x₀ :=
  (Classical.choose_spec (S.exists_isSolution x₀ v₀)).2.1

/-- The motion `solution x₀ v₀` starts with the angular velocity `v₀`. -/
@[simp]
lemma deriv_solution_zero (x₀ v₀ : EuclideanSpace ℝ (Fin 1)) :
    ∂ₜ (S.solution x₀ v₀) 0 = v₀ :=
  (Classical.choose_spec (S.exists_isSolution x₀ v₀)).2.2

/-- Every solution of the simple pendulum is the motion `solution` with its own initial angle and
  angular velocity, by uniqueness. -/
lemma IsSolution.eq_solution {S : SimplePendulum} {θ : Time → EuclideanSpace ℝ (Fin 1)}
    (h : S.IsSolution θ) : θ = S.solution (θ 0) (∂ₜ θ 0) :=
  h.eq_of_initial (S.isSolution_solution _ _) (S.solution_zero _ _).symm
    (S.deriv_solution_zero _ _).symm

end ClassicalMechanics.SimplePendulum
