/-
Copyright (c) 2026 Aadarsh Agarwal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aadarsh Agarwal
-/
module

public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.ReleasedFromRest
public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Solution
public import Physlib.Mathematics.SpecialFunctions.EllipticIntegral
public import Physlib.Mathematics.ForMathlib.Trigonometry.SinSq
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
/-!

# The period formula of the simple gravity pendulum

## i. Overview

Beyond the small-angle approximation the period of the simple gravity pendulum depends on the
amplitude of the swing. Released from rest at the angle `θ₀`, with `0 < θ₀ < π`, the pendulum
librates about the bottom of its swing, and the classical calculation (Landau & Lifshitz, §11,
Problem 1) integrates the energy first integral by quadrature: the quarter period is the time
of descent from `θ₀` to the bottom, the substitution `sin (θ/2) = sin (θ₀/2) sin φ` turns the
resulting integral into a complete elliptic integral of the first kind, and the period is

`T = 4 √(ℓ/g) K(sin ½θ₀)`,

with `K` Legendre's complete elliptic integral of the first kind in the modulus convention. In
the parameter convention of `Real.completeEllipticK`, where the parameter is the square
`m = k²` of the modulus, the same formula reads `4 √(ℓ/g) completeEllipticK (sin² (θ₀/2))`.

This module records that formula as `SimplePendulum.periodFormula` and proves what follows
for it from the theory of `completeEllipticK` alone: it is even in the amplitude, at zero
amplitude it is the small-angle period `2π √(ℓ/g)`, it is continuous on `(-π, π)` and tends to
the small-angle period as the amplitude tends to zero, it is never below the small-angle
period, it is strictly increasing in the amplitude on `[0, π)`, and it is at most
`2π √(ℓ/g) / cos (θ₀/2)`. The formula is therefore not constant in the amplitude — the
classical statement that the pendulum is not isochronous, given the identification in section D
— and the upper bound quantifies how it grows as the amplitude approaches the inverted
position.

Sections C and D connect the formula to the motion. Along a solution released from rest at
`θ₀`, `0 < θ₀ < π`, the quarter period — the first time the angle reaches the bottom of the
swing — is the definite integral `√(ℓ/(2g)) ∫ θ in 0..θ₀, (cos θ - cos θ₀)^(-1/2)` (proved in
the companion module `SimplePendulum/ReleasedFromRest.lean` from the energy first integral and
the monotone descent). Section C carries out the substitution `sin (θ/2) = sin (θ₀/2) sin φ`,
which shows that this improper integral converges and equals `√2 K(sin² (θ₀/2))`, so that
`periodFormula θ₀` is four times the quarter period. Section D uses the uniqueness of solutions
and the symmetries of the equation of motion (the companion module
`SimplePendulum/Solution.lean`) to show that the motion is periodic, with least positive period
`periodFormula θ₀`. These statements hold for any solution released from rest; section E
restates them for the motion `SimplePendulum.solution`, which exists for every amplitude by the
global existence theorem `SimplePendulum.exists_isSolution`, so that the period of the motion
released from rest at `θ₀` is `periodFormula θ₀` with no further hypothesis.

## ii. Key results

- `SimplePendulum.periodFormula` is the classical formula `4 √(ℓ/g) K(sin² (θ₀/2))` for the
  period of libration with amplitude `θ₀`; for `|θ₀| < π` its parameter `sin² (θ₀/2)` lies
  below `1` (`Real.sin_half_sq_lt_one`), so it is evaluated on the domain of
  `completeEllipticK`.
- `SimplePendulum.periodFormula_neg`: the formula is even in the amplitude.
- `SimplePendulum.periodFormula_zero`: at zero amplitude the formula is the small-angle
  period, `periodFormula 0 = smallAnglePeriod`.
- `SimplePendulum.continuousOn_periodFormula` and
  `SimplePendulum.continuousAt_periodFormula_zero`: the formula is continuous on `(-π, π)`,
  in particular at `0`.
- `SimplePendulum.periodFormula_tendsto_smallAnglePeriod`: the formula tends to the
  small-angle period as the amplitude tends to zero.
- `SimplePendulum.periodFormula_mono` and `SimplePendulum.periodFormula_strictMono`, with the
  bundled `SimplePendulum.monotoneOn_periodFormula` and
  `SimplePendulum.strictMonoOn_periodFormula`: on `[0, π)` the formula is increasing, and
  strictly increasing, in the amplitude.
- `SimplePendulum.smallAnglePeriod_le_periodFormula` and `SimplePendulum.periodFormula_pos`:
  the formula is at least the small-angle period, in particular positive, whenever
  `sin² (θ₀/2) < 1`.
- `SimplePendulum.periodFormula_le` and `SimplePendulum.periodFormula_le'`: for `|θ₀| < π` the
  formula is at most `2π √(ℓ/g) / cos (θ₀/2) = smallAnglePeriod / cos (θ₀/2)`.
- `SimplePendulum.intervalIntegrable_cos_sub_cos_rpow` and
  `SimplePendulum.integral_cos_sub_cos_rpow_eq`: for `0 < θ₀ < π` the improper integral
  `∫ θ in 0..θ₀, (cos θ - cos θ₀)^(-1/2)` converges and equals `√2 K(sin² (θ₀/2))`, by the
  substitution `sin (θ/2) = sin (θ₀/2) sin φ`.
- `SimplePendulum.quarterPeriod_eq_sqrt_mul_completeEllipticK` and
  `SimplePendulum.periodFormula_eq_four_mul_quarterPeriod`: along a solution released from rest
  at `0 < θ₀ < π`, the quarter period is `√(ℓ/g) K(sin² (θ₀/2))`, and `periodFormula θ₀` is four
  times it.
- `SimplePendulum.angle_quarterPeriod_add_eq_neg` and
  `SimplePendulum.angle_add_two_mul_quarterPeriod`: the motion is odd about the quarter period,
  and half a period later the angle is reflected through the bottom of the swing.
- `SimplePendulum.periodic_periodFormula` and `SimplePendulum.isLeast_periodFormula`: the motion
  released from rest at `0 < θ₀ < π` is periodic, and `periodFormula θ₀` is its least positive
  period.
- `SimplePendulum.isLeast_periodFormula_solution`, with
  `SimplePendulum.periodic_solution_periodFormula`,
  `SimplePendulum.quarterPeriod_solution_eq_integral` and
  `SimplePendulum.quarterPeriod_solution_eq_sqrt_mul_completeEllipticK`: the same results for
  the motion `solution (EuclideanSpace.single 0 θ₀) 0` released from rest at `θ₀`, which exists
  for all time, with no hypothesis beyond `0 < θ₀ < π`.

## iii. Table of contents

- A. The period formula, its continuity and its small-angle limit
  - A.1. The formula, its domain and its evenness
  - A.2. Continuity and the small-angle limit
- B. Monotonicity and bounds in the amplitude
  - B.1. Monotonicity in the amplitude
  - B.2. Bounds
- C. The period formula as four times the quarter period
  - C.1. The substitution `sin (θ/2) = sin (θ₀/2) sin φ`
  - C.2. The quarter period and the period formula
- D. The period of the motion released from rest
- E. The period with no hypothesis on the motion

## iv. References

* Landau & Lifshitz, Mechanics, 3rd ed., §11, Problem 1: `T = 4 √(l/g) K(sin ½φ₀)`, in the modulus
  convention `K(k) = ∫ φ in 0..π/2, (1 - k² sin² φ)^(-1/2)`. [ref: landau_mechanics]
* M. Abramowitz, I. A. Stegun, Handbook of Mathematical Functions, 17.3.1 (the parameter convention
  `K(m)`, `m = k²`, used by `Real.completeEllipticK`). [ref: abramowitz_stegun_1964]
* The module `Physlib.Mathematics.SpecialFunctions.EllipticIntegral`, for `completeEllipticK` and
  its theory on the domain `m < 1`.
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.SmallAngle`, for the small-angle
  period `smallAnglePeriod = 2π √(ℓ/g)`.
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.ReleasedFromRest`, for the
  quarter period and its expression as a definite integral.
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Solution`, for the uniqueness of
  solutions and the symmetries of the equation of motion.
-/

@[expose] public section

namespace ClassicalMechanics

namespace SimplePendulum

variable (S : SimplePendulum)

/-!

## A. The period formula, its continuity and its small-angle limit

The classical formula for the period of libration as a function of the amplitude, its evenness
and its domain, and its behaviour at small amplitudes: it is continuous on the libration range
`(-π, π)`, at zero amplitude it is exactly the small-angle period, and it tends to the
small-angle period as the amplitude tends to zero. These are facts about the elliptic integral
on its domain and at the parameter `0`, where `K 0 = π/2`.

-/

/-!

### A.1. The formula, its domain and its evenness

The formula `4 √(ℓ/g) K(sin² (θ₀/2))` is defined for every real `θ₀`, and is even in `θ₀`; for
libration amplitudes `|θ₀| < π` the parameter `sin² (θ₀/2)` is below `1`
(`Real.sin_half_sq_lt_one`), so the elliptic integral is evaluated on its domain. At `θ₀ = ±π`
the parameter is `1`, where Legendre's `K` diverges — the pendulum released from rest at the
inverted position never returns — while the Lean value of `completeEllipticK` at `m = 1` is a
junk value (see the module docstring of `Physlib.Mathematics.SpecialFunctions.EllipticIntegral`),
so nothing is claimed there.

-/

/-- The classical formula `4 √(ℓ/g) K(sin² (θ₀/2))` for the period of libration of the simple
  gravity pendulum with amplitude `θ₀` (Landau & Lifshitz, §11, Problem 1, where it is written
  `T = 4 √(l/g) K(sin ½φ₀)` in the modulus convention). It is the least positive period of
  a solution of the nonlinear equation of motion released from rest at `θ₀`, for
  `0 < θ₀ < π` (`isLeast_periodFormula`). -/
noncomputable def periodFormula (θ₀ : ℝ) : ℝ :=
  4 * √(S.ℓ / S.g) * Real.completeEllipticK (Real.sin (θ₀ / 2) ^ 2)


/-- The period formula is even in the amplitude, `periodFormula (-θ₀) = periodFormula θ₀`: its
  parameter `sin² (θ₀/2)` is even in `θ₀`. -/
lemma periodFormula_neg (θ₀ : ℝ) : S.periodFormula (-θ₀) = S.periodFormula θ₀ := by
  simp only [periodFormula, neg_div, Real.sin_neg, neg_sq]

/-!

### A.2. Continuity and the small-angle limit

At zero amplitude the parameter of the elliptic integral is `0`, where `K 0 = π/2`, and the
formula collapses to `4 √(ℓ/g) · π/2 = 2π √(ℓ/g)`: the small-angle period. Since `K` is
continuous on its domain and the parameter `sin² (θ₀/2)` is continuous in the amplitude and
stays below `1` for `|θ₀| < π`, the formula is continuous on `(-π, π)`; in particular it tends
to the small-angle period as the amplitude tends to zero — the sense in which the small-angle
theory of `SimplePendulum.SmallAngle` is the limit of the classical formula.

-/

/-- At zero amplitude the period formula is the small-angle period: `K 0 = π/2` turns
  `4 √(ℓ/g) K 0` into `2π √(ℓ/g)`. -/
@[simp]
lemma periodFormula_zero : S.periodFormula 0 = S.smallAnglePeriod := by
  rw [periodFormula, smallAnglePeriod_eq, zero_div, Real.sin_zero, zero_pow two_ne_zero,
    Real.completeEllipticK_zero]
  ring

/-- The period formula is continuous on the libration range `(-π, π)`: `completeEllipticK` is
  continuous at every parameter `m < 1`, and the parameter `sin² (θ₀/2)` is continuous in `θ₀`
  and below `1` for `|θ₀| < π`. -/
lemma continuousOn_periodFormula : ContinuousOn S.periodFormula (Set.Ioo (-Real.pi) Real.pi) := by
  refine continuousOn_of_forall_continuousAt fun θ₀ hθ₀ => ?_
  have hp : ContinuousAt (fun θ : ℝ => Real.sin (θ / 2) ^ 2) θ₀ := by fun_prop
  have hK : ContinuousAt Real.completeEllipticK (Real.sin (θ₀ / 2) ^ 2) :=
    Real.continuousAt_completeEllipticK (Real.sin_half_sq_lt_one (abs_lt.2 hθ₀))
  exact continuousAt_const.mul (hK.comp (f := fun θ : ℝ => Real.sin (θ / 2) ^ 2) hp)

/-- The period formula is continuous at zero amplitude, an interior point of `(-π, π)`. -/
lemma continuousAt_periodFormula_zero : ContinuousAt S.periodFormula 0 :=
  S.continuousOn_periodFormula.continuousAt
    (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)

/-- The period formula tends to the small-angle period as the amplitude tends to zero: it is
  continuous at `0`, where its value is the small-angle period. -/
lemma periodFormula_tendsto_smallAnglePeriod :
    Filter.Tendsto S.periodFormula (nhds 0) (nhds S.smallAnglePeriod) := by
  rw [← S.periodFormula_zero]
  exact S.continuousAt_periodFormula_zero.tendsto

/-!

## B. Monotonicity and bounds in the amplitude

The dependence of the period formula on the amplitude is inherited from the dependence of
`completeEllipticK` on its parameter: on `[0, π)` the parameter `sin² (θ₀/2)` is strictly
increasing in `θ₀` and stays below `1`, and `K` is strictly increasing on `(-∞, 1)`, so the
formula is strictly increasing in the amplitude. The bounds `π/2 ≤ K m ≤ (π/2) (1 - m)^(-1/2)`
on `[0, 1)` sandwich the formula between the small-angle period and
`2π √(ℓ/g) / cos (θ₀/2)`.

-/

/-!

### B.1. Monotonicity in the amplitude

For `0 ≤ θ₁ ≤ θ₂ < π` the half-angles lie in `[0, π/2)`, where the sine is nonnegative and
increasing, so `sin² (θ₁/2) ≤ sin² (θ₂/2) < 1`, and the monotonicity of `K` on its domain does
the rest. The strict version uses the strict monotonicity of the sine on the same interval and
of `K`. Both are restated as bundled `MonotoneOn` and `StrictMonoOn` facts on `[0, π)`.

-/

/-- The period formula is increasing in the amplitude on `[0, π)`: for `0 ≤ θ₁ ≤ θ₂ < π`,
  `periodFormula θ₁ ≤ periodFormula θ₂`. Classically this is the statement that the pendulum is
  not isochronous — the period of libration grows with the amplitude — given the identification
  of `periodFormula` with the period (`isLeast_periodFormula`). -/
lemma periodFormula_mono {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (hπ : θ₂ < Real.pi) :
    S.periodFormula θ₁ ≤ S.periodFormula θ₂ := by
  have hπ0 := Real.pi_pos
  have hs : Real.sin (θ₁ / 2) ≤ Real.sin (θ₂ / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hs0 : 0 ≤ Real.sin (θ₁ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hm : Real.sin (θ₂ / 2) ^ 2 < 1 := Real.sin_half_sq_lt_one (abs_lt.2 ⟨by linarith, hπ⟩)
  simp only [periodFormula]
  exact mul_le_mul_of_nonneg_left
    (Real.completeEllipticK_mono (pow_le_pow_left₀ hs0 hs 2) hm) (by positivity)

/-- The period formula is strictly increasing in the amplitude on `[0, π)`: for
  `0 ≤ θ₁ < θ₂ < π`, `periodFormula θ₁ < periodFormula θ₂`. -/
lemma periodFormula_strictMono {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ < θ₂) (hπ : θ₂ < Real.pi) :
    S.periodFormula θ₁ < S.periodFormula θ₂ := by
  have hπ0 := Real.pi_pos
  have hs : Real.sin (θ₁ / 2) < Real.sin (θ₂ / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hs0 : 0 ≤ Real.sin (θ₁ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hm : Real.sin (θ₂ / 2) ^ 2 < 1 := Real.sin_half_sq_lt_one (abs_lt.2 ⟨by linarith, hπ⟩)
  have hℓ := S.ℓ_pos
  have hg := S.g_pos
  simp only [periodFormula]
  exact mul_lt_mul_of_pos_left
    (Real.completeEllipticK_strictMono (pow_lt_pow_left₀ hs hs0 two_ne_zero) hm)
    (by positivity)

/-- The period formula is monotone on `[0, π)`, as a bundled `MonotoneOn` statement. -/
lemma monotoneOn_periodFormula : MonotoneOn S.periodFormula (Set.Ico 0 Real.pi) :=
  fun _ h₁ _ h₂ h => S.periodFormula_mono h₁.1 h h₂.2

/-- The period formula is strictly increasing on `[0, π)`, as a bundled `StrictMonoOn`
  statement. -/
lemma strictMonoOn_periodFormula : StrictMonoOn S.periodFormula (Set.Ico 0 Real.pi) :=
  fun _ h₁ _ h₂ h => S.periodFormula_strictMono h₁.1 h h₂.2

/-!

### B.2. Bounds

The lower bound `π/2 ≤ K m` on `[0, 1)` says that the period formula is never below the
small-angle period: the formula is least at zero amplitude, and in particular positive. The
upper bound `K m ≤ (π/2) (1 - m)^(-1/2)`, with `1 - sin² (θ₀/2) = cos² (θ₀/2)`, bounds the
formula by `2π √(ℓ/g) / cos (θ₀/2)` for `|θ₀| < π`: the formula is at most the small-angle
period divided by the cosine of the half-amplitude, a quantity that grows without bound as the
amplitude approaches the inverted position.

-/

/-- The period formula is at least the small-angle period: for `sin² (θ₀/2) < 1`,
  `smallAnglePeriod ≤ periodFormula θ₀`, since `π/2 ≤ K m` on `[0, 1)`. -/
lemma smallAnglePeriod_le_periodFormula {θ₀ : ℝ} (h : Real.sin (θ₀ / 2) ^ 2 < 1) :
    S.smallAnglePeriod ≤ S.periodFormula θ₀ := by
  rw [smallAnglePeriod_eq, periodFormula]
  calc 2 * Real.pi * √(S.ℓ / S.g)
      = 4 * √(S.ℓ / S.g) * (Real.pi / 2) := by ring
    _ ≤ 4 * √(S.ℓ / S.g) * Real.completeEllipticK (Real.sin (θ₀ / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.pi_div_two_le_completeEllipticK (sq_nonneg _) h)
          (by positivity)

/-- The period formula is positive for `sin² (θ₀/2) < 1`: it is at least the small-angle
  period, which is positive. -/
lemma periodFormula_pos {θ₀ : ℝ} (h : Real.sin (θ₀ / 2) ^ 2 < 1) : 0 < S.periodFormula θ₀ :=
  S.smallAnglePeriod_pos.trans_le (S.smallAnglePeriod_le_periodFormula h)

/-- The period formula is at most `2π √(ℓ/g) / cos (θ₀/2)` for `|θ₀| < π`: the bound
  `K m ≤ (π/2) (1 - m)^(-1/2)` at `m = sin² (θ₀/2)`, where `1 - sin² (θ₀/2) = cos² (θ₀/2)`
  and `cos (θ₀/2) > 0`. -/
lemma periodFormula_le {θ₀ : ℝ} (h : |θ₀| < Real.pi) :
    S.periodFormula θ₀ ≤ 2 * Real.pi * √(S.ℓ / S.g) / Real.cos (θ₀ / 2) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  have hc : 0 < Real.cos (θ₀ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hpow : (1 - Real.sin (θ₀ / 2) ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.cos (θ₀ / 2))⁻¹ := by
    rw [← Real.cos_sq', ← Real.rpow_two, ← Real.rpow_mul hc.le,
      show (2 : ℝ) * -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
  rw [periodFormula]
  calc 4 * √(S.ℓ / S.g) * Real.completeEllipticK (Real.sin (θ₀ / 2) ^ 2)
      ≤ 4 * √(S.ℓ / S.g) * (Real.pi / 2 * (1 - Real.sin (θ₀ / 2) ^ 2) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Real.completeEllipticK_le (sq_nonneg _) (Real.sin_half_sq_lt_one h)) (by positivity)
    _ = 2 * Real.pi * √(S.ℓ / S.g) / Real.cos (θ₀ / 2) := by
        rw [hpow]
        ring

/-- The period formula is at most the small-angle period divided by `cos (θ₀/2)`, for
  `|θ₀| < π`: `periodFormula_le` with `2π √(ℓ/g) = smallAnglePeriod`. Together with
  `smallAnglePeriod_le_periodFormula` this sandwiches the formula,
  `smallAnglePeriod ≤ periodFormula θ₀ ≤ smallAnglePeriod / cos (θ₀/2)`; the lower bound holds
  under the more general hypothesis `sin² (θ₀/2) < 1`, which `|θ₀| < π` implies
  (`Real.sin_half_sq_lt_one`). -/
lemma periodFormula_le' {θ₀ : ℝ} (h : |θ₀| < Real.pi) :
    S.periodFormula θ₀ ≤ S.smallAnglePeriod / Real.cos (θ₀ / 2) := by
  rw [smallAnglePeriod_eq]
  exact S.periodFormula_le h

/-!

## C. The period formula as four times the quarter period

The quarter period of the motion released from rest at `θ₀`, `0 < θ₀ < π`, is the definite
integral `√(ℓ/(2g)) ∫ θ in 0..θ₀, (cos θ - cos θ₀)^(-1/2)`
(`SimplePendulum.quarterPeriod_eq_integral`). The substitution `sin (θ/2) = sin (θ₀/2) sin φ`
turns that integral into `√2` times the complete elliptic integral `K(sin² (θ₀/2))`, so the
quarter period is `√(ℓ/g) K(sin² (θ₀/2))` and the period formula is four times it.

-/

/-!

### C.1. The substitution `sin (θ/2) = sin (θ₀/2) sin φ`

Writing `k = sin (θ₀/2)`, the substitution is the map `φ ↦ 2 arcsin (k sin φ)`, which increases
strictly from `0` to `θ₀` as `φ` runs over `[0, π/2]`. Along it `cos θ - cos θ₀ = 2 k² cos² φ`,
and its derivative `2 k cos φ / √(1 - k² sin² φ)` cancels the singular factor
`(cos θ - cos θ₀)^(-1/2)` up to the constant `√2`, leaving the integrand
`(1 - k² sin² φ)^(-1/2)` of `completeEllipticK`, which is continuous. The one-dimensional change
of variables formula transfers both the value and the integrability of the integral, so the
improper integral over the angle, singular at `θ = θ₀`, converges.

-/

section Substitution

open Real

/-- For `0 < θ₀ < π`, the substitution `φ ↦ 2 arcsin (sin (θ₀/2) sin φ)` has derivative
  `2 (1/√(1 - (sin (θ₀/2) sin φ)²)) (sin (θ₀/2) cos φ)` at every `φ`: its argument
  `sin (θ₀/2) sin φ` stays strictly between `-1` and `1`. -/
lemma hasDerivAt_periodSubstitution {θ₀ : ℝ} (h : |θ₀| < π) (φ : ℝ) :
    HasDerivAt (fun φ : ℝ => 2 * arcsin (sin (θ₀ / 2) * sin φ))
      (2 * (1 / √(1 - (sin (θ₀ / 2) * sin φ) ^ 2) * (sin (θ₀ / 2) * cos φ))) φ := by
  have hk := Real.sin_half_sq_lt_one h
  have hu : (sin (θ₀ / 2) * sin φ) ^ 2 < 1 := by
    rw [mul_pow]
    nlinarith [sin_sq_le_one φ, sq_nonneg (sin (θ₀ / 2))]
  have hu' : |sin (θ₀ / 2) * sin φ| < 1 := by
    rwa [← sq_lt_one_iff_abs_lt_one]
  obtain ⟨hu₁, hu₂⟩ := abs_lt.1 hu'
  exact ((hasDerivAt_arcsin hu₁.ne' hu₂.ne).comp φ
    ((hasDerivAt_sin φ).const_mul (sin (θ₀ / 2)))).const_mul 2

/-- For `0 < θ₀ < π` and `0 ≤ φ < π/2`, the Jacobian of the substitution
  `θ = 2 arcsin (sin (θ₀/2) sin φ)` times `(cos θ - cos θ₀)^(-1/2)` is `√2` times the integrand
  `(1 - sin² (θ₀/2) sin² φ)^(-1/2)` of `completeEllipticK`: along the substitution
  `cos θ - cos θ₀ = 2 sin² (θ₀/2) cos² φ`. -/
lemma abs_deriv_periodSubstitution_mul_rpow {θ₀ φ : ℝ} (h0 : 0 < θ₀) (hπ : θ₀ < π)
    (hφ : φ ∈ Set.Ico 0 (π / 2)) :
    |2 * (1 / √(1 - (sin (θ₀ / 2) * sin φ) ^ 2) * (sin (θ₀ / 2) * cos φ))| *
      (cos (2 * arcsin (sin (θ₀ / 2) * sin φ)) - cos θ₀) ^ (-(1 / 2 : ℝ)) =
      √2 * (1 - sin (θ₀ / 2) ^ 2 * sin φ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  set k := sin (θ₀ / 2) with hk_def
  have hk : 0 < k := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hk1 : k ^ 2 < 1 := Real.sin_half_sq_lt_one (by rw [abs_of_pos h0]; exact hπ)
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hφ.1], hφ.2⟩
  have hsc := sin_sq_add_cos_sq φ
  have hu : 0 < 1 - (k * sin φ) ^ 2 := by
    rw [mul_pow]
    nlinarith [sin_sq_le_one φ, sq_nonneg k]
  have hcos0 : cos θ₀ = 1 - 2 * k ^ 2 := by
    rw [show θ₀ = 2 * (θ₀ / 2) by ring, cos_two_mul, cos_sq', ← hk_def]
    ring
  have hcosf : cos (2 * arcsin (k * sin φ)) = 1 - 2 * (k * sin φ) ^ 2 := by
    rw [cos_two_mul, cos_arcsin, sq_sqrt hu.le]
    ring
  have hD : cos (2 * arcsin (k * sin φ)) - cos θ₀ = 2 * k ^ 2 * cos φ ^ 2 := by
    rw [hcosf, hcos0]
    linear_combination (-2 * k ^ 2) * hsc
  have hDpos : 0 < 2 * k ^ 2 * cos φ ^ 2 := by positivity
  have hE : 0 < 1 - k ^ 2 * sin φ ^ 2 := by rw [← mul_pow]; exact hu
  have hr {x : ℝ} (hx : 0 < x) : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hx.le]
    norm_num [rpow_neg_one]
  rw [hD]
  refine (pow_left_inj₀ (mul_nonneg (abs_nonneg _) (rpow_nonneg hDpos.le _))
    (mul_nonneg (sqrt_nonneg _) (rpow_nonneg hE.le _)) two_ne_zero).1 ?_
  simp only [mul_pow, div_pow, one_pow, sq_abs]
  rw [hr hDpos, hr hE, sq_sqrt zero_le_two, sq_sqrt hE.le]
  field_simp

/-- For `0 < θ₀ < π`, the substitution `φ ↦ 2 arcsin (sin (θ₀/2) sin φ)` increases strictly on
  `[0, π/2]`: its derivative is positive on `(0, π/2)`. -/
lemma strictMonoOn_periodSubstitution {θ₀ : ℝ} (h0 : 0 < θ₀) (hπ : θ₀ < π) :
    StrictMonoOn (fun φ : ℝ => 2 * arcsin (sin (θ₀ / 2) * sin φ)) (Set.Icc 0 (π / 2)) := by
  have h : |θ₀| < π := by rwa [abs_of_pos h0]
  have hk : 0 < sin (θ₀ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2))
    (fun φ _ => (hasDerivAt_periodSubstitution h φ).continuousAt.continuousWithinAt)
    fun φ hφ => ?_
  rw [interior_Icc] at hφ
  rw [(hasDerivAt_periodSubstitution h φ).deriv]
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hφ.1], hφ.2⟩
  have hs : 0 < √(1 - (sin (θ₀ / 2) * sin φ) ^ 2) := by
    refine sqrt_pos.2 ?_
    have hk1 := Real.sin_half_sq_lt_one h
    rw [mul_pow]
    nlinarith [sin_sq_le_one φ, sq_nonneg (sin (θ₀ / 2))]
  positivity

/-- For `0 < θ₀ < π`, the substitution `φ ↦ 2 arcsin (sin (θ₀/2) sin φ)` maps `[0, π/2)` onto
  the angles `[0, θ₀)`: it is continuous and strictly increasing, from `0` at `φ = 0` to `θ₀`
  at `φ = π/2`. -/
lemma image_periodSubstitution {θ₀ : ℝ} (h0 : 0 < θ₀) (hπ : θ₀ < π) :
    (fun φ : ℝ => 2 * arcsin (sin (θ₀ / 2) * sin φ)) '' Set.Ico 0 (π / 2) = Set.Ico 0 θ₀ := by
  have h : |θ₀| < π := by rwa [abs_of_pos h0]
  have hmono := strictMonoOn_periodSubstitution h0 hπ
  have hf0 : 2 * arcsin (sin (θ₀ / 2) * sin 0) = 0 := by simp
  have hfπ : 2 * arcsin (sin (θ₀ / 2) * sin (π / 2)) = θ₀ := by
    rw [sin_pi_div_two, mul_one, arcsin_sin (by linarith) (by linarith)]
    ring
  have hπ2 := pi_div_two_pos
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa only [hf0] using hmono.monotoneOn ⟨le_rfl, hπ2.le⟩ ⟨hφ.1, hφ.2.le⟩ hφ.1
    · simpa only [hfπ] using hmono ⟨hφ.1, hφ.2.le⟩ ⟨hπ2.le, le_rfl⟩ hφ.2
  · have hsub := intermediate_value_Ico hπ2.le
      (fun φ _ => (hasDerivAt_periodSubstitution h φ).continuousAt.continuousWithinAt)
    simp only [hf0, hfπ] at hsub
    exact hsub

/-- For `0 < θ₀ < π`, on `[0, π/2)` the integrand of the angle integral, transported by the
  substitution and multiplied by its Jacobian, is `√2` times the integrand of
  `completeEllipticK (sin² (θ₀/2))`. -/
lemma eqOn_periodSubstitution {θ₀ : ℝ} (h0 : 0 < θ₀) (hπ : θ₀ < π) :
    Set.EqOn (fun φ : ℝ => √2 * (1 - sin (θ₀ / 2) ^ 2 * sin φ ^ 2) ^ (-(1 / 2 : ℝ)))
      (fun φ => |2 * (1 / √(1 - (sin (θ₀ / 2) * sin φ) ^ 2) * (sin (θ₀ / 2) * cos φ))| •
        (cos (2 * arcsin (sin (θ₀ / 2) * sin φ)) - cos θ₀) ^ (-(1 / 2 : ℝ)))
      (Set.Ico 0 (π / 2)) :=
  fun _ hφ => (abs_deriv_periodSubstitution_mul_rpow h0 hπ hφ).symm

/-- For `0 < θ₀ < π`, the function `(cos θ - cos θ₀)^(-1/2)`, singular at `θ = θ₀`, is
  integrable on `[0, θ₀]`: the improper integral of the period converges. The substitution
  `sin (θ/2) = sin (θ₀/2) sin φ` transports it to the continuous integrand of
  `completeEllipticK`. -/
lemma intervalIntegrable_cos_sub_cos_rpow {θ₀ : ℝ} (h0 : 0 < θ₀) (hπ : θ₀ < π) :
    IntervalIntegrable (fun x : ℝ => (cos x - cos θ₀) ^ (-(1 / 2 : ℝ))) MeasureTheory.volume
      0 θ₀ := by
  have h : |θ₀| < π := by rwa [abs_of_pos h0]
  have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ico (fun φ _ => (hasDerivAt_periodSubstitution h φ).hasDerivWithinAt)
    ((strictMonoOn_periodSubstitution h0 hπ).injOn.mono Set.Ico_subset_Icc_self)
    (fun x : ℝ => (cos x - cos θ₀) ^ (-(1 / 2 : ℝ)))
  rw [image_periodSubstitution h0 hπ] at hiff
  have hK : MeasureTheory.IntegrableOn
      (fun φ : ℝ => √2 * (1 - sin (θ₀ / 2) ^ 2 * sin φ ^ 2) ^ (-(1 / 2 : ℝ)))
      (Set.Ico 0 (π / 2)) :=
    (((Real.continuous_completeEllipticK_integrand (Real.sin_half_sq_lt_one h)).const_mul
      √2).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le h0.le).2 ?_
  exact (hiff.2 (hK.congr_fun (eqOn_periodSubstitution h0 hπ) measurableSet_Ico)).mono_set
    Set.Ioo_subset_Ico_self

/-- The substitution `sin (θ/2) = sin (θ₀/2) sin φ`: for `0 < θ₀ < π`,
  `∫ θ in 0..θ₀, (cos θ - cos θ₀)^(-1/2) = √2 K(sin² (θ₀/2))`. The convergence of the
  improper integral is `intervalIntegrable_cos_sub_cos_rpow`. -/
lemma integral_cos_sub_cos_rpow_eq {θ₀ : ℝ} (h0 : 0 < θ₀) (hπ : θ₀ < π) :
    ∫ x in (0 : ℝ)..θ₀, (cos x - cos θ₀) ^ (-(1 / 2 : ℝ)) =
      √2 * completeEllipticK (sin (θ₀ / 2) ^ 2) := by
  have h : |θ₀| < π := by rwa [abs_of_pos h0]
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ico
    (fun φ _ => (hasDerivAt_periodSubstitution h φ).hasDerivWithinAt)
    ((strictMonoOn_periodSubstitution h0 hπ).injOn.mono Set.Ico_subset_Icc_self)
    (fun x : ℝ => (cos x - cos θ₀) ^ (-(1 / 2 : ℝ)))
  rw [image_periodSubstitution h0 hπ,
    ← MeasureTheory.setIntegral_congr_fun measurableSet_Ico (eqOn_periodSubstitution h0 hπ),
    MeasureTheory.integral_const_mul] at hjac
  rw [intervalIntegral.integral_of_le h0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Ico_eq_integral_Ioo, hjac, completeEllipticK_def,
    intervalIntegral.integral_of_le pi_div_two_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Ico_eq_integral_Ioo]

end Substitution

/-!

### C.2. The quarter period and the period formula

-/

open Time

/-- For a pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π`, the quarter period is
  `√(ℓ/g) K(sin² (θ₀/2))`: the definite integral of `quarterPeriod_eq_integral` evaluated by the
  substitution `integral_cos_sub_cos_rpow_eq`. -/
lemma quarterPeriod_eq_sqrt_mul_completeEllipticK
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < Real.pi) :
    quarterPeriod θ = √(S.ℓ / S.g) * Real.completeEllipticK (Real.sin (θ₀ / 2) ^ 2) := by
  have := S.ℓ_ne_zero
  have := S.g_ne_zero
  rw [S.quarterPeriod_eq_integral h hx0 hv0 hθ₀ hθ₀π, integral_cos_sub_cos_rpow_eq hθ₀ hθ₀π,
    ← mul_assoc, ← Real.sqrt_mul (div_nonneg S.ℓ_pos.le (by linarith [S.g_pos])),
    show S.ℓ / (2 * S.g) * 2 = S.ℓ / S.g by field_simp]

/-- The period formula is four times the quarter period: for a pendulum released from rest at
  an angle `θ₀` with `0 < θ₀ < π`, `periodFormula θ₀ = 4 quarterPeriod θ`, the quarter period
  being the time of the first descent from `θ₀` to the bottom of the swing
  (`isLeast_quarterPeriod`). -/
lemma periodFormula_eq_four_mul_quarterPeriod
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < Real.pi) :
    S.periodFormula θ₀ = 4 * quarterPeriod θ := by
  rw [S.quarterPeriod_eq_sqrt_mul_completeEllipticK h hx0 hv0 hθ₀ hθ₀π, periodFormula]
  ring

/-!

## D. The period of the motion released from rest

The motion released from rest at `θ₀`, `0 < θ₀ < π`, reaches the bottom of its swing at the
quarter period `Q`. Reflected through the bottom and reversed in time about the instant `Q`, it
is again a solution, with the same angle `0` and the same angular velocity at `Q`; by
uniqueness, `θ (Q + s) = -θ (Q - s)`. Together with the evenness of the motion in time
(`SimplePendulum.releasedFromRest_even`), half a period later the angle is reflected,
`θ (t + 2Q) = -θ t`, and after a full period `4Q = periodFormula θ₀` it returns:
the motion is periodic with period `periodFormula θ₀`. No smaller positive time is a period,
since the angle is below `θ₀` at every instant of `(0, 4Q)`.

Here the motion is any solution released from rest, given as a hypothesis; section E applies the
results to the motion `SimplePendulum.solution`, which exists by global existence.

-/

/-- For a pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π`, the motion is odd
  about the quarter period `Q`: `θ (Q + s) = -θ (Q - s)`. Both sides are solutions with the
  angle `0` and the same angular velocity at `s = 0`, so they agree by uniqueness. -/
lemma angle_quarterPeriod_add_eq_neg
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < Real.pi) (s : Time) :
    θ (⟨quarterPeriod θ⟩ + s) = -θ (⟨quarterPeriod θ⟩ - s) := by
  set q : Time := ⟨quarterPeriod θ⟩ with hq_def
  have hq : θ q = 0 := by
    ext i
    fin_cases i
    simpa using S.angle_quarterPeriod h hx0 hv0 hθ₀ hθ₀π
  have hx := isSolution_comp_add_const h q
  have hy : S.IsSolution (fun t => -θ (-t + q)) := isSolution_neg (isSolution_comp_neg hx)
  have h1 := deriv_comp_add_const_time θ q
  have h2 : ∂ₜ (fun t => θ (-t + q)) 0 = -∂ₜ θ q := by
    rw [Time.deriv_comp_neg (fun t => θ (t + q)) 0 (hx.contDiff.differentiable (by simp) _), h1]
    simp
  have h3 : ∂ₜ (fun t => -θ (-t + q)) 0 = ∂ₜ θ q := by
    rw [show (fun t => -θ (-t + q)) = -(fun t => θ (-t + q)) from rfl, Time.deriv_neg, h2,
      neg_neg]
  have heq := IsSolution.eq_of_initial hx hy (by simp [hq]) (by rw [h1, h3]; simp)
  have hs : θ (s + q) = -θ (-s + q) := congrFun heq s
  rw [add_comm, hs, neg_add_eq_sub]

/-- For a pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π`, half a period after
  any instant the angle is reflected through the bottom of the swing:
  `θ (t + 2 quarterPeriod θ) = -θ t`. -/
lemma angle_add_two_mul_quarterPeriod
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < Real.pi) (t : Time) :
    θ (t + ⟨2 * quarterPeriod θ⟩) = -θ t := by
  have hsym := S.angle_quarterPeriod_add_eq_neg h hx0 hv0 hθ₀ hθ₀π (t + ⟨quarterPeriod θ⟩)
  have h1 : t + ⟨2 * quarterPeriod θ⟩ = ⟨quarterPeriod θ⟩ + (t + ⟨quarterPeriod θ⟩) := by
    ext
    simp only [Time.add_val]
    ring
  have h2 : (⟨quarterPeriod θ⟩ : Time) - (t + ⟨quarterPeriod θ⟩) = -t := by abel
  rw [h1, hsym, h2, releasedFromRest_even h hv0]

/-- For a pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π`, the motion is periodic
  with period four times the quarter period. -/
lemma periodic_four_mul_quarterPeriod
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < Real.pi) :
    Function.Periodic θ ⟨4 * quarterPeriod θ⟩ := fun t => by
  have h4 : t + ⟨4 * quarterPeriod θ⟩ =
      (t + ⟨2 * quarterPeriod θ⟩) + ⟨2 * quarterPeriod θ⟩ := by
    ext
    simp only [Time.add_val]
    ring
  rw [h4, S.angle_add_two_mul_quarterPeriod h hx0 hv0 hθ₀ hθ₀π,
    S.angle_add_two_mul_quarterPeriod h hx0 hv0 hθ₀ hθ₀π, neg_neg]

/-- The period formula is a period of the motion: a pendulum released from rest at an angle
  `θ₀` with `0 < θ₀ < π` returns to the same angle after every time `periodFormula θ₀`
  (Landau & Lifshitz, §11, Problem 1). -/
lemma periodic_periodFormula
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < Real.pi) :
    Function.Periodic θ (S.periodFormula θ₀ : Time) := by
  rw [S.periodFormula_eq_four_mul_quarterPeriod h hx0 hv0 hθ₀ hθ₀π]
  exact S.periodic_four_mul_quarterPeriod h hx0 hv0 hθ₀ hθ₀π

/-- For a pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π`, the angle is
  nonnegative on `[-Q, Q]`, `Q` the quarter period: on `[0, Q]` it descends from `θ₀` to `0`, and
  the motion is even in time. -/
lemma angle_nonneg_of_abs_le_quarterPeriod
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < Real.pi) {τ : ℝ}
    (hτ : |τ| ≤ quarterPeriod θ) : 0 ≤ θ ⟨τ⟩ 0 := by
  have key {σ : ℝ} (hσ : σ ∈ Set.Icc 0 (quarterPeriod θ)) : 0 ≤ θ ⟨σ⟩ 0 := by
    rcases hσ.2.lt_or_eq with hlt | heq
    · exact (S.angle_pos_of_lt_quarterPeriod h hx0 hv0 hθ₀ hθ₀π ⟨hσ.1, hlt⟩).le
    · rw [heq, S.angle_quarterPeriod h hx0 hv0 hθ₀ hθ₀π]
  rcases le_total 0 τ with h0 | h0
  · exact key ⟨h0, (le_abs_self τ).trans hτ⟩
  · have heven := releasedFromRest_even h hv0 ⟨-τ⟩
    have hneg : -(⟨-τ⟩ : Time) = ⟨τ⟩ := by
      ext
      simp [Time.neg_val]
    rw [hneg] at heven
    rw [heven]
    exact key ⟨by linarith, (neg_le_abs τ).trans hτ⟩

/-- For a pendulum released from rest at an angle `θ₀` with `0 < θ₀ < π`, the angle is strictly
  below `θ₀` at every instant of `(0, 4Q)`, `Q` the quarter period: it descends strictly on
  `(0, Q]`, is not positive on `[Q, 3Q]` by the oddness about `Q`, and on `[3Q, 4Q)` it retraces
  the descent by periodicity and evenness. -/
lemma angle_lt_of_mem_Ioo_four_mul_quarterPeriod
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < Real.pi) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 (4 * quarterPeriod θ)) : θ ⟨τ⟩ 0 < θ₀ := by
  set Q := quarterPeriod θ with hQ_def
  have hQ := S.quarterPeriod_pos h hx0 hv0 hθ₀ hθ₀π
  have hanti := S.strictAntiOn_angle_quarterPeriod h hx0 hv0 hθ₀ hθ₀π
  have h0 : θ ⟨0⟩ 0 = θ₀ := by rw [show (⟨0⟩ : Time) = 0 from (Time.eq_zero_iff _).2 rfl, hx0]
  have hdesc {σ : ℝ} (hσ : σ ∈ Set.Ioc 0 Q) : θ ⟨σ⟩ 0 < θ₀ := by
    simpa only [h0] using hanti ⟨le_rfl, hQ.le⟩ ⟨hσ.1.le, hσ.2⟩ hσ.1
  by_cases h1 : τ ≤ Q
  · exact hdesc ⟨hτ.1, h1⟩
  by_cases h3 : τ ≤ 3 * Q
  · have hsym := S.angle_quarterPeriod_add_eq_neg h hx0 hv0 hθ₀ hθ₀π ⟨τ - Q⟩
    have ha : (⟨Q⟩ : Time) + ⟨τ - Q⟩ = ⟨τ⟩ := by ext; simp [Time.add_val]
    have hb : (⟨Q⟩ : Time) - ⟨τ - Q⟩ = ⟨2 * Q - τ⟩ := by ext; simp [Time.sub_val]; ring
    rw [ha, hb] at hsym
    rw [hsym, PiLp.neg_apply]
    have := S.angle_nonneg_of_abs_le_quarterPeriod h hx0 hv0 hθ₀ hθ₀π (τ := 2 * Q - τ)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith
  · have hper := S.periodic_four_mul_quarterPeriod h hx0 hv0 hθ₀ hθ₀π ⟨τ - 4 * Q⟩
    have ha : (⟨τ - 4 * Q⟩ : Time) + ⟨4 * Q⟩ = ⟨τ⟩ := by ext; simp [Time.add_val]
    rw [ha] at hper
    have heven := releasedFromRest_even h hv0 ⟨4 * Q - τ⟩
    have hb : -(⟨4 * Q - τ⟩ : Time) = ⟨τ - 4 * Q⟩ := by ext; simp [Time.neg_val]
    rw [hb] at heven
    rw [hper, heven]
    exact hdesc ⟨by linarith [hτ.2], by linarith⟩

/-- The period formula is the period of the motion: for a pendulum released from rest at an
  angle `θ₀` with `0 < θ₀ < π`, `periodFormula θ₀` is the least positive period of the motion
  (Landau & Lifshitz, §11, Problem 1). A smaller positive period `T` would bring the angle back
  to `θ₀` at the instant `T`, while it is below `θ₀` throughout `(0, periodFormula θ₀)`. -/
lemma isLeast_periodFormula
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < Real.pi) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic θ (T : Time)} (S.periodFormula θ₀) := by
  refine ⟨⟨S.periodFormula_pos (Real.sin_half_sq_lt_one (by rwa [abs_of_pos hθ₀])),
    S.periodic_periodFormula h hx0 hv0 hθ₀ hθ₀π⟩, fun T ⟨hT, hper⟩ => not_lt.1 fun hlt => ?_⟩
  rw [S.periodFormula_eq_four_mul_quarterPeriod h hx0 hv0 hθ₀ hθ₀π] at hlt
  have hlt' := S.angle_lt_of_mem_Ioo_four_mul_quarterPeriod h hx0 hv0 hθ₀ hθ₀π ⟨hT, hlt⟩
  have hT0 : θ ⟨T⟩ = θ 0 := by simpa using hper 0
  rw [hT0, hx0] at hlt'
  exact lt_irrefl _ hlt'

/-!

## E. The period with no hypothesis on the motion

The results of sections C and D, and of `SimplePendulum/ReleasedFromRest.lean`, hold for any
solution released from rest. By global existence (`SimplePendulum.exists_isSolution`) such a
solution exists for every amplitude: `solution (EuclideanSpace.single 0 θ₀) 0`, the motion
released from rest at `θ₀`, which by uniqueness is the only one
(`SimplePendulum.IsSolution.eq_solution`). For it the hypotheses are discharged, and the period
of libration is `periodFormula θ₀` unconditionally.

-/

/-- The motion released from rest at `θ₀` starts at the angle `θ₀`. -/
lemma solution_single_zero_apply (θ₀ : ℝ) :
    S.solution (EuclideanSpace.single 0 θ₀) 0 0 0 = θ₀ := by
  simp

/-- The quarter period of the motion released from rest at `θ₀`, `0 < θ₀ < π`, is
  `√(ℓ/(2g)) ∫ θ in 0..θ₀, (cos θ - cos θ₀)^(-1/2)`. -/
lemma quarterPeriod_solution_eq_integral {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < Real.pi) :
    quarterPeriod (S.solution (EuclideanSpace.single 0 θ₀) 0) =
      √(S.ℓ / (2 * S.g)) *
        ∫ x in (0 : ℝ)..θ₀, (Real.cos x - Real.cos θ₀) ^ (-(1 / 2 : ℝ)) :=
  S.quarterPeriod_eq_integral (S.isSolution_solution _ _) (S.solution_single_zero_apply θ₀)
    (S.deriv_solution_zero _ _) hθ₀ hθ₀π

/-- The quarter period of the motion released from rest at `θ₀`, `0 < θ₀ < π`, is
  `√(ℓ/g) K(sin² (θ₀/2))`, a quarter of `periodFormula θ₀`. -/
lemma quarterPeriod_solution_eq_sqrt_mul_completeEllipticK {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hθ₀π : θ₀ < Real.pi) :
    quarterPeriod (S.solution (EuclideanSpace.single 0 θ₀) 0) =
      √(S.ℓ / S.g) * Real.completeEllipticK (Real.sin (θ₀ / 2) ^ 2) :=
  S.quarterPeriod_eq_sqrt_mul_completeEllipticK (S.isSolution_solution _ _)
    (S.solution_single_zero_apply θ₀) (S.deriv_solution_zero _ _) hθ₀ hθ₀π

/-- The motion released from rest at `θ₀`, `0 < θ₀ < π`, is periodic with period
  `periodFormula θ₀`. -/
lemma periodic_solution_periodFormula {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < Real.pi) :
    Function.Periodic (S.solution (EuclideanSpace.single 0 θ₀) 0) (S.periodFormula θ₀ : Time) :=
  S.periodic_periodFormula (S.isSolution_solution _ _) (S.solution_single_zero_apply θ₀)
    (S.deriv_solution_zero _ _) hθ₀ hθ₀π

/-- **The period of the simple pendulum.** The motion of the simple pendulum released from rest
  at the amplitude `θ₀`, `0 < θ₀ < π`, has least positive period
  `periodFormula θ₀ = 4 √(ℓ/g) K(sin² (θ₀/2))` (Landau & Lifshitz, §11, Problem 1). -/
lemma isLeast_periodFormula_solution {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀π : θ₀ < Real.pi) :
    IsLeast {T : ℝ | 0 < T ∧ Function.Periodic (S.solution (EuclideanSpace.single 0 θ₀) 0)
      (T : Time)} (S.periodFormula θ₀) :=
  S.isLeast_periodFormula (S.isSolution_solution _ _) (S.solution_single_zero_apply θ₀)
    (S.deriv_solution_zero _ _) hθ₀ hθ₀π

end SimplePendulum

end ClassicalMechanics
