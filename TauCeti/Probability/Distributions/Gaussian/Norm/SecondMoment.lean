/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Norm.Basic
import TauCeti.Probability.Distributions.Gaussian.Norm.ConvexOrder
import TauCeti.Probability.Distributions.Gaussian.Norm.Stein
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Moments of a Gaussian seminorm in terms of its second moment

Let `μ` be a centred Gaussian measure on a separable real Banach space and let `p` be a continuous
seminorm, with second moment `v = ∫ p ^ 2 ∂μ`. Among all such pairs with a given `v`, the even
moments and the exponential square moments of `p` are largest for the absolute value of a centred
real Gaussian variable of variance `v`:

`∫ p ^ (2k) ∂μ ≤ (2k - 1)‼ v ^ k` and `∫ exp (δ p ^ 2) ∂μ ≤ (1 - 2 δ v) ^ (-1/2)`

for every real `δ` with `2 δ v < 1`. The constants depend neither on the dimension nor on the
seminorm.

## Main results

* `ProbabilityTheory.IsGaussian.integral_seminorm_pow_add_two_le`: the recursion
  `∫ p ^ (m + 2) ∂μ ≤ (m + 1) * (∫ p ^ 2 ∂μ) * ∫ p ^ m ∂μ`.
* `ProbabilityTheory.IsGaussian.integral_seminorm_pow_two_mul_le`,
  `ProbabilityTheory.IsGaussian.eLpNorm_seminorm_two_mul_pow_le`: the sharp bound for the even
  moments, for integrals and for `eLpNorm`.
* `ProbabilityTheory.IsGaussian.integrable_exp_mul_seminorm_sq`,
  `ProbabilityTheory.IsGaussian.integral_exp_mul_seminorm_sq_le`: the sharp exponential square
  bound.

## Implementation notes

The recursion is the case `F t = t ^ m` of the Stein inequality
`ProbabilityTheory.IsGaussian.integral_comp_seminorm_mul_sq_le`, and the even moments follow by
induction. The exponential bound tests the convex order between `p ^ 2` and the square of the real
Gaussian variable with `u ↦ exp (δ * u)`
(`ProbabilityTheory.IsGaussian.integrable_and_integral_comp_seminorm_sq_le`). The same upper bound
for the `L^q` norm with any real `2 ≤ q < ∞` is `ProbabilityTheory.IsGaussian.eLpNorm_seminorm_le`.
For `q ≤ 2` the comparison is reversed, see `ProbabilityTheory.IsGaussian.le_eLpNorm_seminorm`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.2.7, p. 24, proves an exponential square bound with a constant
  that is not optimal.
-/

public section

open MeasureTheory Real Set
open scoped NNReal Nat

namespace ProbabilityTheory.IsGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  {p : Seminorm ℝ E}

/-- **Moment recursion for a Gaussian seminorm.** Let `μ` be a centred Gaussian measure on a
separable real Banach space and `p` a continuous seminorm. Then
`∫ p ^ (m + 2) ∂μ ≤ (m + 1) * (∫ p ^ 2 ∂μ) * ∫ p ^ m ∂μ` for every natural number `m`. Equality
holds for the absolute value on the real line. -/
theorem integral_seminorm_pow_add_two_le (hμ : μ[id] = 0) (hp : Continuous p) (m : ℕ) :
    ∫ x, p x ^ (m + 2) ∂μ ≤ (m + 1) * (∫ x, p x ^ 2 ∂μ) * ∫ x, p x ^ m ∂μ := by
  -- This is the Stein inequality for `F t = t ^ m`.
  have h := integral_comp_seminorm_mul_sq_le (F := fun t ↦ t ^ m) (F' := fun t ↦ m * t ^ (m - 1))
    (C := m) (n := m - 1) hμ hp (fun t _ ↦ (hasDerivAt_pow m t).hasDerivWithinAt)
    (fun t ht ↦ by positivity) fun t ht ↦ by gcongr; linarith
  have hF (t : ℝ) : t * (m * t ^ (m - 1)) = m * t ^ m := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · rw [mul_left_comm, mul_pow_sub_one hm.ne']
  simp only [← pow_add, hF, integral_const_mul] at h
  linarith

/-- **Sharp even moments of a Gaussian seminorm.** Let `μ` be a centred Gaussian measure on a
separable real Banach space and `p` a continuous seminorm. Then
`∫ p ^ (2k) ∂μ ≤ (2k - 1)‼ * (∫ p ^ 2 ∂μ) ^ k` for every natural number `k`: the even moments of
`p` are at most those of a centred real Gaussian variable with the same second moment. -/
theorem integral_seminorm_pow_two_mul_le (hμ : μ[id] = 0) (hp : Continuous p) (k : ℕ) :
    ∫ x, p x ^ (2 * k) ∂μ ≤ (2 * k - 1 : ℕ)‼ * (∫ x, p x ^ 2 ∂μ) ^ k := by
  have : 0 ≤ ∫ x, p x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  induction k with
  | zero => simp
  | succ k ih =>
    calc ∫ x, p x ^ (2 * k + 2) ∂μ
        ≤ ((2 * k : ℕ) + 1) * (∫ x, p x ^ 2 ∂μ) * ∫ x, p x ^ (2 * k) ∂μ :=
          integral_seminorm_pow_add_two_le hμ hp (2 * k)
      _ ≤ ((2 * k : ℕ) + 1) * (∫ x, p x ^ 2 ∂μ) *
          ((2 * k - 1 : ℕ)‼ * (∫ x, p x ^ 2 ∂μ) ^ k) := by gcongr
      _ = (2 * (k + 1) - 1 : ℕ)‼ * (∫ x, p x ^ 2 ∂μ) ^ (k + 1) := by
          rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one]
          push_cast
          ring

/-- The sharp even moments of a Gaussian seminorm, in terms of `eLpNorm`. For a centred Gaussian
measure on a separable real Banach space and a continuous seminorm `p`, the `2k`-th power of the
`L^(2k)` norm of `p` is at most `(2k - 1)‼` times the `2k`-th power of its `L²` norm. -/
theorem eLpNorm_seminorm_two_mul_pow_le (hμ : μ[id] = 0) (hp : Continuous p) (k : ℕ) :
    eLpNorm p (2 * k : ℕ) μ ^ (2 * k) ≤ (2 * k - 1 : ℕ)‼ * eLpNorm p 2 μ ^ (2 * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hnorm {n : ℕ} (hn : n ≠ 0) : eLpNorm p n μ ^ n = ENNReal.ofReal (∫ x, p x ^ n ∂μ) := by
    rw [← TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow hn hp.aestronglyMeasurable,
      lintegral_enorm_seminorm_pow hp]
  have h2k : eLpNorm p 2 μ ^ (2 * k) = ENNReal.ofReal ((∫ x, p x ^ 2 ∂μ) ^ k) := by
    have h2 : eLpNorm p 2 μ ^ 2 = ENNReal.ofReal (∫ x, p x ^ 2 ∂μ) := by
      simpa only [Nat.cast_ofNat] using hnorm two_ne_zero
    rw [pow_mul, h2, ENNReal.ofReal_pow (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [hnorm (by positivity), h2k, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (integral_seminorm_pow_two_mul_le hμ hp k)

private theorem integrable_and_integral_exp_mul_seminorm_sq_le (hμ : μ[id] = 0)
    (hp : Continuous p) {δ : ℝ} (hsmall : 2 * δ * ∫ x, p x ^ 2 ∂μ < 1) :
    Integrable (fun x ↦ exp (δ * p x ^ 2)) μ ∧
      ∫ x, exp (δ * p x ^ 2) ∂μ ≤ (√(1 - 2 * δ * ∫ x, p x ^ 2 ∂μ))⁻¹ := by
  -- Test the convex order with `u ↦ exp (δ * u)`, which is convex for either sign of `δ`.
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, ∫ x, p x ^ 2 ∂μ = v :=
    ⟨⟨_, integral_nonneg fun _ ↦ sq_nonneg _⟩, rfl⟩
  have hid : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) := .id
  have hconv : ConvexOn ℝ univ fun u : ℝ ↦ exp (δ * u) := by
    simpa only [Function.comp_def, LinearMap.mulLeft_apply, preimage_univ] using
      convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ δ)
  have hcont : ContinuousOn (fun u : ℝ ↦ exp (δ * u)) (Ici 0) := by fun_prop
  rw [hv] at hsmall ⊢
  rw [← hid.integral_exp_mul_sq_gaussianReal δ]
  have h := integrable_and_integral_comp_seminorm_sq_le hμ hp hv
    (hconv.subset (subset_univ _) (convex_Ici 0))
    hcont.lowerSemicontinuousOn ((hid.integrable_exp_mul_sq_gaussianReal_iff δ).2 hsmall)
  exact h

/-- **Exponential square integrability of a Gaussian seminorm.** Let `μ` be a centred Gaussian
measure on a separable real Banach space and `p` a continuous seminorm. Then `exp (δ * p ^ 2)` is
integrable for every real `δ` with `2 * δ * ∫ p ^ 2 ∂μ < 1`. -/
theorem integrable_exp_mul_seminorm_sq (hμ : μ[id] = 0) (hp : Continuous p) {δ : ℝ}
    (hsmall : 2 * δ * ∫ x, p x ^ 2 ∂μ < 1) : Integrable (fun x ↦ exp (δ * p x ^ 2)) μ :=
  (integrable_and_integral_exp_mul_seminorm_sq_le hμ hp hsmall).1

/-- **Sharp exponential square bound for a Gaussian seminorm.** Let `μ` be a centred Gaussian
measure on a separable real Banach space and `p` a continuous seminorm with second moment
`v = ∫ p ^ 2 ∂μ`. Then `∫ exp (δ * p ^ 2) ∂μ ≤ (1 - 2 * δ * v) ^ (-1/2)` for every real `δ`, of
either sign, with `2 * δ * v < 1`. Equality holds for the absolute value on the real line. -/
theorem integral_exp_mul_seminorm_sq_le (hμ : μ[id] = 0) (hp : Continuous p) {δ : ℝ}
    (hsmall : 2 * δ * ∫ x, p x ^ 2 ∂μ < 1) :
    ∫ x, exp (δ * p x ^ 2) ∂μ ≤ (√(1 - 2 * δ * ∫ x, p x ^ 2 ∂μ))⁻¹ :=
  (integrable_and_integral_exp_mul_seminorm_sq_le hμ hp hsmall).2

end ProbabilityTheory.IsGaussian
