/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SubGaussian.Vector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Data.Nat.Factorial.DoubleFactorial
import TauCeti.MeasureTheory.Integral.SumSqPow

/-!
# Even moments of sub-Gaussian variables and vectors

A real random variable `X` with a sub-Gaussian moment generating function of variance proxy `c`
satisfies `𝔼 X ^ (2m) ≤ (e m c) ^ m` for every `m`. Consequently a sub-Gaussian vector `x` of
variance proxy `c` in a real inner product space of finite dimension `d` satisfies
`𝔼 ‖x‖ ^ (2m) ≤ (d e m c) ^ m`, that is, `‖x‖_{2m} ≤ √(d e m c)`. The growth `√m` of the
`L^{2m}` norms is that of a Gaussian. For a complex random variable `d = 2`.

The scalar bound compares `(t X) ^ (2m) / (2m)!` with one term of the power series of
`cosh (t X)`, whose expectation is at most `exp (c t² / 2)`, and takes `t² = 2m / c`.

## Main results

* `ProbabilityTheory.HasSubgaussianMGF.integral_pow_two_mul_le`: `𝔼 X ^ (2m) ≤ (e m c) ^ m`.
* `TauCeti.IsSubgaussianVector.integral_norm_pow_two_mul_le`: `𝔼 ‖x‖ ^ (2m) ≤ (d e m c) ^ m`.
* `TauCeti.IsSubgaussianVector.eLpNorm_two_mul_le`: `‖x‖_{2m} ≤ √(d e m c)`.

## References

* R. Vershynin, *High-Dimensional Probability* (2018), §2.5.
-/

public section

open MeasureTheory ProbabilityTheory Real Module
open scoped ENNReal NNReal Nat RealInnerProductSpace

namespace ProbabilityTheory.HasSubgaussianMGF

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}

/-- The even moments of a sub-Gaussian variable, with a free parameter `t`:
`t ^ (2m) 𝔼 X ^ (2m) ≤ (2m)! exp (c t² / 2)`. -/
private theorem pow_mul_integral_pow_two_mul_le (h : HasSubgaussianMGF X c μ) (m : ℕ) (t : ℝ) :
    t ^ (2 * m) * ∫ ω, X ω ^ (2 * m) ∂μ ≤ (2 * m)! * exp (c * t ^ 2 / 2) := by
  have hint (s : ℝ) : Integrable (fun ω ↦ exp (s * X ω)) μ := h.integrable_exp_mul s
  have hpt (ω : Ω) : t ^ (2 * m) * X ω ^ (2 * m) ≤
      (2 * m)! * ((exp (t * X ω) + exp (-t * X ω)) / 2) := by
    have hterm : (t * X ω) ^ (2 * m) / (2 * m)! ≤ cosh (t * X ω) :=
      le_hasSum (Real.hasSum_cosh (t * X ω)) m fun n _ ↦
        div_nonneg ((even_two_mul n).pow_nonneg _) (Nat.cast_nonneg _)
    rwa [cosh_eq, div_le_iff₀' (by positivity), mul_pow, ← neg_mul] at hterm
  calc t ^ (2 * m) * ∫ ω, X ω ^ (2 * m) ∂μ
      = ∫ ω, t ^ (2 * m) * X ω ^ (2 * m) ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ ω, (2 * m)! * ((exp (t * X ω) + exp (-t * X ω)) / 2) ∂μ :=
        integral_mono_of_nonneg
          (.of_forall fun ω ↦ mul_nonneg ((even_two_mul m).pow_nonneg _)
            ((even_two_mul m).pow_nonneg _))
          ((((hint t).add (hint (-t))).div_const 2).const_mul _) (.of_forall hpt)
    _ = (2 * m)! * ((mgf X μ t + mgf X μ (-t)) / 2) := by
        rw [integral_const_mul, integral_div, integral_add (hint t) (hint (-t)), mgf, mgf]
    _ ≤ (2 * m)! * exp (c * t ^ 2 / 2) := by
        have h₁ := h.mgf_le t
        have h₂ := h.mgf_le (-t)
        rw [neg_sq] at h₂
        gcongr
        linarith

/-- **Even moments of a sub-Gaussian variable.** If `X` has a sub-Gaussian moment generating
function with variance proxy `c`, then `𝔼 X ^ (2m) ≤ (e m c) ^ m` for every `m`. -/
theorem integral_pow_two_mul_le (h : HasSubgaussianMGF X c μ) (m : ℕ) :
    ∫ ω, X ω ^ (2 * m) ∂μ ≤ (exp 1 * m * c) ^ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using h.measureReal_univ_le_one
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (fun ω ↦ X ω ^ (2 * m)) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      h.ae_eq_zero_of_hasSubgaussianMGF_zero.mono fun ω hω ↦ by simp [hω, hm]
    simp [integral_congr_ae h0, hm]
  -- `(2m)! = 2 ^ m m! (2m - 1)‼ ≤ 2 ^ m m ^ m m ^ m`
  have hfact : ((2 * m)! : ℝ) ≤ 2 ^ m * m ^ m * m ^ m := by
    rw [Nat.factorial_two_mul_eq_mul_doubleFactorial]
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left _ m.factorial_le_pow)
      m.doubleFactorial_two_mul_sub_one_le_pow
  have hsq : √(2 * m / c) ^ 2 = 2 * m / c := sq_sqrt (by positivity)
  have key := h.pow_mul_integral_pow_two_mul_le m √(2 * m / c)
  rw [pow_mul, hsq, show (c : ℝ) * (2 * m / c) / 2 = m by field_simp,
    ← le_div_iff₀' (by positivity)] at key
  calc ∫ ω, X ω ^ (2 * m) ∂μ ≤ (2 * m)! * exp m / (2 * m / c) ^ m := key
    _ ≤ 2 ^ m * m ^ m * m ^ m * exp m / (2 * m / c) ^ m := by gcongr
    _ = (exp 1 * m * c) ^ m := by
        rw [← exp_one_pow, div_pow, mul_pow, mul_pow, mul_pow]
        field_simp

end ProbabilityTheory.HasSubgaussianMGF

namespace TauCeti.IsSubgaussianVector

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : Ω → E} {c : ℝ≥0}

/-- **Even moments of a sub-Gaussian vector.** A sub-Gaussian vector `x` of variance proxy `c` in a
real inner product space of finite dimension `d` satisfies `𝔼 ‖x‖ ^ (2m) ≤ (d e m c) ^ m` for
every `m`. -/
theorem integral_norm_pow_two_mul_le (h : IsSubgaussianVector x c μ) (m : ℕ) :
    ∫ ω, ‖x ω‖ ^ (2 * m) ∂μ ≤ (finrank ℝ E * exp 1 * m * c) ^ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using (h.hasSubgaussianMGF_inner 0).measureReal_univ_le_one
  let b := stdOrthonormalBasis ℝ E
  have hb (i) : HasSubgaussianMGF (fun ω ↦ ⟪b i, x ω⟫) c μ := by
    simpa using h.hasSubgaussianMGF_inner (b i)
  calc ∫ ω, ‖x ω‖ ^ (2 * m) ∂μ = ∫ ω, (∑ i, ⟪b i, x ω⟫ ^ 2) ^ m ∂μ := by
        simp_rw [pow_mul, ← b.sum_sq_inner_right]
    _ ≤ (exp 1 * m) ^ m * (∑ _i : Fin (finrank ℝ E), (c : ℝ)) ^ m :=
        integral_sum_sq_pow_le hm (fun _ ↦ c.coe_nonneg)
          (fun i ↦ (MemLp.integrable_norm_pow (p := 2 * m) ((hb i).memLp (2 * m : ℕ))
            (by omega)).congr (.of_forall fun ω ↦ (even_two_mul m).pow_abs _))
          (fun i ↦ by simpa [mul_pow] using (hb i).integral_pow_two_mul_le m)
    _ = (finrank ℝ E * exp 1 * m * c) ^ m := by
        rw [← mul_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The `L^{2m}` norm of a sub-Gaussian vector of variance proxy `c` in a real inner product space
of finite dimension `d` is at most `√(d e m c)`, for every `m`. -/
theorem eLpNorm_two_mul_le (h : IsSubgaussianVector x c μ) (m : ℕ) :
    eLpNorm x (2 * m) μ ≤ ENNReal.ofReal √(finrank ℝ E * exp 1 * m * c) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [eLpNorm_exponent_zero (h.memLp 1).aestronglyMeasurable]
  have hp0 : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hm
  have hmem : MemLp x (2 * m : ℕ) μ := mod_cast h.memLp (2 * m : ℕ)
  rw [show (2 * m : ℝ≥0∞) = (2 * m : ℕ) by push_cast; rfl,
    hmem.eLpNorm_eq_integral_rpow_norm hp0 (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast]
  simp_rw [rpow_natCast]
  refine ENNReal.ofReal_le_ofReal ((rpow_inv_le_iff_of_pos (by positivity) (sqrt_nonneg _)
    (by positivity)).2 ((h.integral_norm_pow_two_mul_le m).trans_eq ?_))
  rw [rpow_natCast, pow_mul, sq_sqrt (by positivity)]

end TauCeti.IsSubgaussianVector
