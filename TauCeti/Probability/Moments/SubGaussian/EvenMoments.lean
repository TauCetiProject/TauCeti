/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SubGaussian.Vector
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Even moments of sub-Gaussian variables and vectors

A real random variable `X` with a sub-Gaussian moment-generating function of variance proxy `c`
satisfies `𝔼 X ^ (2m) ≤ m! (e c) ^ m` for every `m`. This follows from
`(t X) ^ (2m) / (2m)! ≤ cosh (t X)` at `t ^ 2 = 2m / c`.

Summing over the coordinates in an orthonormal basis, a sub-Gaussian vector `x` in a real inner
product space of finite dimension `d` satisfies `𝔼 ‖x‖ ^ (2m) ≤ m! (d e c) ^ m`, and hence
`‖x‖_{2m} ≤ √(m d e c)`. For `d = 2` this bounds the moments of a complex random variable whose
real projections are all sub-Gaussian.

## Main results

* `ProbabilityTheory.HasSubgaussianMGF.integral_pow_two_mul_le`: the even moments of a
  sub-Gaussian variable.
* `TauCeti.IsSubgaussianVector.integral_norm_pow_two_mul_le`: the even moments of a sub-Gaussian
  vector.
* `TauCeti.IsSubgaussianVector.eLpNorm_two_mul_le`: the same bound for the `L^{2m}` norm.

## References

* R. Vershynin, *High-Dimensional Probability* (2018), Proposition 2.5.2.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- One term of the power series of `cosh`. -/
private theorem pow_two_mul_div_factorial_le_cosh (x : ℝ) (m : ℕ) :
    x ^ (2 * m) / (2 * m)! ≤ cosh x :=
  le_hasSum x.hasSum_cosh m fun n _ ↦ div_nonneg ((even_two_mul n).pow_nonneg x) (by positivity)

/-- **Even moments of a sub-Gaussian variable.** If `X` is sub-Gaussian with variance proxy `c`,
then `𝔼 X ^ (2m) ≤ m! (e c) ^ m`. -/
theorem ProbabilityTheory.HasSubgaussianMGF.integral_pow_two_mul_le {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) (m : ℕ) :
    ∫ ω, X ω ^ (2 * m) ∂μ ≤ m ! * (exp 1 * c) ^ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using h.measureReal_univ_le_one
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (fun ω ↦ X ω ^ (2 * m)) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      h.ae_eq_zero_of_hasSubgaussianMGF_zero.mono fun ω hω ↦ by simp [hω, hm]
    simp [integral_congr_ae h0, hm]
  set t : ℝ := √(2 * m / c)
  have ht : t ^ 2 = 2 * m / c := sq_sqrt (by positivity)
  have hmgf {s : ℝ} (hs : s ^ 2 = t ^ 2) : ∫ ω, exp (s * X ω) ∂μ ≤ exp m := by
    refine (h.mgf_le s).trans_eq ?_
    rw [hs, ht]
    congr 1
    field_simp
  have hcosh : ∫ ω, cosh (t * X ω) ∂μ ≤ exp m := by
    simp_rw [cosh_eq, ← neg_mul]
    rw [integral_div, integral_add (h.integrable_exp_mul t) (h.integrable_exp_mul (-t))]
    linarith [hmgf (s := t) rfl, hmgf (s := -t) (neg_sq t)]
  have hint : Integrable (fun ω ↦ cosh (t * X ω)) μ := by
    simp_rw [cosh_eq, ← neg_mul]
    exact ((h.integrable_exp_mul t).add (h.integrable_exp_mul (-t))).div_const 2
  -- Integrate `(t X) ^ (2m) ≤ (2m)! cosh (t X)`.
  have hkey : (2 * m / c : ℝ) ^ m * ∫ ω, X ω ^ (2 * m) ∂μ ≤ (2 * m)! * exp m := by
    rw [← ht, ← pow_mul, ← integral_const_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcosh (by positivity))
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg
      (.of_forall fun ω ↦ mul_nonneg (by positivity) ((even_two_mul m).pow_nonneg _))
      (hint.const_mul _) (.of_forall fun ω ↦ ?_)
    have := pow_two_mul_div_factorial_le_cosh (t * X ω) m
    rwa [div_le_iff₀' (by positivity), mul_pow] at this
  have hfac : ((2 * m)! : ℝ) ≤ (2 * m) ^ m * m ! := mod_cast Nat.factorial_two_mul_le m
  refine le_of_mul_le_mul_left (hkey.trans ?_) (by positivity : (0 : ℝ) < (2 * m / c) ^ m)
  calc ((2 * m)! : ℝ) * exp m ≤ (2 * m) ^ m * m ! * exp m := by gcongr
    _ = (2 * m / c) ^ m * (m ! * (exp 1 * c) ^ m) := by
      rw [← exp_one_pow, div_pow, mul_pow (exp 1)]
      field_simp

namespace TauCeti.IsSubgaussianVector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {x : Ω → E} {c : ℝ≥0}

/-- **Even moments of a sub-Gaussian vector.** If `x` is a sub-Gaussian vector with variance
proxy `c` in a space of finite dimension `d`, then `𝔼 ‖x‖ ^ (2m) ≤ m! (d e c) ^ m`. -/
theorem integral_norm_pow_two_mul_le (h : IsSubgaussianVector x c μ) (m : ℕ) :
    ∫ ω, ‖x ω‖ ^ (2 * m) ∂μ ≤ m ! * (Module.finrank ℝ E * exp 1 * c) ^ m := by
  rcases m with _ | n
  · simpa using (h.hasSubgaussianMGF_inner 0).measureReal_univ_le_one
  set d := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  have hX (i : Fin d) : HasSubgaussianMGF (fun ω ↦ ⟪b i, x ω⟫) c μ :=
    (h.hasSubgaussianMGF_inner (b i)).mono (by simp)
  have hpt (ω : Ω) : ‖x ω‖ ^ (2 * (n + 1)) ≤ d ^ n * ∑ i, ⟪b i, x ω⟫ ^ (2 * (n + 1)) := by
    have h1 := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun i ↦ ⟪b i, x ω⟫ ^ 2)
      (fun i _ ↦ sq_nonneg _) n
    simp only [← pow_mul, Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ∑ i, ⟪b i, x ω⟫ ^ 2 = ‖x ω‖ ^ 2 := by
      simpa using b.sum_sq_norm_inner_right (x ω)
    rw [h2, ← pow_mul] at h1
    rcases Nat.eq_zero_or_pos d with hd | hd
    · have : Subsingleton E := Module.finrank_zero_iff.1 hd
      simp [Subsingleton.elim (x ω) 0]
    · rwa [div_le_iff₀' (by positivity)] at h1
  have hint (i : Fin d) : Integrable (fun ω ↦ ⟪b i, x ω⟫ ^ (2 * (n + 1))) μ := by
    simpa [Even.pow_abs (even_two_mul (n + 1))] using
      ((hX i).memLp (2 * (n + 1) : ℕ)).integrable_norm_pow (by simp)
  calc ∫ ω, ‖x ω‖ ^ (2 * (n + 1)) ∂μ
      ≤ ∫ ω, d ^ n * ∑ i, ⟪b i, x ω⟫ ^ (2 * (n + 1)) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun ω ↦ by positivity)
          ((integrable_finsetSum _ fun i _ ↦ hint i).const_mul _) (.of_forall hpt)
    _ = d ^ n * ∑ i, ∫ ω, ⟪b i, x ω⟫ ^ (2 * (n + 1)) ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
    _ ≤ d ^ n * ∑ _i : Fin d, (n + 1)! * (exp 1 * c) ^ (n + 1) := by
        gcongr with i
        exact (hX i).integral_pow_two_mul_le (n + 1)
    _ = (n + 1)! * (d * exp 1 * c) ^ (n + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **`L^{2m}` norms of a sub-Gaussian vector.** If `x` is a sub-Gaussian vector with variance
proxy `c` in a space of finite dimension `d`, then `‖x‖_{2m} ≤ √(m d e c)`. -/
theorem eLpNorm_two_mul_le (h : IsSubgaussianVector x c μ) (m : ℕ) :
    eLpNorm x (2 * m) μ ≤ ENNReal.ofReal √(m * (Module.finrank ℝ E * exp 1 * c)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [eLpNorm_exponent_zero h.integrable.aestronglyMeasurable]
  have hp : (2 * m : ℝ≥0∞) = ((2 * m : ℕ) : ℝ≥0∞) := by push_cast; rfl
  have hmem : MemLp x (2 * m : ℕ) μ := h.memLp (2 * m : ℕ)
  rw [hp, hmem.eLpNorm_eq_integral_rpow_norm (by simpa using hm) (ENNReal.natCast_ne_top _)]
  simp only [ENNReal.toReal_natCast, rpow_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity), rpow_natCast,
    pow_mul, sq_sqrt (by positivity), mul_pow]
  refine (h.integral_norm_pow_two_mul_le m).trans ?_
  gcongr
  exact_mod_cast Nat.factorial_le_pow m

end TauCeti.IsSubgaussianVector
