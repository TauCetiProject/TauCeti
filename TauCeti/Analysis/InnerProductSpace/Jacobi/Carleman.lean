/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Jacobi.Deficiency
public import TauCeti.Analysis.InnerProductSpace.Jacobi.Moment
import TauCeti.Analysis.Inequalities.Carleman
import TauCeti.Analysis.SpecialFunctions.Exp.OneAddInvPow

/-!
# Carleman's condition for Jacobi matrices

Let `a b : ℕ → ℝ` be the entries of a Jacobi matrix. If no off-diagonal entry `aₙ` vanishes and
`∑ₙ 1 / |aₙ| = ∞`, then the minimal Jacobi operator on `ℓ²(ℕ, ℂ)` is essentially self-adjoint, for
every diagonal `b`. Indeed Green's identity for `p_z` and its complex conjugate gives
`|Im z| ∑_{k ≤ n} |pₖ(z)|² ≤ |aₙ| |pₙ(z)| |pₙ₊₁(z)|`, where the sum is at least `|p₀(z)|² = 1`. So
if `p_z` were square summable for some nonreal `z`, then `∑ₙ 1 / |aₙ|` would be finite.

The condition is related to the moments `sₙ = (τⁿ e₀)₀` of the matrix by the estimate
`∑_{n=1}^{N} s₂ₙ^(-1/(2n)) ≤ e ∑_{k < N} 1 / |aₖ|`, which follows from `(a₀ ⋯ aₙ₋₁)² ≤ s₂ₙ` and
Carleman's inequality.

## Main statements

* `TauCeti.JacobiMatrix.abs_im_mul_sum_sq_norm_firstKindSeq_le`: the bound of the partial sums of
  `|pₖ(z)|²` by the boundary term, if `a₀, …, aₙ` do not vanish.
* `TauCeti.JacobiMatrix.not_memℓp_firstKindSeq_of_tsum_inv_eq_top`: if no `aₙ` vanishes and
  `∑ₙ 1 / |aₙ| = ∞`, then `p_z ∉ ℓ²` for every nonreal `z`.
* `TauCeti.JacobiMatrix.isSelfAdjoint_closure_jacobiMin_of_tsum_inv_eq_top`: **Carleman's
  condition**, if no `aₙ` vanishes and `∑ₙ 1 / |aₙ| = ∞`, then the minimal operator is essentially
  self-adjoint.
* `TauCeti.JacobiMatrix.sum_jacobiMoment_rpow_le`: the bound of the partial sums of
  `s₂ₙ^(-1/(2n))`, if the entries `aₖ` that occur in it do not vanish.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  Corollary 6.19, pp. 131–132, and (6.11), p. 132.
-/

public section

open Finset
open scoped ENNReal ComplexConjugate

namespace TauCeti.JacobiMatrix

variable {a : ℕ → ℝ}

/-- For every `z`, `|Im z| ∑_{k ≤ n} |pₖ(z)|² ≤ |aₙ| |pₙ(z)| |pₙ₊₁(z)|`, provided `a₀, …, aₙ` do not
vanish. -/
theorem abs_im_mul_sum_sq_norm_firstKindSeq_le {n : ℕ} (ha : ∀ k ≤ n, a k ≠ 0) (b : ℕ → ℝ)
    (z : ℂ) : |z.im| * ∑ k ∈ range (n + 1), ‖firstKindSeq a b z k‖ ^ 2 ≤
      |a n| * (‖firstKindSeq a b z n‖ * ‖firstKindSeq a b z (n + 1)‖) := by
  have hsol (w : ℂ) (k : ℕ) (hk : k ≤ n) : jacobiExpr a b (firstKindSeq a b w) k =
      0 * (Pi.single 0 1 : ℕ → ℂ) k + w * firstKindSeq a b w k := by
    rw [jacobiExpr_firstKindSeq_apply (ha k hk), zero_mul, zero_add]
  have hW := wronskian_eq_of_jacobiExpr (hsol z) (hsol (conj z))
  have hsum : ∑ k ∈ range (n + 1), firstKindSeq a b z k * firstKindSeq a b (conj z) k =
      ((∑ k ∈ range (n + 1), ‖firstKindSeq a b z k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun k _ ↦ by rw [firstKindSeq_conj, Complex.mul_conj']; norm_cast
  rw [hsum, zero_mul, mul_zero, sub_zero, zero_add, Complex.sub_conj, wronskian_def] at hW
  have hn := congrArg norm hW
  have hS : 0 ≤ ∑ k ∈ range (n + 1), ‖firstKindSeq a b z k‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle := norm_sub_le (firstKindSeq a b z (n + 1) * firstKindSeq a b (conj z) n)
    (firstKindSeq a b z n * firstKindSeq a b (conj z) (n + 1))
  simp only [firstKindSeq_conj, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, abs_two, abs_of_nonneg hS] at hn hle
  have := mul_le_mul_of_nonneg_left hle (abs_nonneg (a n))
  linarith

/-- If `∑ₙ 1 / |aₙ| = ∞` and no `aₙ` vanishes, then `p_z = (pₙ(z))ₙ` is not square summable for
nonreal `z`. -/
theorem not_memℓp_firstKindSeq_of_tsum_inv_eq_top (ha : ∀ n, a n ≠ 0)
    (h : ∑' n, ‖a n‖ₑ⁻¹ = ∞) (b : ℕ → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ¬ Memℓp (firstKindSeq a b z) 2 := fun hp ↦ by
  have hsq : Summable fun n ↦ ‖firstKindSeq a b z n‖ ^ 2 := by
    simpa using hp.summable (by simp)
  have hle (n : ℕ) : ‖(a n)⁻¹‖ ≤ |z.im|⁻¹ *
      (‖firstKindSeq a b z n‖ ^ 2 + ‖firstKindSeq a b z (n + 1)‖ ^ 2) := by
    have h₀ : 1 ≤ ∑ k ∈ range (n + 1), ‖firstKindSeq a b z k‖ ^ 2 := by
      have h := single_le_sum (f := fun k ↦ ‖firstKindSeq a b z k‖ ^ 2)
        (fun k _ ↦ sq_nonneg _) (mem_range.2 n.succ_pos)
      rwa [firstKindSeq_zero, norm_one, one_pow] at h
    have h₁ := (le_mul_of_one_le_right (abs_nonneg z.im) h₀).trans
      (abs_im_mul_sum_sq_norm_firstKindSeq_le (fun k _ ↦ ha k) b z)
    rw [norm_inv, Real.norm_eq_abs, inv_le_iff_one_le_mul₀' (abs_pos.2 (ha n)), mul_left_comm,
      ← div_eq_inv_mul, one_le_div (abs_pos.2 hz)]
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    nlinarith [two_mul_le_add_sq ‖firstKindSeq a b z n‖ ‖firstKindSeq a b z (n + 1)‖,
      mul_nonneg (norm_nonneg (firstKindSeq a b z n)) (norm_nonneg (firstKindSeq a b z (n + 1)))]
  have hsum : Summable fun n ↦ ‖(a n)⁻¹‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
      ((hsq.add ((summable_nat_add_iff 1).2 hsq)).mul_left _)
  refine (tsum_eNorm_ne_top_iff_summable_norm.2 hsum) ?_
  simpa only [eNorm_inv (ha _)] using h

/-- **Carleman's condition for Jacobi matrices** (Schmüdgen 2017, Corollary 6.19). If no
off-diagonal entry `aₙ` vanishes and `∑ₙ 1 / |aₙ| = ∞`, then the minimal Jacobi operator is
essentially self-adjoint, for every diagonal `b`. -/
theorem isSelfAdjoint_closure_jacobiMin_of_tsum_inv_eq_top (ha : ∀ n, a n ≠ 0)
    (h : ∑' n, ‖a n‖ₑ⁻¹ = ∞) (b : ℕ → ℝ) : IsSelfAdjoint (jacobiMin a b).closure :=
  (isSelfAdjoint_closure_jacobiMin_iff ha b).2 fun _ hz ↦
    not_memℓp_firstKindSeq_of_tsum_inv_eq_top ha h b hz

/-- `∑_{n=1}^{N} s₂ₙ^(-1/(2n)) ≤ e ∑_{k < N} 1 / |aₖ|` for the moments `sₙ = (τⁿ e₀)₀` of a Jacobi
matrix, provided `a₀, …, a_{N-1}` do not vanish. The bound `(a₀ ⋯ aₙ₋₁)² ≤ s₂ₙ` is
Schmüdgen 2017, (6.11), p. 132, and Carleman's inequality gives the constant `e`. -/
theorem sum_jacobiMoment_rpow_le {N : ℕ} (ha : ∀ k < N, a k ≠ 0) (b : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, jacobiMoment a b (2 * n) ^ (-(1 / (2 * n : ℝ))) ≤
      Real.exp 1 * ∑ k ∈ range N, |a k|⁻¹ := by
  have hterm (n : ℕ) (hn : n ∈ range N) :
      ENNReal.ofReal (jacobiMoment a b (2 * (n + 1)) ^ (-(1 / (2 * (n + 1 : ℕ) : ℝ)))) ≤
        (∏ k ∈ range (n + 1), ENNReal.ofReal |a k|⁻¹) ^ ((n : ℝ) + 1)⁻¹ := by
    have hP : 0 < ∏ k ∈ range (n + 1), |a k| := prod_pos fun k hk ↦
      abs_pos.2 (ha k ((mem_range_succ_iff.1 hk).trans_lt (mem_range.1 hn)))
    have hs : (∏ k ∈ range (n + 1), |a k|) ^ 2 ≤ jacobiMoment a b (2 * (n + 1)) := by
      rw [← abs_prod, sq_abs]
      exact sq_prod_le_jacobiMoment a b (n + 1)
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_nonpos (by positivity) hs
      (by rw [neg_nonpos]; positivity)).trans_eq ?_)
    rw [prod_inv_distrib, Real.inv_rpow hP.le, ← Real.rpow_neg hP.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hP.le]
    congr 1
    push_cast
    field_simp
  have hcoef (n : ℕ) : (1 + ((n : ℝ) + 1)⁻¹) ^ (n + 1) ≤ Real.exp 1 := by
    simpa using (Real.one_add_inv_pow_lt_exp (n := n + 1)).le
  have hnonneg (n : ℕ) : 0 ≤ jacobiMoment a b (2 * n) ^ (-(1 / (2 * n : ℝ))) :=
    Real.rpow_nonneg ((sq_nonneg _).trans (sq_prod_le_jacobiMoment a b n)) _
  rw [range_eq_Ico, ← Ico_add_one_right_eq_Icc, ← sum_Ico_add' _ 0 N 1, ← range_eq_Ico,
    ← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.exp_pos 1).le (sum_nonneg fun _ _ ↦ inv_nonneg.2 (abs_nonneg _))),
    ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnonneg (n + 1), mul_sum,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  refine (sum_le_sum hterm).trans ((carleman_sum_range_le_sum_one_add_inv_pow _ N).trans ?_)
  refine sum_le_sum fun n _ ↦ ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos 1).le]
  gcongr
  exact hcoef n

end TauCeti.JacobiMatrix
