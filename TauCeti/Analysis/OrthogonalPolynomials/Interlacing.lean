/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Zeros
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.OrthogonalPolynomials.ChristoffelDarboux
import TauCeti.Analysis.OrthogonalPolynomials.System

/-!
# Interlacing of the zeros of consecutive orthogonal polynomials

For an orthogonality measure `μ`, the zeros `y₀ < ⋯ < yₙ` of the monic orthogonal polynomial
`p_{n+1} = monic μ (n + 1)` and the zeros `x₀ < ⋯ < x_{n-1}` of `p_n = monic μ n` interlace
strictly: `yᵢ < xᵢ < yᵢ₊₁` (DLMF §18.2(vi)).

The proof follows Andrews–Askey–Roy, Theorem 5.4.2. Since the zeros of `p_{n+1}` are simple and
`p_{n+1}` is monic, `(-1)^{n-j} p'_{n+1}(yⱼ) > 0`. The Christoffel–Darboux inequality
`p'_{n+1} p_n - p'_n p_{n+1} > 0` evaluated at `yⱼ` then gives `(-1)^{n-j} p_n(yⱼ) > 0`, so `p_n`
changes sign on each of the `n` intervals `(yᵢ, yᵢ₊₁)` and has a zero in each. These are `n`
distinct zeros of `p_n`, in increasing order, so they are its zeros `xᵢ`.

## Main results

* `IsOrthogonalityMeasure.neg_one_pow_mul_eval_derivative_monic_zeros_pos`: the derivative of
  `monic μ n` alternates in sign at its zeros, `(-1)^{n-1-j} p_n'(x_j) > 0`.
* `IsOrthogonalityMeasure.neg_one_pow_mul_eval_monic_zeros_succ_pos`: `p_n` alternates in sign
  at the zeros of `p_{n+1}`, `(-1)^{n-j} p_n(y_j) > 0`.
* `IsOrthogonalityMeasure.zeros_interlace`: `yᵢ < xᵢ < yᵢ₊₁`.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 5.4.2, p. 254.
* G. Szegő, *Orthogonal Polynomials*, 4th ed., AMS Colloquium Publications 23, 1975,
  Theorem 3.3.2, p. 46.
* NIST Digital Library of Mathematical Functions, §18.2(vi), <https://dlmf.nist.gov/18.2.vi>.
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

namespace IsOrthogonalityMeasure

variable {μ : Measure ℝ} (hμ : IsOrthogonalityMeasure μ)
include hμ

/-- **The derivative alternates in sign at the zeros.** For an orthogonality measure `μ`, the
derivative of `monic μ n` at its `j`-th zero has the sign `(-1)^{n-1-j}`. -/
theorem neg_one_pow_mul_eval_derivative_monic_zeros_pos (n : ℕ) (j : Fin n) :
    0 < (-1 : ℝ) ^ (n - 1 - j : ℕ) * (derivative (monic μ n)).eval (zeros μ n j) := by
  classical
  set y := zeros μ n
  have hy := hμ.zeros_strictMono n
  -- `p'(yⱼ) = ∏_{a ≠ j} (yⱼ - yₐ)`
  have hder : (derivative (monic μ n)).eval (y j) =
      ∏ a ∈ Finset.univ.erase j, (y j - y a) := by
    rw [hμ.monic_eq_prod_zeros, derivative_prod_finset, eval_finsetSum,
      Finset.sum_eq_single j (fun b _ hbj => ?_) (by simp)]
    · simp [eval_prod, y]
    · rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hbj,
        Finset.mem_univ j⟩) (by simp [y]), zero_mul]
  -- split the factors at `j`; those with `a > j` are negative
  have hsplit : Finset.univ.erase j = Finset.Iio j ∪ Finset.Ioi j := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
      Finset.mem_Ioi]
    exact ⟨lt_or_gt_of_ne, fun h => h.elim ne_of_lt ne_of_gt⟩
  have hneg : ∏ a ∈ Finset.Ioi j, (y j - y a) =
      (-1 : ℝ) ^ (n - 1 - j : ℕ) * ∏ a ∈ Finset.Ioi j, (y a - y j) := by
    rw [← Fin.card_Ioi, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by ring
  rw [hder, hsplit, Finset.prod_union (Finset.disjoint_left.2 fun a ha hb => by
    simp only [Finset.mem_Iio, Finset.mem_Ioi] at ha hb; exact lt_asymm ha hb), hneg]
  have hs : ((-1 : ℝ) ^ (n - 1 - j : ℕ)) * (-1) ^ (n - 1 - j : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  convert mul_pos (Finset.prod_pos fun a ha => sub_pos.2 (hy (Finset.mem_Iio.1 ha)))
    (Finset.prod_pos fun a ha => sub_pos.2 (hy (Finset.mem_Ioi.1 ha))) using 1
  linear_combination (∏ a ∈ Finset.Iio j, (y j - y a)) * (∏ a ∈ Finset.Ioi j, (y a - y j)) * hs

/-- **`p_n` alternates in sign at the zeros of `p_{n+1}`.** For an orthogonality measure `μ`,
`monic μ n` at the `j`-th zero of `monic μ (n + 1)` has the sign `(-1)^{n-j}`. -/
theorem neg_one_pow_mul_eval_monic_zeros_succ_pos (n : ℕ) (j : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (n - j : ℕ) * (monic μ n).eval (zeros μ (n + 1) j) := by
  have hbr := (isOrthogonal_monic hμ.integrable_pow).eval_derivative_mul_eval_sub_pos hμ
    (n := n)
    (by rw [(monic_monic μ n).leadingCoeff, (monic_monic μ (n + 1)).leadingCoeff]; norm_num)
    (zeros μ (n + 1) j)
  rw [hμ.eval_monic_zeros, mul_zero, sub_zero] at hbr
  have hd := hμ.neg_one_pow_mul_eval_derivative_monic_zeros_pos (n + 1) j
  rw [add_tsub_cancel_right] at hd
  -- `(s p') (p' q) = (s q) p'²` with `s = (-1)^{n-j}`
  by_contra hneg
  have h := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg)
    (sq_nonneg ((derivative (monic μ (n + 1))).eval (zeros μ (n + 1) j)))
  nlinarith [mul_pos hd hbr]

/-- **The zeros of consecutive orthogonal polynomials interlace** (DLMF §18.2(vi)). For an
orthogonality measure `μ`, the `i`-th zero of `monic μ n` lies strictly between the `i`-th and
the `(i + 1)`-st zeros of `monic μ (n + 1)`. -/
theorem zeros_interlace (n : ℕ) (i : Fin n) :
    zeros μ (n + 1) i.castSucc < zeros μ n i ∧ zeros μ n i < zeros μ (n + 1) i.succ := by
  set y := zeros μ (n + 1)
  have hy := hμ.zeros_strictMono (n + 1)
  -- `p_n` has a zero `r i` in each interval `(y i, y (i + 1))`
  have hroot (i : Fin n) : ∃ r ∈ Set.Ioo (y i.castSucc) (y i.succ), (monic μ n).eval r = 0 := by
    have h₁ := hμ.neg_one_pow_mul_eval_monic_zeros_succ_pos n i.castSucc
    have h₂ := hμ.neg_one_pow_mul_eval_monic_zeros_succ_pos n i.succ
    have hpow : (-1 : ℝ) ^ (n - i : ℕ) = -(-1) ^ (n - (i + 1) : ℕ) := by
      rw [show n - i = n - (i + 1) + 1 by omega, pow_succ]
      ring
    simp only [Fin.val_castSucc, Fin.val_succ, hpow] at h₁ h₂
    have hlt := hy (Fin.castSucc_lt_succ (i := i))
    have hcont := (monic μ n).continuous.continuousOn (s := Set.Icc (y i.castSucc) (y i.succ))
    rcases neg_one_pow_eq_or ℝ (n - (i + 1)) with h | h <;> rw [h] at h₁ h₂
    · exact intermediate_value_Ioo hlt.le hcont ⟨by linarith, by linarith⟩
    · exact intermediate_value_Ioo' hlt.le hcont ⟨by linarith, by linarith⟩
  choose r hr hr0 using hroot
  have hr_mono : StrictMono r := fun a b hab => (hr a).2.trans_le
    ((hy.monotone (Fin.le_def.2 (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))).trans
      (hr b).1.le)
  -- the `r i` are `n` distinct zeros of `p_n`, so they are its zeros in increasing order
  have hrange : Set.range r = Set.range (zeros μ n) := by
    refine Set.eq_of_subset_of_ncard_le (fun x ⟨i, hi⟩ => ?_) ?_ (Set.finite_range _)
    · exact (hμ.mem_roots_monic_iff).1 ((mem_roots (monic_ne_zero μ n)).2 (hi ▸ hr0 i))
    · rw [Set.ncard_range_of_injective hr_mono.injective,
        Set.ncard_range_of_injective (hμ.zeros_injective n)]
  rw [← (hr_mono.range_inj_of_wellFoundedLT (hμ.zeros_strictMono n)).1 hrange]
  exact hr i

end IsOrthogonalityMeasure

end TauCeti.OrthogonalPolynomials
