/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Absorb

/-!
# Hardy's inequality for series with weights

For `p > 1` and weights `wₙ ≥ 0`, the weighted means `αₙ = (∑_{k ≤ n} w k a k) / Wₙ` with
`Wₙ = ∑_{k ≤ n} w k` satisfy

`∑ₙ wₙ αₙ ^ p ≤ (p / (p - 1)) ^ p ∑ₙ wₙ aₙ ^ p`.

The finite sections are stated for real `wₙ, aₙ ≥ 0`, and the series for arbitrary sequences in
`ℝ≥0∞`, where weights `0` and `∞` are allowed. A mean with vanishing total weight is the junk value
`0` (as is `0 / 0` in `ℝ` and in `ℝ≥0∞`); since it is multiplied by `wₙ = 0`, it does not enter.
Taking `wₙ = 1` gives Hardy's inequality for finite sections (`TauCeti.sum_range_hardy_le`,
`TauCeti.sum_range_hardy_rpow_le_mul_sum`).

## Main results

* `TauCeti.sum_range_hardy_weighted_rpow_le_mul_sum`: Elliott's telescoped inequality with weights,
  `(p - 1) ∑_{n < N} wₙ αₙ ^ p ≤ p ∑_{n < N} wₙ aₙ αₙ ^ (p - 1)` for `p ≥ 0`.
* `TauCeti.sum_range_hardy_weighted_le`: the weighted inequality for finite sections.
* `TauCeti.tsum_hardy_weighted_le`: the weighted inequality for series in `ℝ≥0∞`.

## Proof route

Elliott's proof with weights (Hardy–Littlewood–Pólya, p. 247). With `wₙ aₙ = Wₙ αₙ - Wₙ₋₁ αₙ₋₁`
and Young's inequality `p αₙ ^ (p - 1) αₙ₋₁ ≤ (p - 1) αₙ ^ p + αₙ₋₁ ^ p`,
`(p - 1) wₙ αₙ ^ p - p wₙ aₙ αₙ ^ (p - 1) ≤ Wₙ₋₁ αₙ₋₁ ^ p - Wₙ αₙ ^ p`, which telescopes.
Hölder's inequality for the factors `wₙ ^ (1 / p) aₙ` and `wₙ ^ (1 - 1 / p) αₙ ^ (p - 1)` and
absorption of `(∑ wₙ αₙ ^ p) ^ (1 - 1 / p)` give the finite sections. For the series in `ℝ≥0∞`,
when `∑ wₙ aₙ ^ p` is finite every product `wₙ aₙ` is finite, the means up to the first infinite
weight are those of the real parts, and the later means vanish.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 332, p. 247.
-/

public section

open Finset
open scoped ENNReal

namespace TauCeti

/-- A weighted mean `(∑_{k < m} w k a k) / ∑_{k < m} w k` of nonnegative values with nonnegative
weights is nonnegative. -/
private theorem weighted_mean_nonneg {w a : ℕ → ℝ} {m : ℕ} (hw : ∀ k < m, 0 ≤ w k)
    (ha : ∀ k < m, 0 ≤ a k) : 0 ≤ (∑ k ∈ range m, w k * a k) / ∑ k ∈ range m, w k :=
  div_nonneg (sum_nonneg fun k hk ↦ mul_nonneg (hw k (mem_range.1 hk)) (ha k (mem_range.1 hk)))
    (sum_nonneg fun k hk ↦ hw k (mem_range.1 hk))

/-- Elliott's step with weights. With `Wₙ = ∑_{k < n} w k`, `βₙ = (∑_{k < n} w k a k) / Wₙ`,
`p ≥ 1`, nonnegative weights and nonnegative `a k` for `k ≤ n`,
`(p - 1) wₙ βₙ₊₁ ^ p - p wₙ aₙ βₙ₊₁ ^ (p - 1) ≤ Wₙ βₙ ^ p - Wₙ₊₁ βₙ₊₁ ^ p`. -/
private theorem weighted_hardy_step {p : ℝ} (hp : 1 ≤ p) {w a : ℕ → ℝ} {n : ℕ}
    (hw : ∀ k ≤ n, 0 ≤ w k) (ha : ∀ k ≤ n, 0 ≤ a k) :
    (p - 1) * (w n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ p) -
        p * (w n * a n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ (p - 1))
      ≤ (∑ k ∈ range n, w k) * ((∑ k ∈ range n, w k * a k) / ∑ k ∈ range n, w k) ^ p -
        (∑ k ∈ range (n + 1), w k) *
          ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ p := by
  have hw' : ∀ k ∈ range (n + 1), 0 ≤ w k := fun k hk ↦ hw k (Nat.lt_succ_iff.1 (mem_range.1 hk))
  have hV : 0 ≤ ∑ k ∈ range n, w k := sum_nonneg fun k hk ↦ hw' k (range_mono n.le_succ hk)
  have hx0 : 0 ≤ (∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k :=
    weighted_mean_nonneg (fun k hk ↦ hw k (Nat.lt_succ_iff.1 hk))
      fun k hk ↦ ha k (Nat.lt_succ_iff.1 hk)
  have hy0 : 0 ≤ (∑ k ∈ range n, w k * a k) / ∑ k ∈ range n, w k :=
    weighted_mean_nonneg (fun k hk ↦ hw k hk.le) fun k hk ↦ ha k hk.le
  -- `Wₘ βₘ = ∑_{k < m} w k a k` for `m ≤ n + 1`, also when `Wₘ = 0`.
  have hW : ∀ m ≤ n + 1, (∑ k ∈ range m, w k) * ((∑ k ∈ range m, w k * a k) /
      ∑ k ∈ range m, w k) = ∑ k ∈ range m, w k * a k := fun m hm ↦
    mul_div_cancel_of_imp' fun h ↦ sum_eq_zero fun k hk ↦ by
      rw [(sum_eq_zero_iff_of_nonneg fun i hi ↦ hw' i
        (mem_range.2 ((mem_range.1 hi).trans_le hm))).1 h k hk, zero_mul]
  -- `wₙ aₙ = Wₙ₊₁ βₙ₊₁ - Wₙ βₙ`.
  have hdiff := congrArg₂ (· - ·) (hW (n + 1) le_rfl) (hW n n.le_succ)
  generalize (∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k = x at hx0 hdiff ⊢
  generalize (∑ k ∈ range n, w k * a k) / ∑ k ∈ range n, w k = y at hy0 hdiff ⊢
  simp only [sum_range_succ _ n, add_sub_cancel_left] at hdiff ⊢
  generalize ∑ k ∈ range n, w k = V at hV hdiff ⊢
  -- For `p = 1` both sides are `-wₙ aₙ`.
  rcases hp.eq_or_lt with rfl | hp
  · simp only [sub_self, zero_mul, one_mul, Real.rpow_one, Real.rpow_zero, mul_one]
    linarith
  -- Young's inequality `p x ^ (p - 1) y ≤ (p - 1) x ^ p + y ^ p`.
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hyoung := Real.young_inequality_of_nonneg hy0 (Real.rpow_nonneg hx0 (p - 1)) hpq
  rw [← Real.rpow_mul hx0, mul_div_cancel₀ _ (sub_pos.2 hp).ne'] at hyoung
  have hsplit : x ^ p = x ^ (p - 1) * x := by
    rw [← Real.rpow_add_one' hx0 (by linarith), sub_add_cancel]
  have hp0 : 0 < p := by linarith
  have hyoung' : p * (y * x ^ (p - 1)) ≤ (p - 1) * x ^ p + y ^ p := by
    have h := mul_le_mul_of_nonneg_left hyoung hp0.le
    have e : p * (y ^ p / p + x ^ p / (p / (p - 1))) = (p - 1) * x ^ p + y ^ p := by
      field_simp; ring
    linarith
  have key : (p - 1) * (w n * x ^ p) - p * (w n * a n * x ^ (p - 1)) =
      (p - 1) * (w n * x ^ p) - p * ((V + w n) * x ^ p) + p * (V * (y * x ^ (p - 1))) := by
    rw [← hdiff, hsplit]; ring
  rw [key]
  nlinarith [mul_le_mul_of_nonneg_left hyoung' hV]

/-- **Elliott's telescoped inequality with weights.** For `p ≥ 0`, every `N` and real numbers
`wₙ, aₙ ≥ 0` for `n < N`, the weighted means `αₙ = (∑_{k ≤ n} w k a k) / ∑_{k ≤ n} w k` satisfy
`(p - 1) ∑_{n < N} wₙ αₙ ^ p ≤ p ∑_{n < N} wₙ aₙ αₙ ^ (p - 1)`. A mean with vanishing total
weight is `0`. -/
theorem sum_range_hardy_weighted_rpow_le_mul_sum {p : ℝ} (hp : 0 ≤ p) {w a : ℕ → ℝ} {N : ℕ}
    (hw : ∀ n ∈ range N, 0 ≤ w n) (ha : ∀ n ∈ range N, 0 ≤ a n) :
    (p - 1) * ∑ n ∈ range N,
        w n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ p ≤
      p * ∑ n ∈ range N,
        w n * a n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ (p - 1) := by
  have hα0 : ∀ n ∈ range N,
      0 ≤ (∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k := fun n hn ↦
    weighted_mean_nonneg (fun k hk ↦ hw k (mem_range.2 (hk.trans_le (mem_range.1 hn))))
      fun k hk ↦ ha k (mem_range.2 (hk.trans_le (mem_range.1 hn)))
  -- For `p ≤ 1` the left side is `≤ 0` and the right side is `≥ 0`.
  rcases le_or_gt p 1 with hp1 | hp
  · have hL := sum_nonneg fun n hn ↦ mul_nonneg (hw n hn) (Real.rpow_nonneg (hα0 n hn) p)
    have hR := sum_nonneg fun n hn ↦
      mul_nonneg (mul_nonneg (hw n hn) (ha n hn)) (Real.rpow_nonneg (hα0 n hn) (p - 1))
    nlinarith
  have hsum := sum_le_sum fun n (hn : n ∈ range N) ↦ weighted_hardy_step hp.le (n := n)
    (fun k hk ↦ hw k (mem_range.2 (hk.trans_lt (mem_range.1 hn))))
    (fun k hk ↦ ha k (mem_range.2 (hk.trans_lt (mem_range.1 hn))))
  -- The right sides telescope to `-W_N β_N ^ p ≤ 0`.
  rw [sum_range_sub' (fun n ↦ (∑ k ∈ range n, w k) *
    ((∑ k ∈ range n, w k * a k) / ∑ k ∈ range n, w k) ^ p) N] at hsum
  have hrem : 0 ≤ (∑ k ∈ range N, w k) * ((∑ k ∈ range N, w k * a k) / ∑ k ∈ range N, w k) ^ p :=
    mul_nonneg (sum_nonneg hw) (Real.rpow_nonneg
      (weighted_mean_nonneg (fun k hk ↦ hw k (mem_range.2 hk)) fun k hk ↦ ha k (mem_range.2 hk)) p)
  simp only [sum_range_zero, zero_mul, zero_sub] at hsum
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  linarith

/-- **Hardy's inequality for weighted finite sections.** For `p > 1`, every `N` and real numbers
`wₙ, aₙ ≥ 0` for `n < N`, the weighted means `αₙ = (∑_{k ≤ n} w k a k) / ∑_{k ≤ n} w k` satisfy
`∑_{n < N} wₙ αₙ ^ p ≤ (p / (p - 1)) ^ p ∑_{n < N} wₙ aₙ ^ p`. A mean with vanishing total weight
is `0`. -/
theorem sum_range_hardy_weighted_le {p : ℝ} (hp : 1 < p) {w a : ℕ → ℝ} {N : ℕ}
    (hw : ∀ n ∈ range N, 0 ≤ w n) (ha : ∀ n ∈ range N, 0 ≤ a n) :
    ∑ n ∈ range N, w n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ p ≤
      (p / (p - 1)) ^ p * ∑ n ∈ range N, w n * a n ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hα0 : ∀ n ∈ range N,
      0 ≤ (∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k := fun n hn ↦
    weighted_mean_nonneg (fun k hk ↦ hw k (mem_range.2 (hk.trans_le (mem_range.1 hn))))
      fun k hk ↦ ha k (mem_range.2 (hk.trans_le (mem_range.1 hn)))
  have htel := sum_range_hardy_weighted_rpow_le_mul_sum hp0.le hw ha
  -- Hölder's inequality with the exponents `p` and `p / (p - 1)`, for the factors
  -- `wₙ ^ (1 / p) aₙ` and `wₙ ^ (1 - 1 / p) αₙ ^ (p - 1)`.
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (range N) hpq
    (f := fun n ↦ w n ^ p⁻¹ * a n)
    (g := fun n ↦ w n ^ (1 - p⁻¹) *
      ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ (p - 1))
    (fun n hn ↦ mul_nonneg (Real.rpow_nonneg (hw n hn) _) (ha n hn))
    (fun n hn ↦ mul_nonneg (Real.rpow_nonneg (hw n hn) _) (Real.rpow_nonneg (hα0 n hn) _))
  have hfg : ∀ n ∈ range N, w n ^ p⁻¹ * a n * (w n ^ (1 - p⁻¹) *
      ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ (p - 1)) =
      w n * a n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ (p - 1) :=
    fun n hn ↦ by
      rw [mul_mul_mul_comm, ← Real.rpow_add' (hw n hn) (by simp), add_sub_cancel,
        Real.rpow_one, ← mul_assoc]
  have hf : ∀ n ∈ range N, (w n ^ p⁻¹ * a n) ^ p = w n * a n ^ p := fun n hn ↦ by
    rw [Real.mul_rpow (Real.rpow_nonneg (hw n hn) _) (ha n hn),
      Real.rpow_inv_rpow (hw n hn) hp0.ne']
  have hg : ∀ n ∈ range N, (w n ^ (1 - p⁻¹) *
      ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ (p - 1)) ^ (p / (p - 1)) =
      w n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ p := fun n hn ↦ by
    rw [Real.mul_rpow (Real.rpow_nonneg (hw n hn) _) (Real.rpow_nonneg (hα0 n hn) _),
      ← Real.rpow_mul (hw n hn), ← Real.rpow_mul (hα0 n hn),
      show (1 - p⁻¹) * (p / (p - 1)) = 1 by field_simp, Real.rpow_one,
      show (p - 1) * (p / (p - 1)) = p by field_simp]
  rw [sum_congr rfl hfg, sum_congr rfl hf, sum_congr rfl hg,
    show 1 / (p / (p - 1)) = 1 - p⁻¹ by field_simp, one_div] at hhold
  -- Divide by `p - 1`, then absorb the factor `(∑ wₙ αₙ ^ p) ^ (1 - 1 / p)`.
  refine Real.le_rpow_mul_of_le_mul_rpow_mul_rpow hp0 (by positivity)
    (sum_nonneg fun n hn ↦ mul_nonneg (hw n hn) (Real.rpow_nonneg (ha n hn) p)) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hp1]
  linarith [htel.trans (mul_le_mul_of_nonneg_left hhold hp0.le)]

/-- One term of the weighted Hardy series in `ℝ≥0∞` is at most the corresponding real term for
the real parts `w.toReal`, `a.toReal`, when every product `w k * a k` with `k ≤ n` is finite. An
infinite weight among `w 0, …, w n` makes the weighted mean `0`. -/
private theorem weighted_hardy_term_le {p : ℝ} (hp : 0 < p) {w a : ℕ → ℝ≥0∞} {n : ℕ}
    (hwa : ∀ k ∈ range (n + 1), w k * a k ≠ ⊤) :
    w n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ p ≤
      ENNReal.ofReal ((w n).toReal * ((∑ k ∈ range (n + 1), (w k).toReal * (a k).toReal) /
        ∑ k ∈ range (n + 1), (w k).toReal) ^ p) := by
  have hA : ∑ k ∈ range (n + 1), w k * a k =
      ENNReal.ofReal (∑ k ∈ range (n + 1), (w k).toReal * (a k).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
    exact sum_congr rfl fun k hk ↦ by rw [← ENNReal.toReal_mul, ENNReal.ofReal_toReal (hwa k hk)]
  rcases eq_or_ne (∑ k ∈ range (n + 1), w k) ⊤ with hW | hW
  · rw [hW, ENNReal.div_top, ENNReal.zero_rpow_of_pos hp, mul_zero]
    exact zero_le
  have hw : ∀ k ∈ range (n + 1), w k ≠ ⊤ := fun k hk ↦ ENNReal.sum_ne_top.1 hW k hk
  have hW' : ∑ k ∈ range (n + 1), w k = ENNReal.ofReal (∑ k ∈ range (n + 1), (w k).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ENNReal.toReal_nonneg]
    exact sum_congr rfl fun k hk ↦ (ENNReal.ofReal_toReal (hw k hk)).symm
  have hdiv : (∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k =
      ENNReal.ofReal ((∑ k ∈ range (n + 1), (w k).toReal * (a k).toReal) /
        ∑ k ∈ range (n + 1), (w k).toReal) := by
    rcases (sum_nonneg fun k (_ : k ∈ range (n + 1)) ↦ (w k).toReal_nonneg).eq_or_lt with h0 | h0
    · have hv := (sum_eq_zero_iff_of_nonneg fun k _ ↦ ENNReal.toReal_nonneg).1 h0.symm
      rw [hA, hW', ← h0, sum_eq_zero fun k hk ↦ by rw [hv k hk, zero_mul]]
      simp
    · rw [hA, hW', ENNReal.ofReal_div_of_pos h0]
  rw [hdiv, ← ENNReal.ofReal_toReal (hw n (self_mem_range_succ n)),
    ENNReal.ofReal_rpow_of_nonneg (weighted_mean_nonneg (fun k _ ↦ ENNReal.toReal_nonneg)
      fun k _ ↦ ENNReal.toReal_nonneg) hp.le,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

/-- **Hardy's inequality for weighted series.** For `p > 1` and all sequences `w`, `a` in `ℝ≥0∞`,
the weighted means `αₙ = (∑_{k ≤ n} w k a k) / ∑_{k ≤ n} w k` satisfy
`∑ₙ wₙ αₙ ^ p ≤ (p / (p - 1)) ^ p ∑ₙ wₙ aₙ ^ p`. A mean with vanishing total weight is `0`, one
with infinite total weight is `0` when the weighted sum is finite, and weights `0` or `∞` are
allowed. -/
theorem tsum_hardy_weighted_le {p : ℝ} (hp : 1 < p) (w a : ℕ → ℝ≥0∞) :
    ∑' n, w n * ((∑ k ∈ range (n + 1), w k * a k) / ∑ k ∈ range (n + 1), w k) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑' n, w n * a n ^ p := by
  have hp0 : 0 < p := by linarith
  have hC : 0 < (p / (p - 1)) ^ p := Real.rpow_pos_of_pos (div_pos hp0 (sub_pos.2 hp)) p
  rcases eq_or_ne (∑' n, w n * a n ^ p) ⊤ with h | h
  · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']
    exact le_top
  have hfin : ∀ n, w n * a n ^ p ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top h (le_tsum (fun n ↦ w n * a n ^ p) n)
  -- A finite term `w n * a n ^ p` forces a finite product `w n * a n`.
  have hwa : ∀ n, w n * a n ≠ ⊤ := fun n hn ↦ by
    rcases ENNReal.mul_eq_top.1 hn with ⟨h0, ht⟩ | ⟨ht, h0⟩
    · exact hfin n (by rw [ht, ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top h0])
    · exact hfin n (by
        rw [ht, ENNReal.top_mul (by simp [ENNReal.rpow_eq_zero_iff, h0, hp0, hp0.le])])
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  have hreal := sum_range_hardy_weighted_le hp (N := N) (w := fun n ↦ (w n).toReal)
    (a := fun n ↦ (a n).toReal) (fun n _ ↦ ENNReal.toReal_nonneg) (fun n _ ↦ ENNReal.toReal_nonneg)
  calc _ ≤ ∑ n ∈ range N, ENNReal.ofReal ((w n).toReal *
        ((∑ k ∈ range (n + 1), (w k).toReal * (a k).toReal) /
          ∑ k ∈ range (n + 1), (w k).toReal) ^ p) :=
        sum_le_sum fun n _ ↦ weighted_hardy_term_le hp0 fun k _ ↦ hwa k
    _ ≤ ENNReal.ofReal ((p / (p - 1)) ^ p * ∑ n ∈ range N, (w n).toReal * (a n).toReal ^ p) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (weighted_mean_nonneg (fun k _ ↦ ENNReal.toReal_nonneg)
            fun k _ ↦ ENNReal.toReal_nonneg) p)]
        exact ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((p / (p - 1)) ^ p) * ∑ n ∈ range N, w n * a n ^ p := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
        congr 1
        exact sum_congr rfl fun n _ ↦ by
          rw [ENNReal.toReal_rpow, ← ENNReal.toReal_mul, ENNReal.ofReal_toReal (hfin n)]
    _ ≤ _ := by gcongr; exact sum_le_tsum _

end TauCeti
