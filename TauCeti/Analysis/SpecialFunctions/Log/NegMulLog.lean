/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Sums of `negMulLog`: the maximum and the mixing bound

For nonnegative weights `x i`, the sum `∑ i, negMulLog (x i)` is the Shannon entropy of the
weights when they sum to `1`, in nats. This file records bounds on such sums, stated for
weights of arbitrary total mass where possible, and a pointwise lower bound on `negMulLog`, by
which the Shannon entropy can be compared with the collision entropy.

## Main results

* `Real.sum_negMulLog_le`: for `x ≥ 0` on a finset `s`,
  `∑ i ∈ s, negMulLog (x i) ≤ negMulLog (∑ i ∈ s, x i) + (∑ i ∈ s, x i) * log #s`. For weights
  summing to `1` this is the bound `H(x) ≤ log #s` of the entropy by the logarithm of the number
  of points.
* `Real.sum_negMulLog_le_of_eq_zero`: for `x ≥ 0` on a finite type with `n` elements and
  `x j = 0` for some `j`, `∑ i, negMulLog (x i) ≤ negMulLog (∑ x) + (∑ x) * log (n - 1)`.
* `Real.sum_negMulLog_add_sum_negMulLog_le`: for `x, y ≥ 0` with `∑ x + ∑ y = 1`,
  `∑ negMulLog (x i) + ∑ negMulLog (y i) ≤ ∑ negMulLog (x i + y i) + binEntropy (∑ x)`. With
  `X = ∑ x` and `Y = 1 - X`, the left side is `X H(x / X) + Y H(y / Y) + binEntropy X`, so this is
  the concavity of the entropy: the entropy of the mixture `X (x / X) + Y (y / Y)` is at least the
  average `X H(x / X) + Y H(y / Y)` of the entropies.
* `Real.mul_neg_log_add_sub_le_negMulLog`: for `0 ≤ p` and `0 < s`,
  `p (-log s) + p - p² / s ≤ negMulLog p`, the bound `log x ≤ x - 1` at `x = p / s` multiplied
  by `p`.

The first bound is Jensen's inequality for the concave function `negMulLog` with equal weights,
and the second is the first on the complement of a point; the third is the concavity inequality
of `negMulLog` at each index, with the weights `X` and `Y` at the points `x i / X` and `y i / Y`,
summed by `Real.mul_sum_negMulLog_div`.
-/

public section

open Finset

namespace Real

/-- On the nonnegative reals, `negMulLog` vanishes exactly at zero and one. -/
theorem negMulLog_eq_zero_iff {x : ℝ} (hx : 0 ≤ x) : negMulLog x = 0 ↔ x = 0 ∨ x = 1 := by
  have h : x ≠ -1 := ne_of_gt (neg_one_lt_zero.trans_le hx)
  simp [negMulLog, log_eq_zero, h]

/-- For `0 ≤ p` and `0 < s`, `p (-log s) + p - p² / s ≤ -p log p`. -/
theorem mul_neg_log_add_sub_le_negMulLog {p s : ℝ} (hp : 0 ≤ p) (hs : 0 < s) :
    p * -log s + p - p ^ 2 / s ≤ negMulLog p := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  -- `log x ≤ x - 1` at `x = p / s`, multiplied by `p`
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hs)) hp.le
  have e : p * (p / s - 1) = p ^ 2 / s - p := by
    field_simp
  rw [log_div hp.ne' hs.ne', e] at h
  rw [negMulLog]
  linarith

variable {ι : Type*}

/-- The sum of `negMulLog` over a finset `s` of nonnegative weights `x` is at most
`negMulLog (∑ x) + (∑ x) * log #s`. For weights summing to `1` this is the bound of the Shannon
entropy by the logarithm of the number of points. For the empty finset both sides are `0`. -/
theorem sum_negMulLog_le {s : Finset ι} {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, negMulLog (x i) ≤ negMulLog (∑ i ∈ s, x i) + (∑ i ∈ s, x i) * log #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  -- Jensen's inequality for the concave `negMulLog` with the weights `1 / #s`.
  have hJ := concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ ↦ (#s : ℝ)⁻¹)
    (fun _ _ ↦ inv_nonneg.2 hc.le) (by simp [hc.ne']) fun i hi ↦ Set.mem_Ici.2 (hx i hi)
  simp only [smul_eq_mul, ← mul_sum] at hJ
  have hscale : (#s : ℝ) * negMulLog ((#s : ℝ)⁻¹ * ∑ i ∈ s, x i) =
      negMulLog (∑ i ∈ s, x i) + (∑ i ∈ s, x i) * log #s := by
    rw [inv_mul_eq_div, mul_negMulLog_div]
    rcases eq_or_ne (∑ i ∈ s, x i) 0 with h | h
    · simp [h]
    · rw [log_div hc.ne' h, negMulLog]
      ring
  rw [← hscale]
  calc ∑ i ∈ s, negMulLog (x i) = #s * ((#s : ℝ)⁻¹ * ∑ i ∈ s, negMulLog (x i)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hJ hc.le

/-- If nonnegative weights `x` on a finite type with `n` elements vanish at some point, then
`∑ i, negMulLog (x i) ≤ negMulLog (∑ x) + (∑ x) * log (n - 1)`: for weights summing to `1`, the
Shannon entropy is at most `log (n - 1)`. -/
theorem sum_negMulLog_le_of_eq_zero [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {j : ι}
    (hj : x j = 0) :
    ∑ i, negMulLog (x i) ≤
      negMulLog (∑ i, x i) + (∑ i, x i) * log (Fintype.card ι - 1) := by
  classical
  have h := sum_negMulLog_le (s := univ.erase j) fun i _ ↦ hx i
  rwa [sum_erase _ (by rw [hj, negMulLog_zero]), sum_erase _ hj, card_erase_of_mem (mem_univ j),
    card_univ, Nat.cast_pred (Fintype.card_pos_iff.2 ⟨j⟩)] at h

/-- The **mixing bound** for `negMulLog`: for nonnegative weights `x` and `y` on a finite type
with `∑ x + ∑ y = 1`,
`∑ negMulLog (x i) + ∑ negMulLog (y i) ≤ ∑ negMulLog (x i + y i) + binEntropy (∑ x)`.
Equivalently, the Shannon entropy of a mixture of two probability vectors with weights `X` and
`1 - X` is at least the average of their entropies. -/
theorem sum_negMulLog_add_sum_negMulLog_le [Fintype ι] {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (hxy : ∑ i, x i + ∑ i, y i = 1) :
    ∑ i, negMulLog (x i) + ∑ i, negMulLog (y i) ≤
      ∑ i, negMulLog (x i + y i) + binEntropy (∑ i, x i) := by
  set X := ∑ i, x i with hX
  set Y := ∑ i, y i with hY
  have hX0 : 0 ≤ X := sum_nonneg fun i _ ↦ hx i
  have hY0 : 0 ≤ Y := sum_nonneg fun i _ ↦ hy i
  -- A weight vanishes where its total mass does.
  have hzero {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) (i : ι) : ∑ j, z j = 0 → z i = 0 := fun h ↦
    (sum_eq_zero_iff_of_nonneg fun j _ ↦ hz j).1 h i (mem_univ i)
  -- Concavity of `negMulLog` at the points `x i / X` and `y i / Y` with the weights `X` and `Y`.
  have hpt (i : ι) :
      X * negMulLog (x i / X) + Y * negMulLog (y i / Y) ≤ negMulLog (x i + y i) := by
    have h := concaveOn_negMulLog.2 (Set.mem_Ici.2 (div_nonneg (hx i) hX0))
      (Set.mem_Ici.2 (div_nonneg (hy i) hY0)) hX0 hY0 hxy
    have hxi : X = 0 → x i = 0 := hzero hx i
    have hyi : Y = 0 → y i = 0 := hzero hy i
    simp only [smul_eq_mul] at h
    rwa [mul_div_cancel_of_imp' hxi, mul_div_cancel_of_imp' hyi] at h
  have hsum := sum_le_sum fun i (_ : i ∈ univ) ↦ hpt i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, mul_sum_negMulLog_div hx hX.symm,
    mul_sum_negMulLog_div hy hY.symm] at hsum
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← hxy, add_sub_cancel_left]
  linarith

end Real
