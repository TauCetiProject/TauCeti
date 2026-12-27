/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Matrix.OperatorMonotone.HalfLine
import TauCeti.Analysis.Matrix.OperatorMonotone.Inverse
import TauCeti.Analysis.Matrix.OperatorMonotone.Rpow
import TauCeti.Analysis.Matrix.OperatorPerspective

/-!
# The operator monotone and the operator convex powers

This file determines the exponents `r` for which `t ↦ t ^ r` is operator monotone, and those for
which it is operator convex, on the positive half-line.

## Main results

* `TauCeti.isOperatorMonotoneOn_rpow_iff`: `t ↦ t ^ r` is operator monotone on `(0, ∞)` iff
  `r ∈ [0, 1]`.
* `TauCeti.isOperatorConvexOn_rpow_iff`: `t ↦ t ^ r` is operator convex on `(0, ∞)` iff
  `r ∈ [-1, 0] ∪ [1, 2]`.

## The argument

An operator monotone function on a right half-line, such as `[1, ∞)`, is concave, which excludes
`r > 1`. For `r ∈ [1, 2]`, operator convexity is `TauCeti.isOperatorConvexOn_rpow`. The transpose
of `t ^ r` is `t ^ (1 - r)`, so the convex range is symmetric under `r ↦ 1 - r`. If `t ^ r` were
operator convex for some `r < -1`, then `-t ^ r`, which is bounded below on `[1, ∞)`, would be
operator monotone there, and so would `t ^ (-r) = -(-t ^ r)⁻¹`, although `-r > 1`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Theorem V.2.10 and Exercise V.2.11, p. 123, and Problem V.5.4, p. 147.
-/

public section

open Set

namespace TauCeti

variable {r : ℝ}

/-- If `t ↦ t ^ r` is operator monotone on `[1, ∞)`, then `r ≤ 1`. -/
private theorem le_one_of_isOperatorMonotoneOn_rpow
    (h : IsOperatorMonotoneOn (fun x ↦ x ^ r) (Ici 1)) : r ≤ 1 := by
  by_contra! hr
  -- `t ^ r` would be concave on `[1, ∞)`, but it is strictly convex
  have hc := (h.isOperatorConcaveOn (IsUpperSet.Ici 1)).concaveOn (convex_Ici 1)
  exact ((strictConvexOn_rpow hr).2 zero_le_one zero_le_two one_lt_two.ne one_half_pos one_half_pos
    (add_halves 1)).not_ge (hc.2 self_mem_Ici (mem_Ici.2 one_le_two)
      one_half_pos.le one_half_pos.le (add_halves 1))

/-- **The operator monotone powers.** For real `r`, `t ↦ t ^ r` is operator monotone on `(0, ∞)`
iff `0 ≤ r ≤ 1` (Bhatia, Theorem V.2.10). -/
theorem isOperatorMonotoneOn_rpow_iff :
    IsOperatorMonotoneOn (fun x ↦ x ^ r) (Ioi 0) ↔ r ∈ Icc (0 : ℝ) 1 := by
  refine ⟨fun h ↦ ⟨not_lt.1 fun hr ↦ (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hr).not_ge ?_,
    le_one_of_isOperatorMonotoneOn_rpow (h.mono fun x hx ↦ zero_lt_one.trans_le hx)⟩,
    fun hr ↦ (isOperatorMonotoneOn_rpow hr).mono Ioi_subset_Ici_self⟩
  simpa only [Real.one_rpow] using
    h.monotoneOn (mem_Ioi.2 one_pos) (mem_Ioi.2 two_pos) one_le_two

/-- If `t ↦ t ^ r` is operator convex on `(0, ∞)`, then so is its transpose `t ↦ t ^ (1 - r)`. -/
private theorem IsOperatorConvexOn.rpow_one_sub
    (h : IsOperatorConvexOn (fun x ↦ x ^ r) (Ioi 0)) :
    IsOperatorConvexOn (fun x ↦ x ^ (1 - r)) (Ioi 0) := by
  rcases eq_or_ne r 1 with rfl | hr
  · simp
  have htr : (fun x : ℝ ↦ x ^ (1 - r)) = fun x ↦ x * x⁻¹ ^ r := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Real.zero_rpow (sub_ne_zero.2 hr.symm)]
    · rw [← Real.rpow_neg_eq_inv_rpow, sub_eq_neg_add, Real.rpow_add_one hx, mul_comm]
  rw [htr]
  exact isOperatorConvexOn_mul_comp_inv_iff.2 h

/-- If `t ↦ t ^ r` is operator convex on `(0, ∞)`, then `-1 ≤ r`. -/
private theorem neg_one_le_of_isOperatorConvexOn_rpow
    (h : IsOperatorConvexOn (fun x ↦ x ^ r) (Ioi 0)) : -1 ≤ r := by
  by_contra! hr
  have hpos (x : ℝ) (hx : x ∈ Ici 1) : 0 < x := zero_lt_one.trans_le hx
  -- on `[1, ∞)`, `-t ^ r` is operator concave and at least `-1`; its negative inverse is `t ^ (-r)`
  have hneg : IsOperatorMonotoneOn (fun x ↦ -x ^ r) (Ici 1) :=
    (isOperatorConcaveOn_neg_iff.2 (h.mono hpos)).isOperatorMonotoneOn (IsUpperSet.Ici 1)
      ⟨-1, forall_mem_image.2 fun x hx ↦
        neg_le_neg (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))⟩
  have hinv := isOperatorMonotoneOn_neg_inv_Ioi.neg_comp_neg.comp hneg
    fun x hx ↦ by simpa using Real.rpow_pos_of_pos (hpos x hx) r
  have := le_one_of_isOperatorMonotoneOn_rpow (r := -r)
    (hinv.congr fun x hx ↦ by simp [Real.rpow_neg (hpos x hx).le])
  linarith

/-- **The operator convex powers.** For real `r`, `t ↦ t ^ r` is operator convex on `(0, ∞)` iff
`-1 ≤ r ≤ 0` or `1 ≤ r ≤ 2` (Bhatia, Exercise V.2.11 and Problem V.5.4). -/
theorem isOperatorConvexOn_rpow_iff :
    IsOperatorConvexOn (fun x ↦ x ^ r) (Ioi 0) ↔ r ∈ Icc (-1 : ℝ) 0 ∪ Icc 1 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases le_or_gt r 0 with hr0 | hr0
    · exact .inl ⟨neg_one_le_of_isOperatorConvexOn_rpow h, hr0⟩
    refine .inr ⟨?_, by linarith [neg_one_le_of_isOperatorConvexOn_rpow h.rpow_one_sub]⟩
    by_contra! hr1
    -- for `0 < r < 1` the scalar function is strictly concave
    exact ((Real.strictConcaveOn_rpow hr0 hr1).2 zero_le_one zero_le_two one_lt_two.ne one_half_pos
      one_half_pos (add_halves 1)).not_ge ((h.convexOn (convex_Ioi 0)).2 (mem_Ioi.2 one_pos)
        (mem_Ioi.2 two_pos) one_half_pos.le one_half_pos.le (add_halves 1))
  · rintro (hr | hr)
    · simpa only [sub_sub_cancel] using ((isOperatorConvexOn_rpow (r := 1 - r)
        ⟨by linarith [hr.2], by linarith [hr.1]⟩).mono Ioi_subset_Ici_self).rpow_one_sub
    · exact (isOperatorConvexOn_rpow hr).mono Ioi_subset_Ici_self

end TauCeti
