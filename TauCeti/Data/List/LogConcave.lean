/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Data.List.Sort

/-!
# Log-concave lists

A list `l : List α` with positive entries is **log-concave** when
`l[i] * l[i + 2] ≤ l[i + 1] ^ 2` for every `i + 2 < l.length`. In any preordered monoid with zero
where right-multiplication by nonnegative elements is monotone (`MulPosMono`) and
left-multiplication by positive elements reflects `≤` (`PosMulReflectLE`) — in particular, in any
linearly ordered strictly ordered semiring — once a positive log-concave list has a nonincreasing
step `l[i + 1] ≤ l[i]`, every subsequent adjacent step is nonincreasing
(`List.getElem_succ_le_getElem_of_logConcave`), and the suffix `l.drop i` is weakly decreasing
(`List.sortedGE_drop_of_logConcave`).

## Main results

* `List.getElem_succ_le_getElem_of_logConcave`: once a positive log-concave list steps down at
  index `i`, every later adjacent step `j ≥ i` satisfies `l[j + 1] ≤ l[j]`.
* `List.sortedGE_drop_of_logConcave`: once a positive log-concave list steps down at index `i`,
  the suffix `l.drop i` is weakly decreasing (`List.SortedGE`).

## References

* R. P. Stanley, *Log-concave and unimodal sequences in algebra, combinatorics, and geometry*,
  Ann. New York Acad. Sci. 576 (1989), 500–535.
-/

public section

namespace List

variable {α : Type*} [Monoid α] [Zero α] [Preorder α] [MulPosMono α] [PosMulReflectLE α]

/-- Once a positive log-concave list has a nonincreasing step `l[i + 1] ≤ l[i]`, every subsequent
adjacent step is nonincreasing: `l[j + 1] ≤ l[j]` for all `i ≤ j`. -/
theorem getElem_succ_le_getElem_of_logConcave {l : List α} (hpos : ∀ x ∈ l, 0 < x)
    (hlc : ∀ i (h : i + 2 < l.length), l[i] * l[i + 2] ≤ l[i + 1] ^ 2)
    {i j : ℕ} (hij : i ≤ j) (hj : j + 1 < l.length) (hle : l[i + 1] ≤ l[i]) :
    l[j + 1] ≤ l[j] := by
  induction j, hij using Nat.le_induction with
  | base => exact hle
  | succ k _ ih =>
    have hprev := ih (by omega) hle
    have hpos_k : 0 < l[k] := hpos _ (getElem_mem _)
    have hpos_k1 : 0 < l[k + 1] := hpos _ (getElem_mem _)
    have hmul : l[k] * l[k + 2] ≤ l[k] * l[k + 1] := by
      calc l[k] * l[k + 2] ≤ l[k + 1] ^ 2 := hlc k hj
        _ = l[k + 1] * l[k + 1] := sq _
        _ ≤ l[k] * l[k + 1] := mul_le_mul_of_nonneg_right hprev hpos_k1.le
    exact le_of_mul_le_mul_left hmul hpos_k

/-- Once a positive log-concave list has a nonincreasing step `l[i + 1] ≤ l[i]`, the suffix
`l.drop i` is weakly decreasing. -/
theorem sortedGE_drop_of_logConcave {l : List α} (hpos : ∀ x ∈ l, 0 < x)
    (hlc : ∀ i (h : i + 2 < l.length), l[i] * l[i + 2] ≤ l[i + 1] ^ 2)
    {i : ℕ} (hi : i + 1 < l.length) (hle : l[i + 1] ≤ l[i]) :
    (l.drop i).SortedGE := by
  rw [sortedGE_iff_isChain, isChain_iff_getElem]
  intro m hm
  simp only [length_drop] at hm
  simp only [getElem_drop]
  exact getElem_succ_le_getElem_of_logConcave hpos hlc (Nat.le_add_right i m) (by omega) hle

end List
