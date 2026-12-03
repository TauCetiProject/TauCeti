/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Init
public import Mathlib.Data.List.Nodup

/-!
# Predicted Hodge–Tate numbers in singular weight

`TauCeti.singularWeightHodgeNumbers` is the four-entry list of integers in Pilloni's
prediction for `GSp₄`, with the convention that the cyclotomic character has Hodge–Tate
number `-1`. The list retains repetitions and makes no assertion about realization.
`TauCeti.singularWeightHodgeNumbers_nodup_iff` describes exactly when its entries are distinct.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*,
  Remark 5.3.2.
-/

public section

namespace TauCeti

/-- Pilloni's four predicted Hodge–Tate numbers for weight `(k, r)`, in their stated
order and with multiplicities. -/
def singularWeightHodgeNumbers (k : ℕ) (r : ℤ) : List ℤ :=
  [0, r - 2, r + (k : ℤ) - 1, (k : ℤ) + 2 * r - 3]

/-- Expand `singularWeightHodgeNumbers k r` as a list in Pilloni's order when the
individual entries are needed. -/
theorem singularWeightHodgeNumbers_eq_list (k : ℕ) (r : ℤ) :
    singularWeightHodgeNumbers k r =
      [0, r - 2, r + (k : ℤ) - 1, (k : ℤ) + 2 * r - 3] := by
  rfl

/-- The list `singularWeightHodgeNumbers k r` has four entries, counted with multiplicity. -/
@[simp] theorem singularWeightHodgeNumbers_length (k : ℕ) (r : ℤ) :
    (singularWeightHodgeNumbers k r).length = 4 := by
  simp only [singularWeightHodgeNumbers_eq_list, List.length_cons, List.length_nil]

/-- The entries of `singularWeightHodgeNumbers k r` are distinct exactly outside the
three loci `r = 2`, `k + r = 1`, and `k + 2 * r = 3`. -/
@[simp] theorem singularWeightHodgeNumbers_nodup_iff (k : ℕ) (r : ℤ) :
    (singularWeightHodgeNumbers k r).Nodup ↔
      r ≠ 2 ∧ (k : ℤ) + r ≠ 1 ∧ (k : ℤ) + 2 * r ≠ 3 := by
  have hGap : r - 2 ≠ r + (k : ℤ) - 1 := by omega
  rw [singularWeightHodgeNumbers_eq_list]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, hGap, true_and]
  omega

/-- At `r = 2`, the list `singularWeightHodgeNumbers k 2` repeats both `0` and `k + 1`. -/
@[simp] theorem singularWeightHodgeNumbers_two (k : ℕ) :
    singularWeightHodgeNumbers k 2 = [0, 0, (k : ℤ) + 1, (k : ℤ) + 1] := by
  have hThird : 2 + (k : ℤ) - 1 = (k : ℤ) + 1 := by omega
  have hFourth : (k : ℤ) + 2 * 2 - 3 = (k : ℤ) + 1 := by omega
  rw [singularWeightHodgeNumbers_eq_list, Int.sub_self, hThird, hFourth]

end TauCeti
