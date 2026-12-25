/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.Combinatorics.Young.Rect.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Young.HookLength.Formula

/-!
# Standard Young tableaux with two rows of equal length

The standard Young tableaux of the two-row rectangle `YoungDiagram.rect 2 n` are counted by the
Catalan number `catalan n`. The hook lengths of this shape are `n + 1, …, 2` in the first row and
`n, …, 1` in the second, so the hook-length formula gives `(2n)! / ((n + 1)! n!)`.

## Main results

* `TauCeti.standardCount_rect_two`: there are `catalan n` standard Young tableaux of shape
  `YoungDiagram.rect 2 n`.

## References

* R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015, item 168, p. 44.
* B. Braams, `lean-COMB`, file `COMB/Catalan/Families.lean`,
  <https://github.com/bjbraams/lean-COMB>, which derives the count from the hook-length formula in
  the same way.
-/

public section

open scoped Nat

namespace TauCeti

/-- **Standard Young tableaux of shape `(n, n)`** (Stanley, *Catalan Numbers*, item 168): there are
`catalan n` of them. For `n = 0` the shape is empty, with one tableau. -/
@[simp]
theorem standardCount_rect_two (n : ℕ) :
    standardCount (YoungDiagram.rect 2 n) = catalan n := by
  have h := standardCount_mul_prod_hookLength (YoungDiagram.rect 2 n)
  have hrow : ∏ j ∈ Finset.range n, (1 + j + 1) = (n + 1)! := by
    rw [← Finset.prod_range_add_one_eq_factorial, Finset.prod_range_succ']
    simp [add_comm 1]
  rw [YoungDiagram.prod_hookLength_rect 2 n fun x ↦ x, Finset.prod_range_succ,
    Finset.prod_range_one, hrow, YoungDiagram.card_rect] at h
  simp only [zero_add, Finset.prod_range_add_one_eq_factorial] at h
  refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < n ! * (n + 1)!) (h.trans ?_)
  rw [← Nat.catalan_mul_factorial_mul_factorial, mul_assoc, mul_comm n !]

end TauCeti
