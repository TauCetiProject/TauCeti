/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.LinearExtension.Basic
public import TauCeti.Combinatorics.Young.Rect.TwoRow
import TauCeti.Combinatorics.Young.CellPoset

/-!
# Linear extensions of a product of two chains

The product `Fin d × Fin m` of two chains is the poset of cells of the `d × m` rectangle, so its
linear extensions are the standard Young tableaux of that shape. For `d = 2` there are
`catalan m` of them.

## Main results

* `TauCeti.natCard_linExt_fin_prod_fin`: the linear extensions of `Fin d × Fin m` are as many as the
  standard Young tableaux of shape `YoungDiagram.rect d m`.
* `TauCeti.natCard_linExt_fin_two_prod_fin`: `Fin 2 × Fin k` has `catalan k` linear extensions.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2012,
  §3.5, Example 3.5.5.
-/

public section

namespace TauCeti

/-- The product of the chains `Fin d` and `Fin m` has as many linear extensions as there are
standard Young tableaux of the `d × m` rectangle. -/
@[simp]
theorem natCard_linExt_fin_prod_fin (d m : ℕ) :
    Nat.card (LinExt (Fin d × Fin m) (d * m)) = standardCount (YoungDiagram.rect d m) := by
  let e := YoungDiagram.rectCellsOrderIso d m
  rw [← natCard_linExt_cells, YoungDiagram.card_rect]
  exact Nat.card_congr <| ((Equiv.refl _).equivCongr e.toEquiv).subtypeEquiv fun w =>
    ⟨fun h => h.comp e.symm.strictMono, fun h => by
      simpa [Function.comp_def] using h.comp e.strictMono⟩

/-- **Linear extensions of `2 × k`** (Stanley, EC1, Example 3.5.5): the product of a two-element
chain and a `k`-element chain has `catalan k` linear extensions. -/
theorem natCard_linExt_fin_two_prod_fin (k : ℕ) :
    Nat.card (LinExt (Fin 2 × Fin k) (2 * k)) = catalan k := by
  rw [natCard_linExt_fin_prod_fin, standardCount_rect_two]

end TauCeti
