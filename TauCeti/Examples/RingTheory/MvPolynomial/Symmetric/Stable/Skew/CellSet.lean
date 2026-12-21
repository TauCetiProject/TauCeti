/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.CellSet

/-!
# Two skew Schur functions computed from their cell sets

Checks of `TauCeti.SymmetricFunction.skewSchur_eq_of_image_sub` and
`TauCeti.SymmetricFunction.skewSchur_eq_mul_of_image_add` over a commutative ring `R`. A
straight Schur function `s_λ` is the skew Schur function `s_(λ/∅)`
(`TauCeti.SymmetricFunction.skewSchur_bot`).

* `s_((2,2)/(1)) = s_((2,1))`: the three cells `(0,1)`, `(1,0)`, `(1,1)` of `(2,2)/(1)` are the
  images of the cells `(1,0)`, `(0,1)`, `(0,0)` of `(2,1)` under the half turn `c ↦ (1,1) - c`.
* `s_((2,1)/(1)) = s_((1))²`: the two cells `(0,1)` and `(1,0)` of `(2,1)/(1)` are translates
  of the single cell of `(1)` and share no row and no column.

## References

* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Section 7.10.
-/

public section

namespace TauCeti.Examples

open TauCeti.SymmetricFunction

variable (R : Type*) [CommRing R]

/-- `s_((2,2)/(1)) = s_((2,1))`: the cells of `(2,2)/(1)` are a half turn of those of `(2,1)`. -/
example :
    skewSchur R (YoungDiagram.ofRowLens [1] (by decide))
        (YoungDiagram.ofRowLens [2, 2] (by decide)) =
      skewSchur R ⊥ (YoungDiagram.ofRowLens [2, 1] (by decide)) :=
  skewSchur_eq_of_image_sub bot_le (YoungDiagram.cells_subset_iff.mp (by decide)) (1, 1)
    (by decide)

/-- `s_((2,1)/(1)) = s_((1)) s_((1))`: the two cells of `(2,1)/(1)` share no row and no
column. -/
example :
    skewSchur R (YoungDiagram.ofRowLens [1] (by decide))
        (YoungDiagram.ofRowLens [2, 1] (by decide)) =
      skewSchur R ⊥ (YoungDiagram.ofRowLens [1] (by decide)) *
        skewSchur R ⊥ (YoungDiagram.ofRowLens [1] (by decide)) :=
  skewSchur_eq_mul_of_image_add (YoungDiagram.cells_subset_iff.mp (by decide)) bot_le bot_le
    (0, 1) (1, 0) (by decide) (by decide) (by decide)

end TauCeti.Examples
