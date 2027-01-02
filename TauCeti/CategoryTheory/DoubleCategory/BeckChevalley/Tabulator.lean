/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.BeckChevalley.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Tabulator.Pullback
public import TauCeti.CategoryTheory.DoubleCategory.Tabulator.Strong

/-!
# Strong tabulators and the Beck–Chevalley condition

For a companion `F` of `f : b ⟶ d` and a conjoint `G` of `g : c ⟶ d`, the loose composite
`f_! ⊙ g^*` of `F` and `G` is a restriction of the loose identity on `d` along `(f, g)`
(`TauCeti.Restriction.cospan`), so the results of
`TauCeti.CategoryTheory.DoubleCategory.Tabulator.Pullback` apply to its tabulators.

In a unit-pure pseudo double category the legs `(l, r)` of a tabulator `T` of `f_! ⊙ g^*` form a
pullback square over `(f, g)` (`TauCeti.Restriction.isPullback_tabulator`), and the Beck–Chevalley
comparison `l^* ⊙ r_! ⟶ f_! ⊙ g^*` of this square is the globular cell `T.strongCell`
corresponding to the tabulating cell (`TauCeti.Tabulator.beckChevalleyCell_eq_strongCell`). Indeed
any two globular cells `l^* ⊙ r_! ⟶ f_! ⊙ g^*` agree: they are determined by their composites with
the opcartesian loose composite of the units of `l^*` and `r_!`, which are cells from
`looseId T.pt ⊙ looseId T.pt` to `f_! ⊙ g^*` and so correspond to cells between loose identities.
Since `T` is strong exactly when `T.strongCell` is invertible, `T` is strong iff its square of legs
is Beck–Chevalley (`TauCeti.Tabulator.isStrong_iff_isBeckChevalley`). As every pullback square of
`f` and `g` is the square of legs of a tabulator of `f_! ⊙ g^*`, a unit-pure pseudo double category
with strong tabulators satisfies the internal Beck–Chevalley condition
(`TauCeti.hasBeckChevalley_of_hasStrongTabulators`).

## Main declarations

* `TauCeti.Tabulator.beckChevalleyCell_eq_strongCell`: in a unit-pure pseudo double category the
  Beck–Chevalley comparison of the square of legs of a tabulator of `f_! ⊙ g^*` is its globular
  cell `l^* ⊙ r_! ⟶ f_! ⊙ g^*`.
* `TauCeti.Tabulator.isStrong_iff_isIsoCell_beckChevalleyCell`,
  `TauCeti.Tabulator.isStrong_iff_isBeckChevalley`: such a tabulator is strong iff its square of
  legs is Beck–Chevalley.
* `TauCeti.hasBeckChevalley_of_hasStrongTabulators`: a unit-pure pseudo double category with
  strong tabulators satisfies the internal Beck–Chevalley condition.

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Proposition 5.2.3. Aleiferi composes loose arrows in applicative order.
* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)), Lemma 7.2,
  stated there without the hypothesis of unit-purity, which the proof by reference to Aleiferi
  uses.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
variable {b c d : D} {f : b ⟶ d} {g : c ⟶ d}

/-! ### Strong tabulators of `f_! ⊙ g^*` are Beck–Chevalley -/

section UnitPure

variable [(PseudoDoubleCategory.unit D).Full] {F : Companion f} {G : Conjoint g}

namespace Tabulator

/-- In a unit-pure pseudo double category, for a tabulator `T` of `f_! ⊙ g^*` with legs `(l, r)`,
the Beck–Chevalley comparison `l^* ⊙ r_! ⟶ f_! ⊙ g^*` of the square of legs is the globular cell
`T.strongCell` corresponding to the tabulating cell (Aleiferi, Proposition 5.2.3). -/
theorem beckChevalleyCell_eq_strongCell (T : Tabulator (F.loose ⊙ G.loose))
    (w : T.left ≫ f = T.right ≫ g) (L : Conjoint T.left) (Q : Companion T.right) :
    beckChevalleyCell w L Q F G = T.strongCell L Q := by
  -- Both cells are determined by their composites with the loose composite of the units of
  -- `l^*` and `r_!`, which lie in a subsingleton by the universal property of `f_! ⊙ g^*`.
  have : Subsingleton (Cell (looseId T.pt ⊙ looseId T.pt) (F.loose ⊙ G.loose) T.left T.right) :=
    ((Restriction.cospan F G).homEquiv _ T.left T.right rfl rfl).subsingleton
  exact (beckChevalleyCell_unique w L Q F G _ (Subsingleton.elim _ _)).symm

/-- In a unit-pure pseudo double category, a tabulator `T` of `f_! ⊙ g^*` is strong iff the
Beck–Chevalley comparison of its square of legs is invertible, for any conjoint of its left leg
and companion of its right leg. -/
theorem isStrong_iff_isIsoCell_beckChevalleyCell (T : Tabulator (F.loose ⊙ G.loose))
    (w : T.left ≫ f = T.right ≫ g) (L : Conjoint T.left) (Q : Companion T.right) :
    T.IsStrong ↔ IsIsoCell (beckChevalleyCell w L Q F G) := by
  rw [T.beckChevalleyCell_eq_strongCell w L Q]
  exact T.isStrong_iff_isIsoCell_strongCell L Q

/-- In a unit-pure pseudo double category, a tabulator of `f_! ⊙ g^*` whose left leg has a
conjoint and whose right leg has a companion is strong iff its pullback square of legs is
Beck–Chevalley. -/
theorem isStrong_iff_isBeckChevalley (T : Tabulator (F.loose ⊙ G.loose)) (L : Conjoint T.left)
    (Q : Companion T.right) : T.IsStrong ↔ IsBeckChevalley T.left T.right f g :=
  have w := ((Restriction.cospan F G).isPullback_tabulator T).w
  (T.isStrong_iff_isIsoCell_beckChevalleyCell w L Q).trans (isBeckChevalley_iff w L Q F G).symm

end Tabulator

/-- A unit-pure pseudo double category with strong tabulators satisfies the internal
Beck–Chevalley condition: every pullback square `p ≫ f = q ≫ g` is the square of legs of a
tabulator of `f_! ⊙ g^*`, which is strong (Aleiferi, Proposition 5.2.3; Lambert, Lemma 7.2). -/
instance hasBeckChevalley_of_hasStrongTabulators [HasStrongTabulators D] : HasBeckChevalley D where
  isIsoCell_beckChevalleyCell sq P Q F G :=
    let T : Tabulator (F.loose ⊙ G.loose) := (Restriction.cospan F G).tabulatorOfIsPullback sq
    (T.isStrong_iff_isIsoCell_beckChevalleyCell sq.w P Q).mp T.isStrong

end UnitPure

end TauCeti
