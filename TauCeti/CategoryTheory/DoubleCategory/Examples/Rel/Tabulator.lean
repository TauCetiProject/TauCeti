/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Rel.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Tabulator.Inclusion

/-!
# Tabulators in the double category of relations

In `TauCeti.RelDbl` the tabulator of a relation `R : X.obj → Y.obj → Prop` is the type
`{p : X.obj × Y.obj // R p.1 p.2}` of related pairs, with the two projections as legs
(`TauCeti.RelDbl.subtypeTabulator`). A cell from the loose unit on `Z` to `R` with frames `f` and
`g` says that `R (f z) (g z)` for every `z`, and it factors through the tabulator by
`z ↦ ⟨(f z, g z), _⟩`. Consequently `RelDbl` has tabulators, and its loose-unit functor
`PseudoDoubleCategory.unit RelDbl : RelDbl ⥤ LooseArrow RelDbl` has a right adjoint, whose value at
a loose arrow is isomorphic to the type of related pairs (`TauCeti.RelDbl.tabObjIso`).

These tabulators are strong (`TauCeti.RelDbl.isStrong_subtypeTabulator`): a cell out of `R` with
frames `h` and `k` is the same as a cell out of the loose unit on the type of related pairs whose
frames are the two projections followed by `h` and `k`, since both say that `R x y` implies the
target relation at `(h x, k y)`. Hence `RelDbl` has strong tabulators, and since it is flat it is
functionally complete.

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)), §5.1.
* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)), §4.
-/

public section

universe u

namespace TauCeti

open _root_.CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

namespace RelDbl

/-- The tabulator of a relation `R` in `RelDbl`: the type of pairs related by `R`, with the two
projections as legs. -/
-- Exposed so that the apex and the legs of `subtypeTabulator R` reduce to the type of related
-- pairs and its projections, which the statements of the `subtypeTabulator_*` lemmas and of
-- `tabObjIso` below require.
@[expose]
def subtypeTabulator {X Y : RelDbl.{u}} (R : Loose X Y) : Tabulator R where
  pt := of {p : X.obj × Y.obj // R p.1 p.2}
  left p := p.val.1
  right p := p.val.2
  cell := cellMk fun p _ h => h ▸ p.property
  lift {_ f g} θ z := ⟨(f z, g z), cell_apply θ (x := z) (y := z) rfl⟩
  lift_left _ := rfl
  lift_right _ := rfl
  unitCell_lift_vcomp _ := Subsingleton.elim _ _
  lift_unique _ _ hl hr _ := hom_ext fun z =>
    Subtype.ext (Prod.ext (congrFun hl z) (congrFun hr z))

@[simp]
theorem subtypeTabulator_pt {X Y : RelDbl.{u}} (R : Loose X Y) :
    (subtypeTabulator R).pt = of {p : X.obj × Y.obj // R p.1 p.2} := (rfl)

@[simp]
theorem subtypeTabulator_left_apply {X Y : RelDbl.{u}} (R : Loose X Y)
    (p : {p : X.obj × Y.obj // R p.1 p.2}) : (subtypeTabulator R).left p = p.val.1 := (rfl)

@[simp]
theorem subtypeTabulator_right_apply {X Y : RelDbl.{u}} (R : Loose X Y)
    (p : {p : X.obj × Y.obj // R p.1 p.2}) : (subtypeTabulator R).right p = p.val.2 := (rfl)

@[simp]
theorem subtypeTabulator_lift_apply {X Y Z : RelDbl.{u}} (R : Loose X Y) {f : Z ⟶ X} {g : Z ⟶ Y}
    (θ : Cell (looseId Z) R f g) (z : Z.obj) :
    (subtypeTabulator R).lift θ z = ⟨(f z, g z), cell_apply θ (x := z) (y := z) rfl⟩ := (rfl)

/-- The tabulator of a relation by its type of related pairs is strong. -/
instance isStrong_subtypeTabulator {X Y : RelDbl.{u}} (R : Loose X Y) :
    (subtypeTabulator R).IsStrong where
  isOpcartesianCell_cell.universal_property {_ _ _ h k _ _} θ hf hg := by
    refine ⟨cellMk fun x y hxy => ?_, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
    have := cell_apply θ (x := (⟨(x, y), hxy⟩ : {p : X.obj × Y.obj // R p.1 p.2}))
      (y := ⟨(x, y), hxy⟩) rfl
    rw [← hf, ← hg] at this
    -- Composition in `RelDbl` is composition of functions and the legs are the projections, so
    -- `((subtypeTabulator R).left ≫ h) ⟨(x, y), hxy⟩` is `h x` by definition; `comp_apply` cannot
    -- be rewritten here because the apex is only definitionally the type of related pairs.
    exact this

instance : HasStrongTabulators RelDbl.{u} :=
  ⟨fun R => ⟨subtypeTabulator R, inferInstance⟩⟩

/-- `RelDbl` is functionally complete: it is flat and has strong tabulators. -/
instance : IsFunctionallyComplete RelDbl.{u} :=
  IsFunctionallyComplete.of_isFlat

/-- The apex of the chosen tabulator of a loose arrow `X` of `RelDbl` is isomorphic to the type of
pairs related by `X.loose`, by the canonical isomorphism between the chosen tabulator and
`TauCeti.RelDbl.subtypeTabulator`. -/
noncomputable def tabObjIso (X : LooseArrow RelDbl.{u}) :
    (tab RelDbl).obj X ≅ of {p : X.src.obj × X.tgt.obj // X.loose p.1 p.2} :=
  Tabulator.uniqueUpToIso (tabulator X.loose) (subtypeTabulator X.loose)

@[simp]
theorem tabObjIso_hom (X : LooseArrow RelDbl.{u}) :
    (tabObjIso X).hom = (subtypeTabulator X.loose).lift (tabulator X.loose).cell :=
  Tabulator.uniqueUpToIso_hom _ _

@[simp]
theorem tabObjIso_inv (X : LooseArrow RelDbl.{u}) :
    (tabObjIso X).inv = (tabulator X.loose).lift (subtypeTabulator X.loose).cell :=
  Tabulator.uniqueUpToIso_inv _ _

end RelDbl

end TauCeti
