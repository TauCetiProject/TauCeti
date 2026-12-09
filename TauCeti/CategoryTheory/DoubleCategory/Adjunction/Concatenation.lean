/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Right.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Pasting
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Concatenation

/-!
# Evaluation and mates preservation of path concatenation comparisons

The horizontal and vertical concatenation comparisons `repCompIso` of arbitrary paths in the
left- and right-adjoint double categories evaluate in any bicategory to the ambient path
comparisons `Quiver.Path.evalComp` and `Quiver.Path.evalAdjunctionComp`, without assuming
strictness. Taking mates preserves both horizontal and vertical `repCompIso`, and commutes with
the four-sided boundary reduction `reduceCellEquiv` and its horizontal and vertical pasting laws.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and Example 3.10.
* Mathlib's `mateEquiv`, `conjugateEquiv`, and `Adj` bicategory APIs (Yuma Mizuno and
  Joël Riou).
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

/-! ### Left-adjoint horizontal and vertical concatenation comparisons -/

namespace leftAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Horizontal globular evaluation sends `repCompIso` of arbitrary paths to the ambient path
evaluation comparison `Path.evalComp`, flanked by the canonical path-evaluation equalities. -/
theorem horizontalEvaluation_repCompIso_hom {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    (horizontalEvaluation B a c).map
        (((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom) =
      eqToHom (horizontalRepresentation_rep (p.comp q)) ≫
        (Path.evalComp p q).hom ≫
        eqToHom (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep p).symm
          (horizontalRepresentation_rep q).symm) := by
  let f := (horizontalRepresentation B).rep p
  let g := (horizontalRepresentation B).rep q
  have hfg : Path.evalComp f.toPath g.toPath = Iso.refl (f ≫ g) :=
    (Path.evalComp_toPath f.toPath g).trans (Path.evalCons_cons Path.nil f g)
  rw [HorizontalRepresentation.repCompIso_hom_hom]
  erw [Functor.map_comp, Functor.map_comp, horizontalRepresentation_repIso_inv,
    StrictDoubleCategory.hCompIso_def, Functor.mapIso_hom,
    horizontalEvaluation_map_eq_horizontalCellEquiv, horizontalCellEquiv_hComp,
    ← horizontalEvaluation_map_eq_horizontalCellEquiv,
    ← horizontalEvaluation_map_eq_horizontalCellEquiv,
    horizontalRepresentation_repIso_hom, horizontalRepresentation_repIso_hom,
    horizontalRepresentation_mulIso_hom, hfg, Iso.refl_inv, Category.comp_id,
    Category.comp_id]
  erw [eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]
  rfl

/-- Isomorphism form of `horizontalEvaluation_repCompIso_hom`. -/
theorem horizontalEvaluation_repCompIso {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    (horizontalEvaluation B a c).mapIso
        (((leftAdjointDoubleCategory B).singletonFunctor a c).mapIso
          ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (horizontalRepresentation_rep (p.comp q)) ≪≫
        Path.evalComp p q ≪≫
        eqToIso (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep p).symm
          (horizontalRepresentation_rep q).symm) :=
  Iso.ext (horizontalEvaluation_repCompIso_hom p q)

/-- Evaluating the inverse horizontal `repCompIso` yields the inverse `Path.evalComp`. -/
theorem horizontalEvaluation_repCompIso_inv {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    (horizontalEvaluation B a c).map
        (((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom) =
      eqToHom (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep p)
          (horizontalRepresentation_rep q)) ≫
        (Path.evalComp p q).inv ≫
        eqToHom (horizontalRepresentation_rep (p.comp q)).symm := by
  have h := congrArg Iso.inv (horizontalEvaluation_repCompIso p q)
  simp only [Functor.mapIso_inv, Iso.trans_inv, eqToIso.inv, Category.assoc] at h
  exact h

/-- Vertical globular evaluation sends `repCompIso` of arbitrary adjunction paths to the
reversed opposite of `Path.evalAdjunctionComp`, flanked by the path-evaluation equalities. -/
theorem verticalEvaluation_repCompIso_hom {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).map
        (((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom) =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≫
        (Path.evalAdjunctionComp p q).symm.op.hom ≫
        eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _) (congrArg₂ (· ≫ ·)
          (verticalRepresentation_rep B p).symm
          (verticalRepresentation_rep B q).symm)) := by
  apply Quiver.Hom.unop_inj
  let f := (verticalRepresentation B).rep p
  let g := (verticalRepresentation B).rep q
  have hcomp : Path.evalAdjunctionComp
      (@Hom.toPath B (adjunctionQuiver B) a b f)
      (@Hom.toPath B (adjunctionQuiver B) b c g) =
      Iso.refl ((f ≫ g : (⟨a⟩ : Adj B) ⟶ ⟨c⟩) : Adj.Hom a c) :=
    (Path.evalAdjunctionComp_cons_toPath (@Path.nil B (adjunctionQuiver B) a) f g).trans rfl
  rw [HorizontalRepresentation.repCompIso_hom_hom]
  erw [Functor.map_comp, Functor.map_comp, unop_comp, unop_comp,
    verticalRepresentation_repIso_inv, StrictDoubleCategory.hCompIso_def,
    Functor.mapIso_hom, verticalEvaluation_vComp,
    verticalRepresentation_repIso_hom, verticalRepresentation_repIso_hom,
    verticalRepresentation_mulIso_hom, hcomp, unop_id, Iso.refl_hom,
    Category.id_comp, Category.id_comp]
  erw [eqToHom_unop, eqToHom_unop, eqToHom_unop,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, ← Category.assoc, eqToHom_trans,
    unop_comp, unop_comp, eqToHom_unop, eqToHom_unop, Category.assoc]

/-- Isomorphism form of `verticalEvaluation_repCompIso_hom`. -/
theorem verticalEvaluation_repCompIso {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).mapIso
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a c).mapIso
          ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≪≫
        (Path.evalAdjunctionComp p q).symm.op ≪≫
        eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _) (congrArg₂ (· ≫ ·)
          (verticalRepresentation_rep B p).symm
          (verticalRepresentation_rep B q).symm)) :=
  Iso.ext (verticalEvaluation_repCompIso_hom p q)

/-- Evaluating the inverse vertical `repCompIso` yields the opposite of
`Path.evalAdjunctionComp`. -/
theorem verticalEvaluation_repCompIso_inv {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).map
        (((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom) =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _) (congrArg₂ (· ≫ ·)
          (verticalRepresentation_rep B p)
          (verticalRepresentation_rep B q))) ≫
        (Path.evalAdjunctionComp p q).op.hom ≫
        eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q)).symm) := by
  have h := congrArg Iso.inv (verticalEvaluation_repCompIso p q)
  simp only [Functor.mapIso_inv, Iso.trans_inv, eqToIso.inv, Category.assoc] at h
  exact h

end leftAdjointDoubleCategory

/-! ### Mates preservation of concatenation comparisons and four-sided reduction -/

namespace rightAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Taking mates sends the forward horizontal `repCompIso` cell of arbitrary paths to the
corresponding right-adjoint `repCompIso` cell up to boundary equality. -/
theorem mates_map_horizontalRepCompIso_hom_heq {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    HEq
      ((matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory.horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell))
      (((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell) :=
  (heq_of_eq ((representedMatesDoubleIso B).hom.map_horizontal_repCompIso_hom_cell ⟨p⟩ ⟨q⟩)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..)

/-- Taking mates sends the inverse horizontal `repCompIso` cell of arbitrary paths to the
inverse right-adjoint `repCompIso` cell up to boundary equality. -/
theorem mates_map_horizontalRepCompIso_inv_heq {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    HEq
      ((matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory.horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell))
      (((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell) :=
  (heq_of_eq ((representedMatesDoubleIso B).hom.map_horizontal_repCompIso_inv_cell ⟨p⟩ ⟨q⟩)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..)

/-- Right-adjoint horizontal evaluation sends `repCompIso` of arbitrary paths to `Path.evalComp`. -/
theorem horizontalEvaluation_repCompIso_hom {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    (horizontalEvaluation B a c).map (((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom) =
      eqToHom (horizontalRepresentation_rep B (p.comp q)) ≫
        (Path.evalComp p q).hom ≫
        eqToHom (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep B p).symm
          (horizontalRepresentation_rep B q).symm) := by
  let f := (horizontalRepresentation B).rep p
  let g := (horizontalRepresentation B).rep q
  have hfg : Path.evalComp f.toPath g.toPath = Iso.refl (f ≫ g) :=
    (Path.evalComp_toPath f.toPath g).trans (Path.evalCons_cons Path.nil f g)
  rw [HorizontalRepresentation.repCompIso_hom_hom]
  erw [Functor.map_comp, Functor.map_comp, horizontalRepresentation_repIso_inv,
    StrictDoubleCategory.hCompIso_def, Functor.mapIso_hom, horizontalEvaluation_hComp,
    horizontalRepresentation_repIso_hom, horizontalRepresentation_repIso_hom,
    horizontalEvaluation_mulIso_hom, hfg, Iso.refl_inv, Category.comp_id, Category.comp_id]
  erw [eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]
  rfl

/-- Isomorphism form of `rightAdjointDoubleCategory.horizontalEvaluation_repCompIso_hom`. -/
theorem horizontalEvaluation_repCompIso {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    (horizontalEvaluation B a c).mapIso
        (((rightAdjointDoubleCategory B).singletonFunctor a c).mapIso
          ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (horizontalRepresentation_rep B (p.comp q)) ≪≫
        Path.evalComp p q ≪≫
        eqToIso (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep B p).symm
          (horizontalRepresentation_rep B q).symm) :=
  Iso.ext (horizontalEvaluation_repCompIso_hom p q)

/-- Evaluating the inverse right-adjoint horizontal `repCompIso` yields the inverse
`Path.evalComp`. -/
theorem horizontalEvaluation_repCompIso_inv {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    (horizontalEvaluation B a c).map (((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom) =
      eqToHom (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep B p)
          (horizontalRepresentation_rep B q)) ≫
        (Path.evalComp p q).inv ≫
        eqToHom (horizontalRepresentation_rep B (p.comp q)).symm := by
  have h := congrArg Iso.inv (horizontalEvaluation_repCompIso p q)
  simp only [Functor.mapIso_inv, Iso.trans_inv, eqToIso.inv, Category.assoc] at h
  exact h

/-- Taking mates sends the forward vertical `repCompIso` cell of arbitrary adjunction paths to the
corresponding right-adjoint `repCompIso` cell up to boundary equality. -/
theorem mates_map_verticalRepCompIso_hom_heq {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    HEq
      ((matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory.verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell))
      (((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell) :=
  (heq_of_eq ((representedMatesDoubleIso B).hom.map_vertical_repCompIso_hom_cell ⟨p⟩ ⟨q⟩)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..)

/-- Taking mates sends the inverse vertical `repCompIso` cell of arbitrary adjunction paths to
the inverse right-adjoint `repCompIso` cell up to boundary equality. -/
theorem mates_map_verticalRepCompIso_inv_heq {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    HEq
      ((matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory.verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell))
      (((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell) :=
  (heq_of_eq ((representedMatesDoubleIso B).hom.map_vertical_repCompIso_inv_cell ⟨p⟩ ⟨q⟩)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..)

private theorem verticalGlobular_heq {B : Type u} [CategoryTheory.Bicategory.{w, v} B]
    {a b a' b' : B} (ha : a' = a) (hb : b' = b)
    (l₁ : (rightAdjointDoubleCategory B).VerticalGlobular a' b')
    (l₂ : (rightAdjointDoubleCategory B).VerticalGlobular a b)
    (h : HEq l₁.edge l₂.edge) : HEq l₁ l₂ := by
  cases ha
  cases hb
  exact heq_of_eq (HorizontalGlobular.ext (eq_of_heq h))

private theorem verticalEvaluation_map_heq {B : Type u} [CategoryTheory.Bicategory.{w, v} B]
    {a b a' b' : B} (ha : a' = a) (hb : b' = b)
    {l₁ r₁ : (rightAdjointDoubleCategory B).VerticalGlobular a' b'}
    {l₂ r₂ : (rightAdjointDoubleCategory B).VerticalGlobular a b}
    {β₁ : l₁ ⟶ r₁} {β₂ : l₂ ⟶ r₂}
    (hl : HEq l₁ l₂) (hr : HEq r₁ r₂) (hcell : HEq β₁.cell β₂.cell) :
    HEq ((verticalEvaluation B a' b').map β₁) ((verticalEvaluation B a b).map β₂) := by
  cases ha
  cases hb
  cases eq_of_heq hl
  cases eq_of_heq hr
  exact heq_of_eq (congrArg (verticalEvaluation B a b).map
    (HorizontalGlobular.hom_ext (eq_of_heq hcell)))

/-- Right-adjoint vertical evaluation sends `repCompIso` of arbitrary adjunction paths to the
reversed opposite of `Path.evalAdjunctionComp`. -/
theorem verticalEvaluation_repCompIso_hom {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).map (((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom) =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≫
        (Path.evalAdjunctionComp p q).symm.op.hom ≫
        eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _) (congrArg₂ (· ≫ ·)
          (verticalRepresentation_rep B p).symm
          (verticalRepresentation_rep B q).symm)) := by
  have hm_ev := Functor.congr_hom (mates_verticalEvaluation B a c)
    ((leftAdjointDoubleCategory.verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom
  dsimp only at hm_ev
  rw [leftAdjointDoubleCategory.verticalEvaluation_repCompIso_hom p q] at hm_ev
  have heq1 : HEq
      ((verticalEvaluation B ((matesDoubleIso B).hom.obj a)
          ((matesDoubleIso B).hom.obj c)).map
        (((matesDoubleIso B).hom.verticalGlobularFunctor a c).map
          ((leftAdjointDoubleCategory.verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom))
      ((Path.evalAdjunctionComp p q).symm.op.hom) :=
    ((conj_eqToHom_iff_heq' _ _ _ _).mp hm_ev).trans
      ((conj_eqToHom_iff_heq' _ (Path.evalAdjunctionComp p q).symm.op.hom
        (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (leftAdjointDoubleCategory.verticalRepresentation_rep B
            (@Path.comp B (adjunctionQuiver B) _ _ _ p q)))
        (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _) (congrArg₂ (· ≫ ·)
          (leftAdjointDoubleCategory.verticalRepresentation_rep B p).symm
          (leftAdjointDoubleCategory.verticalRepresentation_rep B q).symm))).mp rfl)
  have heq2 := verticalEvaluation_map_heq (B := B)
    (ha := rfl) (hb := rfl)
    (β₁ := ((matesDoubleIso B).hom.verticalGlobularFunctor a c).map
      ((leftAdjointDoubleCategory.verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom)
    (β₂ := ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom)
    (verticalGlobular_heq rfl rfl _ _ (heq_of_eq
      (((representedMatesDoubleIso B).hom.vMap_toPath _).trans
        (congrArg (@Hom.toPath B (adjunctionQuiver B) a c)
          ((representedMatesDoubleIso B).hom.vGenerator_rep _)))))
    (verticalGlobular_heq rfl rfl _ _ (heq_of_eq
      (((representedMatesDoubleIso B).hom.vMap_toPath _).trans
        (congrArg (@Hom.toPath B (adjunctionQuiver B) a c)
          (((representedMatesDoubleIso B).hom.vertical.map_mul _ _).trans
            (congrArg₂ (verticalRepresentation B).mul
              ((representedMatesDoubleIso B).hom.vGenerator_rep p)
              ((representedMatesDoubleIso B).hom.vGenerator_rep q)))))))
    (mates_map_verticalRepCompIso_hom_heq p q)
  exact (conj_eqToHom_iff_heq' _ _ _ _).mpr (heq2.symm.trans heq1)

/-- Isomorphism form of `rightAdjointDoubleCategory.verticalEvaluation_repCompIso_hom`. -/
theorem verticalEvaluation_repCompIso {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).mapIso
        (((rightAdjointDoubleCategory B).transpose.singletonFunctor a c).mapIso
          ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≪≫
        (Path.evalAdjunctionComp p q).symm.op ≪≫
        eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _) (congrArg₂ (· ≫ ·)
          (verticalRepresentation_rep B p).symm
          (verticalRepresentation_rep B q).symm)) :=
  Iso.ext (verticalEvaluation_repCompIso_hom p q)

/-- Evaluating the inverse right-adjoint vertical `repCompIso` yields the opposite of
`Path.evalAdjunctionComp`. -/
theorem verticalEvaluation_repCompIso_inv {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).map (((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom) =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _) (congrArg₂ (· ≫ ·)
          (verticalRepresentation_rep B p)
          (verticalRepresentation_rep B q))) ≫
        (Path.evalAdjunctionComp p q).op.hom ≫
        eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q)).symm) := by
  have h := congrArg Iso.inv (verticalEvaluation_repCompIso p q)
  simp only [Functor.mapIso_inv, Iso.trans_inv, eqToIso.inv, Category.assoc] at h
  exact h

/-- Taking mates commutes with the four-sided boundary reduction equivalence `reduceCellEquiv`
up to boundary equality. -/
theorem mates_map_reduceCellEquiv_heq {a b c d : B}
    {p : Quiver.Path a b} {q : Quiver.Path c d}
    {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d}
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    HEq
      ((matesDoubleIso B).hom.map ((leftAdjointDoubleCategory.representation B).reduceCellEquiv
        p q l r α))
      ((representation B).reduceCellEquiv p q l r ((matesDoubleIso B).hom.map α)) :=
  (heq_of_eq ((representedMatesDoubleIso B).hom.map_reduceCellEquiv α)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..)

/-- Taking mates commutes with non-strict horizontal pasting of reduced squares along `repCompIso`
for arbitrary boundary paths. -/
theorem mates_map_reduceCellEquiv_hComp {a b c d e f : B}
    {p₁ : Quiver.Path a b} {q₁ : Quiver.Path d e}
    {p₂ : Quiver.Path b c} {q₂ : Quiver.Path e f}
    {l : @Path B (adjunctionQuiver B) a d} {m : @Path B (adjunctionQuiver B) b e}
    {r : @Path B (adjunctionQuiver B) c f}
    (α : (leftAdjointDoubleCategory B).Cell p₁ q₁ l m)
    (β : (leftAdjointDoubleCategory B).Cell p₂ q₂ m r) :
    (rightAdjointDoubleCategory B).changeBottom
        (((rightAdjointDoubleCategory B).singletonFunctor d f).mapIso
          ((horizontalRepresentation B).repCompIso ⟨q₁⟩ ⟨q₂⟩))
        ((rightAdjointDoubleCategory B).changeTop
          (((rightAdjointDoubleCategory B).singletonFunctor a c).mapIso
            ((horizontalRepresentation B).repCompIso ⟨p₁⟩ ⟨p₂⟩))
          ((representation B).reduceCellEquiv (p₁.comp p₂) (q₁.comp q₂) l r
            ((matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).hComp α β)))) =
      (representation B).hComp
        ((representation B).reduceCellEquiv p₁ q₁ l m ((matesDoubleIso B).hom.map α))
        ((representation B).reduceCellEquiv p₂ q₂ m r ((matesDoubleIso B).hom.map β)) := by
  have hm : (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).hComp α β) =
      (rightAdjointDoubleCategory B).hComp
        ((matesDoubleIso B).hom.map α) ((matesDoubleIso B).hom.map β) :=
    eq_of_heq ((heq_of_eq ((matesDoubleIso B).hom.map_hComp α β)).trans
      (DoubleCategoryStruct.Cell.cast_heq ..))
  rw [hm]
  exact (representation B).reduceCellEquiv_hComp_repCompIso
    ((matesDoubleIso B).hom.map α) ((matesDoubleIso B).hom.map β)

/-- Taking mates commutes with non-strict vertical pasting of reduced squares along `repCompIso`
for arbitrary boundary paths. -/
theorem mates_map_reduceCellEquiv_vComp {a b c d e f : B}
    {p : Quiver.Path a d} {m : Quiver.Path b e} {q : Quiver.Path c f}
    {l₁ : @Path B (adjunctionQuiver B) a b} {r₁ : @Path B (adjunctionQuiver B) d e}
    {l₂ : @Path B (adjunctionQuiver B) b c} {r₂ : @Path B (adjunctionQuiver B) e f}
    (α : (leftAdjointDoubleCategory B).Cell p m l₁ r₁)
    (β : (leftAdjointDoubleCategory B).Cell m q l₂ r₂) :
    (rightAdjointDoubleCategory B).changeRight
        (((rightAdjointDoubleCategory B).transpose.singletonFunctor d f).mapIso
          ((verticalRepresentation B).repCompIso ⟨r₁⟩ ⟨r₂⟩))
        ((rightAdjointDoubleCategory B).changeLeft
          (((rightAdjointDoubleCategory B).transpose.singletonFunctor a c).mapIso
            ((verticalRepresentation B).repCompIso ⟨l₁⟩ ⟨l₂⟩))
          ((representation B).reduceCellEquiv p q
            (@Path.comp B (adjunctionQuiver B) a b c l₁ l₂)
            (@Path.comp B (adjunctionQuiver B) d e f r₁ r₂)
            ((matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).vComp α β)))) =
      (representation B).vComp
        ((representation B).reduceCellEquiv p m l₁ r₁ ((matesDoubleIso B).hom.map α))
        ((representation B).reduceCellEquiv m q l₂ r₂ ((matesDoubleIso B).hom.map β)) := by
  have hm : (matesDoubleIso B).hom.map ((leftAdjointDoubleCategory B).vComp α β) =
      (rightAdjointDoubleCategory B).vComp
        ((matesDoubleIso B).hom.map α) ((matesDoubleIso B).hom.map β) :=
    eq_of_heq ((heq_of_eq ((matesDoubleIso B).hom.map_vComp α β)).trans
      (DoubleCategoryStruct.Cell.cast_heq ..))
  rw [hm]
  exact (representation B).reduceCellEquiv_vComp_repCompIso
    ((matesDoubleIso B).hom.map α) ((matesDoubleIso B).hom.map β)

end rightAdjointDoubleCategory

end TauCeti.Bicategory
