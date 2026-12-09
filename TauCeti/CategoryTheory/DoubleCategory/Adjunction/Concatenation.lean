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
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Reduction
import TauCeti.CategoryTheory.DoubleCategory.Representation.Functor
import TauCeti.CategoryTheory.EqToHom

/-!
# Evaluation and mates preservation of path concatenation comparisons

The horizontal and vertical concatenation comparisons `repCompIso` of arbitrary paths in the
left- and right-adjoint double categories evaluate in any bicategory to the ambient path
comparisons `Quiver.Path.evalComp` and `Quiver.Path.evalAdjunctionComp`, without assuming
strictness. Taking mates preserves both horizontal and vertical `repCompIso`, and commutes with
the four-sided boundary reduction `reduceCellEquiv`.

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

private theorem horizontalEvaluation_map_hCompIso_hom {a b c : B}
    {p q : Quiver.Path a b} {p' q' : Quiver.Path b c}
    (e₁ : (leftAdjointDoubleCategory B).HorizontalIso p q)
    (e₂ : (leftAdjointDoubleCategory B).HorizontalIso p' q') :
    (horizontalEvaluation B a c).map ((leftAdjointDoubleCategory B).hCompIso e₁ e₂).hom =
      (Path.evalComp p p').hom ≫
        (horizontalEvaluation B a b).map e₁.hom ▷ p'.eval ≫
          q.eval ◁ (horizontalEvaluation B b c).map e₂.hom ≫
            (Path.evalComp q q').inv := by
  rw [StrictDoubleCategory.hCompIso_def, Functor.mapIso_hom]
  erw [horizontalEvaluation_map_eq_horizontalCellEquiv]
  rw [horizontalEvaluation_map_eq_horizontalCellEquiv,
    horizontalEvaluation_map_eq_horizontalCellEquiv, hCompFunctor_map_cell]
  exact horizontalCellEquiv_hComp e₁.hom.cell e₂.hom.cell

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
  dsimp only [HorizontalGlobular.edge]
  rw [Functor.map_comp, Functor.map_comp, horizontalEvaluation_map_hCompIso_hom,
    horizontalRepresentation_repIso_inv, horizontalRepresentation_repIso_hom,
    horizontalRepresentation_repIso_hom, horizontalRepresentation_mulIso_hom, hfg]
  erw [Iso.refl_inv, Category.comp_id, Category.comp_id, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, eqToHom_trans]
  -- `eqToHom` proofs and `f`/`g` path evaluations match definitionally.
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
        eqToHom (horizontalRepresentation_rep (p.comp q)).symm :=
  Functor.map_inv_of_mapIso_eq_eqToIso_trans (horizontalEvaluation B a c)
    (((leftAdjointDoubleCategory B).singletonFunctor a c).mapIso
      ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩))
    (horizontalEvaluation_repCompIso p q)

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
  let f : (⟨a⟩ : Adj B) ⟶ ⟨b⟩ := (verticalRepresentation B).rep p
  let g : (⟨b⟩ : Adj B) ⟶ ⟨c⟩ := (verticalRepresentation B).rep q
  have hcomp : Path.evalAdjunctionComp
      (@Hom.toPath B (adjunctionQuiver B) a b f)
      (@Hom.toPath B (adjunctionQuiver B) b c g) = Iso.refl (f ≫ g) :=
    -- `evalAdjunctionComp_cons_toPath` on `nil` evaluates to `Iso.refl`.
    (Path.evalAdjunctionComp_cons_toPath (@Path.nil B (adjunctionQuiver B) a) f g).trans rfl
  have hmul : ((verticalEvaluation B a c).map
      ((verticalRepresentation B).mulIso f g).hom).unop = 𝟙 (f ≫ g) :=
    congrArg Quiver.Hom.unop (verticalRepresentation_mulIso_hom B f g)
  rw [HorizontalRepresentation.repCompIso_hom_hom]
  dsimp only [HorizontalGlobular.edge]
  rw [Functor.map_comp, Functor.map_comp, unop_comp, unop_comp,
    StrictDoubleCategory.hCompIso_def, Functor.mapIso_hom]
  erw [verticalEvaluation_vComp]
  rw [hmul, verticalRepresentation_repIso_hom, verticalRepresentation_repIso_hom,
    verticalRepresentation_repIso_inv, hcomp]
  erw [Iso.refl_hom, Category.id_comp, Category.id_comp, eqToHom_unop, eqToHom_whiskerRight,
    eqToHom_unop, whiskerLeft_eqToHom, eqToHom_trans_assoc, Category.assoc, unop_comp, unop_comp,
    eqToHom_unop, eqToHom_unop, Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op, Category.assoc]
  -- Align `eqToHom` proofs across `eqToHom_trans_assoc` vs `eqToHom_unop`.
  rfl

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
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q)).symm) :=
  Functor.map_inv_of_mapIso_eq_eqToIso_trans (verticalEvaluation B a c)
    (((leftAdjointDoubleCategory B).transpose.singletonFunctor a c).mapIso
      ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩))
    (verticalEvaluation_repCompIso p q)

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
  (heq_of_eq ((representedMatesDoubleIso B).hom.horizontal.map_repCompIso_hom_cell ⟨p⟩ ⟨q⟩)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..)

/-- Taking mates sends the inverse horizontal `repCompIso` cell of arbitrary paths to the
inverse right-adjoint `repCompIso` cell up to boundary equality. -/
theorem mates_map_horizontalRepCompIso_inv_heq {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    HEq
      ((matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory.horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell))
      (((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell) :=
  (heq_of_eq ((representedMatesDoubleIso B).hom.horizontal.map_repCompIso_inv_cell ⟨p⟩ ⟨q⟩)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..)

/-- Right-adjoint horizontal evaluation sends `repCompIso` of arbitrary paths to `Path.evalComp`,
derived from the left-adjoint theorem via mates. -/
theorem horizontalEvaluation_repCompIso_hom {a b c : B}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    (horizontalEvaluation B a c).map (((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom) =
      eqToHom (horizontalRepresentation_rep B (p.comp q)) ≫
        (Path.evalComp p q).hom ≫
        eqToHom (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep B p).symm
          (horizontalRepresentation_rep B q).symm) := by
  have hl :
      ((matesDoubleIso B).hom.horizontalGlobularFunctor a c).obj
          ⟨((leftAdjointDoubleCategory.horizontalRepresentation B).rep (p.comp q)).toPath⟩ =
        ⟨((horizontalRepresentation B).rep (p.comp q)).toPath⟩ :=
    HorizontalGlobular.ext
      (((representedMatesDoubleIso B).hom.hMap_toPath _).trans
        (congrArg (@Hom.toPath B _ a c)
          ((representedMatesDoubleIso B).hom.hGenerator_rep _)))
  have hr :
      ((matesDoubleIso B).hom.horizontalGlobularFunctor a c).obj
          ⟨((leftAdjointDoubleCategory.horizontalRepresentation B).mul
            ((leftAdjointDoubleCategory.horizontalRepresentation B).rep p)
            ((leftAdjointDoubleCategory.horizontalRepresentation B).rep q)).toPath⟩ =
        ⟨((horizontalRepresentation B).mul
          ((horizontalRepresentation B).rep p)
          ((horizontalRepresentation B).rep q)).toPath⟩ :=
    HorizontalGlobular.ext
      (((representedMatesDoubleIso B).hom.hMap_toPath _).trans
        (congrArg (@Hom.toPath B _ a c)
          (((representedMatesDoubleIso B).hom.horizontal.map_mul _ _).trans
            (congrArg₂ (horizontalRepresentation B).mul
              ((representedMatesDoubleIso B).hom.hGenerator_rep p)
              ((representedMatesDoubleIso B).hom.hGenerator_rep q)))))
  refine (horizontalEvaluation B a c).map_eq_eqToHom_conjugate_of_comp_eq
    (mates_horizontalEvaluation B a c)
    (leftAdjointDoubleCategory.horizontalEvaluation_repCompIso_hom p q) hl hr
    (HorizontalGlobular.hom_heq hl hr ?_)
  rw [StrictDoubleFunctor.horizontalGlobularFunctor_map_cell]
  exact (DoubleCategoryStruct.Cell.cast_heq ..).trans (mates_map_horizontalRepCompIso_hom_heq p q)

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
        eqToHom (horizontalRepresentation_rep B (p.comp q)).symm :=
  Functor.map_inv_of_mapIso_eq_eqToIso_trans (horizontalEvaluation B a c)
    (((rightAdjointDoubleCategory B).singletonFunctor a c).mapIso
      ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩))
    (horizontalEvaluation_repCompIso p q)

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
  let V₁ := leftAdjointDoubleCategory.verticalRepresentation B
  have hl : ((matesDoubleIso B).hom.verticalGlobularFunctor a c).obj
        ⟨@Hom.toPath B (adjunctionQuiver B) a c
          (V₁.rep (@Path.comp B (adjunctionQuiver B) _ _ _ p q))⟩ =
      ⟨@Hom.toPath B (adjunctionQuiver B) a c
        ((verticalRepresentation B).rep (@Path.comp B (adjunctionQuiver B) _ _ _ p q))⟩ :=
    HorizontalGlobular.ext (((representedMatesDoubleIso B).hom.vMap_toPath _).trans
      (congrArg (@Hom.toPath B (adjunctionQuiver B) a c)
        ((representedMatesDoubleIso B).hom.vGenerator_rep _)))
  have hr : ((matesDoubleIso B).hom.verticalGlobularFunctor a c).obj
        ⟨@Hom.toPath B (adjunctionQuiver B) a c (V₁.mul (V₁.rep p) (V₁.rep q))⟩ =
      ⟨@Hom.toPath B (adjunctionQuiver B) a c
        ((verticalRepresentation B).mul
          ((verticalRepresentation B).rep p) ((verticalRepresentation B).rep q))⟩ :=
    HorizontalGlobular.ext (((representedMatesDoubleIso B).hom.vMap_toPath _).trans
      (congrArg (@Hom.toPath B (adjunctionQuiver B) a c)
        (((representedMatesDoubleIso B).hom.vertical.map_mul _ _).trans
          (congrArg₂ (verticalRepresentation B).mul
            ((representedMatesDoubleIso B).hom.vGenerator_rep p)
            ((representedMatesDoubleIso B).hom.vGenerator_rep q)))))
  refine (verticalEvaluation B a c).map_eq_eqToHom_conjugate_of_comp_eq
    (mates_verticalEvaluation B a c)
    (leftAdjointDoubleCategory.verticalEvaluation_repCompIso_hom p q) hl hr
    (HorizontalGlobular.hom_heq hl hr ?_)
  rw [StrictDoubleFunctor.verticalGlobularFunctor_map_cell]
  exact (DoubleCategoryStruct.Cell.cast_heq ..).trans (mates_map_verticalRepCompIso_hom_heq p q)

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
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q)).symm) :=
  Functor.map_inv_of_mapIso_eq_eqToIso_trans (verticalEvaluation B a c)
    (((rightAdjointDoubleCategory B).transpose.singletonFunctor a c).mapIso
      ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩))
    (verticalEvaluation_repCompIso p q)

/-- Taking mates commutes with the four-sided boundary reduction equivalence `reduceCellEquiv`
up to boundary equality. -/
theorem mates_map_reduceCellEquiv_heq {a b c d : B}
    {p : Quiver.Path a b} {q : Quiver.Path c d}
    {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d}
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    HEq
      ((matesDoubleIso B).hom.map ((leftAdjointDoubleCategory.representation B).reduceCellEquiv
        p q l r α))
      ((representation B).reduceCellEquiv p q l r ((matesDoubleIso B).hom.map α)) := by
  have h := (representedMatesDoubleIso B).hom.mapSquare_reduceCellEquiv α
  rw [ImplicitDoubleFunctor.mapSquare_def] at h
  have hcast :
      (representedMatesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r α) ≍
      (representation B).reduceCellEquiv ((representedMatesDoubleIso B).hom.hMap p)
        ((representedMatesDoubleIso B).hom.hMap q) ((representedMatesDoubleIso B).hom.vMap l)
        ((representedMatesDoubleIso B).hom.vMap r) ((representedMatesDoubleIso B).hom.map α) :=
    (DoubleCategoryStruct.Cell.cast_heq
      (D := (rightAdjointDoubleCategory B).toDoubleCategoryStruct) _ _ _ _ _).symm.trans
      ((heq_of_eq h).trans
        (DoubleCategoryStruct.Cell.cast_heq
          (D := (rightAdjointDoubleCategory B).toDoubleCategoryStruct) _ _ _ _ _))
  refine (heq_of_eq (representedMatesDoubleIso_hom_map B _)).symm.trans (hcast.trans ?_)
  have hfn : (representedMatesDoubleIso B).hom.toImplicitDoubleFunctor = matesFunctor B :=
    representedMatesDoubleIso_hom_toImplicitDoubleFunctor B
  -- Rewrite the underlying implicit double functor along `hfn` so boundary maps compute.
  change (representation B).reduceCellEquiv
    ((representedMatesDoubleIso B).hom.toImplicitDoubleFunctor.hMap p)
    ((representedMatesDoubleIso B).hom.toImplicitDoubleFunctor.hMap q)
    ((representedMatesDoubleIso B).hom.toImplicitDoubleFunctor.vMap l)
    ((representedMatesDoubleIso B).hom.toImplicitDoubleFunctor.vMap r)
    ((representedMatesDoubleIso B).hom.toImplicitDoubleFunctor.map α) ≍
    (representation B).reduceCellEquiv p q l r ((matesDoubleIso B).hom.map α)
  rw [hfn]
  -- `matesFunctor` fixes objects and paths by definition, and agrees with `matesDoubleIso`
  -- on cells.
  rfl

end rightAdjointDoubleCategory

end TauCeti.Bicategory
