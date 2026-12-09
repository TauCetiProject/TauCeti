/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Right.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Pasting
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Right
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Functor

/-!
# Evaluation and mates preservation of path concatenation comparisons

In `leftAdjointDoubleCategory B` and `rightAdjointDoubleCategory B` for an arbitrary (non-strict)
bicategory `B`, the horizontal and vertical concatenation comparisons `repCompIso` evaluate to the
ambient path comparisons `Quiver.Path.evalComp` and `Quiver.Path.evalAdjunctionComp` (reversed in
the 2-cell dual of `Adj B`), flanked by the canonical path-evaluation equalities.

Because the left- and right-adjoint representations choose propositionally equal generators on
every path, taking mates preserves the recursive comparisons `repIso`, the horizontal and vertical
concatenation comparisons `repCompIso`, and the four-sided boundary reduction `reduceCellEquiv` up
to those canonical equalities of representatives (and hence heterogeneously on cells).

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and Example 3.10.
* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), Proposition 2.2.

Reuse Mathlib's `CategoryTheory.Bicategory.mateEquiv`, `conjugateEquiv`, and `Adj` by Yuma Mizuno
and Joël Riou.
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

/-! ### Left-adjoint horizontal and vertical concatenation comparisons -/

namespace leftAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Horizontal globular evaluation sends `repCompIso` of arbitrary horizontal paths to
`Path.evalComp`, flanked by the canonical path-evaluation equalities. -/
theorem horizontalEvaluation_repCompIso_hom {a b c : B}
    (p : Path a b) (q : Path b c) :
    (horizontalEvaluation B a c).map
        ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom =
      eqToHom (horizontalRepresentation_rep (p.comp q)) ≫
        (Path.evalComp p q).hom ≫
        eqToHom (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep p).symm
          (horizontalRepresentation_rep q).symm) :=
  (horizontalPathEvaluation B).map_repCompIso_hom p q

/-- Isomorphism form of `leftAdjointDoubleCategory.horizontalEvaluation_repCompIso_hom`. -/
theorem horizontalEvaluation_repCompIso {a b c : B}
    (p : Path a b) (q : Path b c) :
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
    (p : Path a b) (q : Path b c) :
    (horizontalEvaluation B a c).map
        ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom =
      eqToHom (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep p)
          (horizontalRepresentation_rep q)) ≫
        (Path.evalComp p q).inv ≫
        eqToHom (horizontalRepresentation_rep (p.comp q)).symm :=
  (horizontalPathEvaluation B).map_repCompIso_inv p q

/-- Under `cellEquiv`, the forward horizontal `repCompIso` cell evaluates to `Path.evalComp.hom`
flanked by the evaluation equalities and horizontal globular unitors. -/
theorem cellEquiv_horizontalRepCompIso_hom {a b c : B}
    (p : Path a b) (q : Path b c) :
    cellEquiv ((horizontalRepresentation B).rep (p.comp q)).toPath
        (((horizontalRepresentation B).rep p).toPath.eval ≫
          ((horizontalRepresentation B).rep q).toPath.eval).toPath
        (@Path.nil B (adjunctionQuiver B) a) (@Path.nil B (adjunctionQuiver B) c)
        ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell =
      (ρ_ ((horizontalRepresentation B).rep (p.comp q)).toPath.eval).hom ≫
        (eqToHom (horizontalRepresentation_rep (p.comp q)) ≫
          (Path.evalComp p q).hom ≫
          eqToHom (congrArg₂ (· ≫ ·)
            (horizontalRepresentation_rep p).symm
            (horizontalRepresentation_rep q).symm)) ≫
        (λ_ (((horizontalRepresentation B).rep p).toPath.eval ≫
          ((horizontalRepresentation B).rep q).toPath.eval).toPath.eval).inv := by
  have h := cellEquiv_horizontalGlobular ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom
  -- Unfold singleton horizontal representatives (`Path.eval_toPath`) before rewriting evaluation.
  erw [horizontalEvaluation_repCompIso_hom] at h
  exact h

/-- Under `cellEquiv`, the inverse horizontal `repCompIso` cell evaluates to `Path.evalComp.inv`
flanked by the evaluation equalities and horizontal globular unitors. -/
theorem cellEquiv_horizontalRepCompIso_inv {a b c : B}
    (p : Path a b) (q : Path b c) :
    cellEquiv (((horizontalRepresentation B).rep p).toPath.eval ≫
          ((horizontalRepresentation B).rep q).toPath.eval).toPath
        ((horizontalRepresentation B).rep (p.comp q)).toPath
        (@Path.nil B (adjunctionQuiver B) a) (@Path.nil B (adjunctionQuiver B) c)
        ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell =
      (ρ_ (((horizontalRepresentation B).rep p).toPath.eval ≫
          ((horizontalRepresentation B).rep q).toPath.eval).toPath.eval).hom ≫
        (eqToHom (congrArg₂ (· ≫ ·)
            (horizontalRepresentation_rep p)
            (horizontalRepresentation_rep q)) ≫
          (Path.evalComp p q).inv ≫
          eqToHom (horizontalRepresentation_rep (p.comp q)).symm) ≫
        (λ_ ((horizontalRepresentation B).rep (p.comp q)).toPath.eval).inv := by
  have h := cellEquiv_horizontalGlobular ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom
  -- Unfold singleton horizontal representatives (`Path.eval_toPath`) before rewriting evaluation.
  erw [horizontalEvaluation_repCompIso_inv] at h
  exact h

private theorem verticalEvaluation_hCompIso_hom {a b c : B}
    {p q : @Path B (adjunctionQuiver B) a b} {p' q' : @Path B (adjunctionQuiver B) b c}
    (e₁ : (leftAdjointDoubleCategory B).VerticalIso p q)
    (e₂ : (leftAdjointDoubleCategory B).VerticalIso p' q') :
    ((verticalEvaluation B a c).map
        ((leftAdjointDoubleCategory B).transpose.hCompIso e₁ e₂).hom).unop =
      (Path.evalAdjunctionComp q q').hom ≫
        ((verticalEvaluation B a b).map e₁.hom).unop ▷ q'.evalAdjunction ≫
          p.evalAdjunction ◁ ((verticalEvaluation B b c).map e₂.hom).unop ≫
            (Path.evalAdjunctionComp p p').inv := by
  rw [StrictDoubleCategory.hCompIso_def, Functor.mapIso_hom]
  exact verticalEvaluation_vComp e₁.hom e₂.hom

/-- Vertical globular evaluation sends `repCompIso` of arbitrary adjunction paths to the
reversed opposite of `Path.evalAdjunctionComp`, flanked by the path-evaluation equalities. -/
theorem verticalEvaluation_repCompIso_hom {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).map
        ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≫
        (Path.evalAdjunctionComp p q).symm.op.hom ≫
        eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (congrArg₂ (CategoryStruct.comp (obj := Adj B))
            (verticalRepresentation_rep B p).symm
            (verticalRepresentation_rep B q).symm)) := by
  apply Quiver.Hom.unop_inj
  have hfg := Path.evalAdjunctionComp_cons_toPath (@Path.nil B (adjunctionQuiver B) a)
    ((verticalRepresentation B).rep p) ((verticalRepresentation B).rep q)
  rw [HorizontalRepresentation.repCompIso_hom_hom]
  dsimp only [StrictDoubleCategory.HorizontalGlobular.edge]
  rw [Functor.map_comp, Functor.map_comp, unop_comp, unop_comp,
    verticalEvaluation_hCompIso_hom, verticalRepresentation_mulIso_hom]
  -- `repIso`, `evalAdjunctionComp`, and `unop` use `HorizontalGlobular.edge` on `toPath` endpoints.
  erw [verticalRepresentation_repIso_hom, verticalRepresentation_repIso_hom,
    verticalRepresentation_repIso_inv, hfg, unop_comp, unop_comp,
    eqToHom_unop, eqToHom_unop, eqToHom_unop, eqToHom_unop, eqToHom_unop]
  · simp only [Iso.refl_hom, Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op]
    -- Whiskerings and `𝟙` use singleton `evalAdjunction_toPath` endpoints.
    erw [Bicategory.eqToHom_whiskerRight, Bicategory.whiskerLeft_eqToHom, Category.id_comp]
    apply eq_of_heq
    refine ((@comp_eqToHom_heq ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) _ _ _ _ _ _).trans ?_).trans
      (@comp_eqToHom_heq ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) _ _ _ _ _ _).symm
    refine ((@eqToHom_comp_heq ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) _ _ _ _ _ _).trans ?_).trans
      (@eqToHom_comp_heq ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) _ _ _ _ _ _).symm
    exact (@eqToHom_comp_heq ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) _ _ _ _ _ _).trans
      (@eqToHom_comp_heq ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) _ _ _ _ _ _)
  · simp only [verticalEvaluation_obj]
    -- `edgeComp` of two singleton adjunction paths is `Path.nil.cons f |>.cons g`.
    erw [Path.evalAdjunction_cons_cons, Path.evalAdjunction_toPath]

/-- Isomorphism form of `leftAdjointDoubleCategory.verticalEvaluation_repCompIso_hom`. -/
theorem verticalEvaluation_repCompIso {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).mapIso
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a c).mapIso
          ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≪≫
        (Path.evalAdjunctionComp p q).symm.op ≪≫
        eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (congrArg₂ (CategoryStruct.comp (obj := Adj B))
            (verticalRepresentation_rep B p).symm
            (verticalRepresentation_rep B q).symm)) :=
  Iso.ext (verticalEvaluation_repCompIso_hom p q)

/-- Evaluating the inverse vertical `repCompIso` yields the opposite of
`Path.evalAdjunctionComp`. -/
theorem verticalEvaluation_repCompIso_inv {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).map
        ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (congrArg₂ (CategoryStruct.comp (obj := Adj B))
            (verticalRepresentation_rep B p)
            (verticalRepresentation_rep B q))) ≫
        (Path.evalAdjunctionComp p q).op.hom ≫
        eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q)).symm) := by
  have h := congrArg Iso.inv (verticalEvaluation_repCompIso p q)
  dsimp only [StrictDoubleCategory.singletonFunctor, inducedFunctor_obj] at h
  simpa only [Functor.mapIso_inv, CategoryTheory.inducedFunctor_map, Iso.trans_inv,
    Iso.op_inv, Iso.op_hom, Iso.symm_hom, Iso.symm_inv, eqToIso.inv, Category.assoc] using h

/-- The reversed left component of the forward vertical `repCompIso` cell is the inverse
left-adjoint comparison `(Adj.lIso (Path.evalAdjunctionComp p q)).inv` flanked by the
left-adjoint evaluation equalities. -/
theorem verticalCellEquiv_verticalRepCompIso_hom {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    verticalCellEquiv
        (@Hom.toPath B (adjunctionQuiver B) a c
          ((verticalRepresentation B).rep (@Path.comp B (adjunctionQuiver B) _ _ _ p q)))
        (@Hom.toPath B (adjunctionQuiver B) a c
          ((verticalRepresentation B).mul ((verticalRepresentation B).rep p)
            ((verticalRepresentation B).rep q)))
        ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell =
      eqToHom (congrArg Adj.Hom.l
          (congrArg₂ (CategoryStruct.comp (obj := Adj B))
            (verticalRepresentation_rep B p) (verticalRepresentation_rep B q))) ≫
        (Adj.lIso (Path.evalAdjunctionComp p q)).inv ≫
        eqToHom (congrArg Adj.Hom.l
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))).symm := by
  have h := congrArg (fun σ ↦ σ.unop.τl) (verticalEvaluation_repCompIso_hom p q)
  -- `verticalEvaluation_map_τl` and `VerticalGlobular.homEquiv_apply` expose `verticalCellEquiv`.
  erw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply, unop_comp, unop_comp,
    eqToHom_unop, eqToHom_unop, Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op,
    Adj.comp_τl, Adj.comp_τl, Adj.eqToHom_τl, Adj.eqToHom_τl, ← Adj.lIso_inv,
    Category.assoc] at h
  exact h

/-- The reversed left component of the inverse vertical `repCompIso` cell is the forward
left-adjoint comparison `(Adj.lIso (Path.evalAdjunctionComp p q)).hom` flanked by the
left-adjoint evaluation equalities. -/
theorem verticalCellEquiv_verticalRepCompIso_inv {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    verticalCellEquiv
        (@Hom.toPath B (adjunctionQuiver B) a c
          ((verticalRepresentation B).mul ((verticalRepresentation B).rep p)
            ((verticalRepresentation B).rep q)))
        (@Hom.toPath B (adjunctionQuiver B) a c
          ((verticalRepresentation B).rep (@Path.comp B (adjunctionQuiver B) _ _ _ p q)))
        ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell =
      eqToHom (congrArg Adj.Hom.l
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≫
        (Adj.lIso (Path.evalAdjunctionComp p q)).hom ≫
        eqToHom (congrArg Adj.Hom.l
          (congrArg₂ (CategoryStruct.comp (obj := Adj B)) (verticalRepresentation_rep B p)
            (verticalRepresentation_rep B q))).symm := by
  have h := congrArg (fun σ ↦ σ.unop.τl) (verticalEvaluation_repCompIso_inv p q)
  -- `verticalEvaluation_map_τl` and `VerticalGlobular.homEquiv_apply` expose `verticalCellEquiv`.
  erw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply, unop_comp, unop_comp,
    eqToHom_unop, eqToHom_unop, Iso.op_hom, Quiver.Hom.unop_op,
    Adj.comp_τl, Adj.comp_τl, Adj.eqToHom_τl, Adj.eqToHom_τl, ← Adj.lIso_hom,
    Category.assoc] at h
  exact h

end leftAdjointDoubleCategory

/-! ### Mates preservation of representation comparisons and boundary reductions -/

namespace rightAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- The horizontal representatives in `L(B)` and `R(B)` agree on every path. -/
theorem horizontalRepresentation_rep_eq {a b : B} (p : Path a b) :
    (leftAdjointDoubleCategory.horizontalRepresentation B).rep p =
      (horizontalRepresentation B).rep p :=
  (mates_preservesHorizontalRepresentation B).map_rep p

/-- The vertical representatives in `L(B)` and `R(B)` agree on every adjunction path. -/
theorem verticalRepresentation_rep_eq {a b : B} (l : @Path B (adjunctionQuiver B) a b) :
    (leftAdjointDoubleCategory.verticalRepresentation B).rep l =
      (verticalRepresentation B).rep l :=
  (mates_preservesVerticalRepresentation B).map_rep l

/-- Taking mates carries the recursive horizontal path comparison `repIso` in `L(B)` to that
in `R(B)` up to the canonical equality of representing arrows. -/
theorem mates_horizontalGlobularFunctor_mapIso_repIso {a b : B} (p : Quiver.Path a b) :
    ((matesDoubleIso B).hom.horizontalGlobularFunctor a b).mapIso
        ((leftAdjointDoubleCategory.horizontalRepresentation B).repIso p) =
      (horizontalRepresentation B).repIso p ≪≫
        eqToIso (congrArg (fun f : a ⟶ b ↦
          (⟨f.toPath⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a b))
          (horizontalRepresentation_rep_eq p).symm) :=
  (mates_preservesHorizontalRepresentation B).map_repIso p

/-- Taking mates carries the recursive vertical path comparison `repIso` in `L(B)` to that
in `R(B)` up to the canonical equality of representing adjunctions. -/
theorem mates_verticalGlobularFunctor_mapIso_repIso {a b : B}
    (l : @Quiver.Path B (adjunctionQuiver B) a b) :
    ((matesDoubleIso B).hom.verticalGlobularFunctor a b).mapIso
        ((leftAdjointDoubleCategory.verticalRepresentation B).repIso l) =
      (verticalRepresentation B).repIso l ≪≫
        eqToIso (congrArg (fun f : Adj.Hom a b ↦
          (⟨@Hom.toPath B (adjunctionQuiver B) a b f⟩ :
            (rightAdjointDoubleCategory B).VerticalGlobular a b))
          (verticalRepresentation_rep_eq l).symm) :=
  (mates_preservesVerticalRepresentation B).map_repIso l

private theorem horizontalGlobular_map_repIso_inv_heq {a b : B} (p : Path a b) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.horizontalRepresentation B).repIso p).inv.cell ≍
      ((horizontalRepresentation B).repIso p).inv.cell := by
  have h := congrArg HorizontalGlobular.Hom.cell
    ((mates_preservesHorizontalRepresentation B).map_repIso_inv p)
  rw [StrictDoubleFunctor.horizontalGlobularFunctor_map_cell,
    HorizontalGlobular.eqToHom_comp_cell] at h
  exact (DoubleCategoryStruct.Cell.cast_heq ..).symm.trans
    ((heq_of_eq h).trans (DoubleCategoryStruct.Cell.cast_heq ..))

private theorem verticalGlobular_map_repIso_inv_heq {a b : B}
    (l : @Path B (adjunctionQuiver B) a b) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.verticalRepresentation B).repIso l).inv.cell ≍
      ((verticalRepresentation B).repIso l).inv.cell := by
  have h := congrArg HorizontalGlobular.Hom.cell
    ((mates_preservesVerticalRepresentation B).map_repIso_inv l)
  erw [StrictDoubleFunctor.verticalGlobularFunctor_map_cell,
    HorizontalGlobular.eqToHom_comp_cell] at h
  exact (DoubleCategoryStruct.Cell.cast_heq ..).symm.trans
    ((heq_of_eq h).trans (DoubleCategoryStruct.Cell.cast_heq ..))

private theorem mates_map_hComp_repIso_hom_heq {a b c : B} (p : Path a b) (q : Path b c) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).hComp
          ((leftAdjointDoubleCategory.horizontalRepresentation B).repIso p).hom.cell
          ((leftAdjointDoubleCategory.horizontalRepresentation B).repIso q).hom.cell) ≍
      (rightAdjointDoubleCategory B).hComp
        ((horizontalRepresentation B).repIso p).hom.cell
        ((horizontalRepresentation B).repIso q).hom.cell := by
  have hp := congrArg Quiver.Hom.toPath (horizontalRepresentation_rep_eq (B := B) p)
  have hq := congrArg Quiver.Hom.toPath (horizontalRepresentation_rep_eq (B := B) q)
  rw [(matesDoubleIso B).hom.map_hComp]
  refine (DoubleCategoryStruct.Cell.cast_heq ..).trans
    ((rightAdjointDoubleCategory B).toDoubleCategoryStruct.hComp_heq
      rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl (heq_of_eq hp) (heq_of_eq hq)
      HEq.rfl HEq.rfl HEq.rfl ?_ ?_)
  · exact (heq_of_eq ((mates_preservesHorizontalRepresentation B).map_repIso_hom p)).trans
      (DoubleCategoryStruct.Cell.cast_heq ..)
  · exact (heq_of_eq ((mates_preservesHorizontalRepresentation B).map_repIso_hom q)).trans
      (DoubleCategoryStruct.Cell.cast_heq ..)

/-- Taking mates sends the forward horizontal `repCompIso` cell of arbitrary paths to the
corresponding right-adjoint `repCompIso` cell, up to the equality of representatives. -/
theorem mates_map_horizontalRepCompIso_hom_heq {a b c : B}
    (p : Path a b) (q : Path b c) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell ≍
      ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell := by
  have hpq := congrArg Quiver.Hom.toPath (horizontalRepresentation_rep_eq (B := B) (p.comp q))
  have hcomp :
      ((leftAdjointDoubleCategory.horizontalRepresentation B).rep p).toPath.comp
          ((leftAdjointDoubleCategory.horizontalRepresentation B).rep q).toPath =
        ((horizontalRepresentation B).rep p).toPath.comp
          ((horizontalRepresentation B).rep q).toPath :=
    congrArg₂ Path.comp (congrArg Quiver.Hom.toPath (horizontalRepresentation_rep_eq (B := B) p))
      (congrArg Quiver.Hom.toPath (horizontalRepresentation_rep_eq (B := B) q))
  have hmul_bd := congrArg Quiver.Hom.toPath
    (congrArg₂ (· ≫ ·) (horizontalRepresentation_rep_eq (B := B) p)
      (horizontalRepresentation_rep_eq (B := B) q))
  rw [HorizontalRepresentation.repCompIso_hom_hom, HorizontalRepresentation.repCompIso_hom_hom]
  dsimp only [StrictDoubleCategory.HorizontalGlobular.edge]
  rw [HorizontalGlobular.comp_cell, HorizontalGlobular.comp_cell,
    HorizontalGlobular.comp_cell, HorizontalGlobular.comp_cell,
    hCompIso_hom_cell, hCompIso_hom_cell,
    StrictDoubleFunctor.map_cast, (matesDoubleIso B).hom.map_vComp]
  refine (DoubleCategoryStruct.Cell.cast_heq ..).trans ?_
  refine ((DoubleCategoryStruct.Cell.cast_heq ..).trans
    ((rightAdjointDoubleCategory B).toDoubleCategoryStruct.vComp_heq
      rfl rfl rfl rfl rfl rfl (heq_of_eq hpq) HEq.rfl (heq_of_eq hmul_bd)
      HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      (horizontalGlobular_map_repIso_inv_heq (p.comp q)) ?_)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..).symm
  rw [StrictDoubleFunctor.map_cast, (matesDoubleIso B).hom.map_vComp]
  refine (DoubleCategoryStruct.Cell.cast_heq ..).trans ?_
  refine ((DoubleCategoryStruct.Cell.cast_heq ..).trans
    ((rightAdjointDoubleCategory B).toDoubleCategoryStruct.vComp_heq
      rfl rfl rfl rfl rfl rfl HEq.rfl (heq_of_eq hcomp) (heq_of_eq hmul_bd)
      HEq.rfl HEq.rfl HEq.rfl HEq.rfl (mates_map_hComp_repIso_hom_heq p q) ?_)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..).symm
  have hmul := (horizontalRepresentation_mulIso_hom B
      ((leftAdjointDoubleCategory.horizontalRepresentation B).rep p)
      ((leftAdjointDoubleCategory.horizontalRepresentation B).rep q)).symm
  exact (heq_of_eq hmul).trans
    (HorizontalRepresentation.mulIso_hom_cell_congr_heq (horizontalRepresentation B)
      rfl rfl rfl (heq_of_eq (horizontalRepresentation_rep_eq p))
      (heq_of_eq (horizontalRepresentation_rep_eq q)))

/-- Taking mates carries the horizontal concatenation comparison `repCompIso` in `L(B)` to
that in `R(B)` up to the canonical equalities of representing arrows. -/
theorem mates_horizontalGlobularFunctor_mapIso_repCompIso {a b c : B}
    (p : Path a b) (q : Path b c) :
    ((matesDoubleIso B).hom.horizontalGlobularFunctor a c).mapIso
        (((leftAdjointDoubleCategory B).singletonFunctor a c).mapIso
          ((leftAdjointDoubleCategory.horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (congrArg (fun f : a ⟶ c ↦
          (⟨f.toPath⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a c))
          (horizontalRepresentation_rep_eq (p.comp q))) ≪≫
        ((rightAdjointDoubleCategory B).singletonFunctor a c).mapIso
          ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩) ≪≫
        eqToIso (congrArg (fun f : a ⟶ c ↦
          (⟨f.toPath⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a c))
          (congrArg₂ (· ≫ ·) (horizontalRepresentation_rep_eq p).symm
            (horizontalRepresentation_rep_eq q).symm)) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  simp only [Functor.mapIso_hom, inducedFunctor_map, Iso.trans_hom, eqToIso.hom,
    HorizontalGlobular.eqToHom_comp_eqToHom_cell,
    StrictDoubleFunctor.horizontalGlobularFunctor_map_cell]
  exact eq_of_heq ((DoubleCategoryStruct.Cell.cast_heq ..).trans
    ((mates_map_horizontalRepCompIso_hom_heq p q).trans
      (DoubleCategoryStruct.Cell.cast_heq ..).symm))

/-- Taking mates sends the inverse horizontal `repCompIso` cell of arbitrary paths to the
inverse right-adjoint `repCompIso` cell, up to the equality of representatives. -/
theorem mates_map_horizontalRepCompIso_inv_heq {a b c : B}
    (p : Path a b) (q : Path b c) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell ≍
      ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell := by
  have h := congrArg (fun e ↦ e.inv.cell)
    (mates_horizontalGlobularFunctor_mapIso_repCompIso (B := B) p q)
  simp only [Functor.mapIso_inv, inducedFunctor_map, Iso.trans_inv, eqToIso.inv,
    Category.assoc, HorizontalGlobular.eqToHom_comp_eqToHom_cell,
    StrictDoubleFunctor.horizontalGlobularFunctor_map_cell] at h
  exact (DoubleCategoryStruct.Cell.cast_heq ..).symm.trans
    ((heq_of_eq h).trans (DoubleCategoryStruct.Cell.cast_heq ..))

private theorem mates_map_vComp_verticalRepIso_hom_heq {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).vComp
          ((leftAdjointDoubleCategory.verticalRepresentation B).repIso p).hom.cell
          ((leftAdjointDoubleCategory.verticalRepresentation B).repIso q).hom.cell) ≍
      (rightAdjointDoubleCategory B).vComp
        ((verticalRepresentation B).repIso p).hom.cell
        ((verticalRepresentation B).repIso q).hom.cell := by
  have hp := congrArg (@Hom.toPath B (adjunctionQuiver B) a b)
    (verticalRepresentation_rep_eq (B := B) p)
  have hq := congrArg (@Hom.toPath B (adjunctionQuiver B) b c)
    (verticalRepresentation_rep_eq (B := B) q)
  erw [(matesDoubleIso B).hom.map_vComp]
  refine (DoubleCategoryStruct.Cell.cast_heq ..).trans
    ((rightAdjointDoubleCategory B).toDoubleCategoryStruct.vComp_heq
      rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl
      HEq.rfl (heq_of_eq hp) HEq.rfl (heq_of_eq hq) ?_ ?_)
  · have hp' := (mates_preservesVerticalRepresentation B).map_repIso_hom p
    erw [DoubleCategoryStruct.transpose_cast] at hp'
    exact (heq_of_eq hp').trans (DoubleCategoryStruct.Cell.cast_heq ..)
  · have hq' := (mates_preservesVerticalRepresentation B).map_repIso_hom q
    erw [DoubleCategoryStruct.transpose_cast] at hq'
    exact (heq_of_eq hq').trans (DoubleCategoryStruct.Cell.cast_heq ..)

/-- Taking mates sends the forward vertical `repCompIso` cell of arbitrary adjunction paths to
the corresponding right-adjoint `repCompIso` cell, up to the equality of representatives. -/
theorem mates_map_verticalRepCompIso_hom_heq {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell ≍
      ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell := by
  have hpq := congrArg (@Hom.toPath B (adjunctionQuiver B) a c)
    (verticalRepresentation_rep_eq (B := B) (@Path.comp B (adjunctionQuiver B) _ _ _ p q))
  have hcomp := congrArg₂ (@Path.comp B (adjunctionQuiver B) a b c)
    (congrArg (@Hom.toPath B (adjunctionQuiver B) a b) (verticalRepresentation_rep_eq (B := B) p))
    (congrArg (@Hom.toPath B (adjunctionQuiver B) b c) (verticalRepresentation_rep_eq (B := B) q))
  have hmul_bd := congrArg (@Hom.toPath B (adjunctionQuiver B) a c)
    (congrArg₂ (verticalRepresentation B).mul
      (verticalRepresentation_rep_eq (B := B) p) (verticalRepresentation_rep_eq (B := B) q))
  rw [HorizontalRepresentation.repCompIso_hom_hom, HorizontalRepresentation.repCompIso_hom_hom]
  dsimp only [StrictDoubleCategory.HorizontalGlobular.edge]
  rw [HorizontalGlobular.comp_cell, HorizontalGlobular.comp_cell,
    HorizontalGlobular.comp_cell, HorizontalGlobular.comp_cell,
    hCompIso_hom_cell, hCompIso_hom_cell]
  -- Unfold `transpose` casts, `transpose.vComp`, and `transpose.hComp` on both `L(B)` and `R(B)`.
  erw [DoubleCategoryStruct.transpose_cast, DoubleCategoryStruct.transpose_cast,
    DoubleCategoryStruct.transpose_cast, DoubleCategoryStruct.transpose_cast,
    DoubleCategoryStruct.transpose_vComp, DoubleCategoryStruct.transpose_vComp,
    DoubleCategoryStruct.transpose_vComp, DoubleCategoryStruct.transpose_vComp,
    DoubleCategoryStruct.transpose_hComp, DoubleCategoryStruct.transpose_hComp]
  rw [StrictDoubleFunctor.map_cast]
  erw [(matesDoubleIso B).hom.map_hComp]
  refine (DoubleCategoryStruct.Cell.cast_heq ..).trans ?_
  refine ((DoubleCategoryStruct.Cell.cast_heq ..).trans
    ((rightAdjointDoubleCategory B).toDoubleCategoryStruct.hComp_heq
      rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      (heq_of_eq hpq) HEq.rfl (heq_of_eq hmul_bd)
      (verticalGlobular_map_repIso_inv_heq (@Path.comp B (adjunctionQuiver B) _ _ _ p q)) ?_)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..).symm
  rw [StrictDoubleFunctor.map_cast]
  erw [(matesDoubleIso B).hom.map_hComp]
  refine (DoubleCategoryStruct.Cell.cast_heq ..).trans ?_
  refine ((DoubleCategoryStruct.Cell.cast_heq ..).trans
    ((rightAdjointDoubleCategory B).toDoubleCategoryStruct.hComp_heq
      rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      HEq.rfl (heq_of_eq hcomp) (heq_of_eq hmul_bd)
      (mates_map_vComp_verticalRepIso_hom_heq p q) ?_)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..).symm
  have hmul := (verticalRepresentation_mulIso_hom B
      ((leftAdjointDoubleCategory.verticalRepresentation B).rep p)
      ((leftAdjointDoubleCategory.verticalRepresentation B).rep q)).symm
  exact (heq_of_eq hmul).trans
    (HorizontalRepresentation.mulIso_hom_cell_congr_heq (verticalRepresentation B)
      rfl rfl rfl (heq_of_eq (verticalRepresentation_rep_eq p))
      (heq_of_eq (verticalRepresentation_rep_eq q)))

/-- Taking mates carries the vertical concatenation comparison `repCompIso` in `L(B)` to
that in `R(B)` up to the canonical equalities of representing adjunctions. -/
theorem mates_verticalGlobularFunctor_mapIso_repCompIso {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    ((matesDoubleIso B).hom.verticalGlobularFunctor a c).mapIso
        (((leftAdjointDoubleCategory B).transpose.singletonFunctor a c).mapIso
          ((leftAdjointDoubleCategory.verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (congrArg (fun f : Adj.Hom a c ↦
          (⟨@Hom.toPath B (adjunctionQuiver B) a c f⟩ :
            (rightAdjointDoubleCategory B).VerticalGlobular a c))
          (verticalRepresentation_rep_eq (@Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≪≫
        ((rightAdjointDoubleCategory B).transpose.singletonFunctor a c).mapIso
          ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩) ≪≫
        eqToIso (congrArg (fun f : Adj.Hom a c ↦
          (⟨@Hom.toPath B (adjunctionQuiver B) a c f⟩ :
            (rightAdjointDoubleCategory B).VerticalGlobular a c))
          (congrArg₂ (verticalRepresentation B).mul
            (verticalRepresentation_rep_eq p).symm
            (verticalRepresentation_rep_eq q).symm)) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  simp only [Functor.mapIso_hom, inducedFunctor_map, Iso.trans_hom, eqToIso.hom]
  erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell,
    StrictDoubleFunctor.verticalGlobularFunctor_map_cell]
  exact eq_of_heq ((DoubleCategoryStruct.Cell.cast_heq ..).trans
    ((mates_map_verticalRepCompIso_hom_heq p q).trans
      (DoubleCategoryStruct.Cell.cast_heq ..).symm))

/-- Taking mates sends the inverse vertical `repCompIso` cell of arbitrary adjunction paths
to the inverse right-adjoint `repCompIso` cell, up to the equality of representatives. -/
theorem mates_map_verticalRepCompIso_inv_heq {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell ≍
      ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell := by
  have h := congrArg (fun e ↦ e.inv.cell)
    (mates_verticalGlobularFunctor_mapIso_repCompIso (B := B) p q)
  simp only [Functor.mapIso_inv, inducedFunctor_map, Iso.trans_inv, eqToIso.inv,
    Category.assoc] at h
  erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell,
    StrictDoubleFunctor.verticalGlobularFunctor_map_cell] at h
  exact (DoubleCategoryStruct.Cell.cast_heq ..).symm.trans
    ((heq_of_eq h).trans (DoubleCategoryStruct.Cell.cast_heq ..))

/-- If `β` has cell heterogeneously equal to the mate of a left-adjoint horizontal globular
morphism `α` along equal boundary paths, then their horizontal evaluations are heterogeneously
equal. -/
theorem horizontalEvaluation_map_heq_of_mates_map_cell_heq {a b : B}
    {p q : (leftAdjointDoubleCategory B).HorizontalGlobular a b}
    {p' q' : (rightAdjointDoubleCategory B).HorizontalGlobular a b}
    (hp : p.edge = p'.edge) (hq : q.edge = q'.edge)
    {α : p ⟶ q} {β : p' ⟶ q'}
    (h : (matesDoubleIso B).hom.map α.cell ≍ β.cell) :
    (horizontalEvaluation B a b).map β ≍
      (leftAdjointDoubleCategory.horizontalEvaluation B a b).map α := by
  cases p; cases q; cases p'; cases q'
  dsimp only at hp hq
  subst hp hq
  have hm : ((matesDoubleIso B).hom.horizontalGlobularFunctor a b).map α = β :=
    HorizontalGlobular.hom_ext (eq_of_heq h)
  refine heq_of_eq ?_
  rw [← hm]
  -- `(matesDoubleIso B).hom` fixes objects definitionally (`transportIso` is not reducible).
  erw [horizontalEvaluation_mates_map]

/-- Right-adjoint horizontal evaluation sends `repCompIso` of arbitrary paths to `Path.evalComp`,
derived from the left-adjoint theorem via mates. -/
theorem horizontalEvaluation_repCompIso_hom {a b c : B}
    (p : Path a b) (q : Path b c) :
    (horizontalEvaluation B a c).map
        ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom =
      eqToHom (horizontalRepresentation_rep B (p.comp q)) ≫
        (Path.evalComp p q).hom ≫
        eqToHom (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep B p).symm
          (horizontalRepresentation_rep B q).symm) := by
  have hev := horizontalEvaluation_map_heq_of_mates_map_cell_heq
    (congrArg Quiver.Hom.toPath (horizontalRepresentation_rep_eq (B := B) (p.comp q)))
    (congrArg Quiver.Hom.toPath (congrArg₂ (· ≫ ·)
      (horizontalRepresentation_rep_eq (B := B) p)
      (horizontalRepresentation_rep_eq (B := B) q)))
    (mates_map_horizontalRepCompIso_hom_heq p q)
  -- `repCompIso` endpoints live in singleton `toPath` objects of `HorizontalGlobular`.
  erw [leftAdjointDoubleCategory.horizontalEvaluation_repCompIso_hom] at hev
  apply eq_of_heq
  refine hev.trans ?_
  refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
  exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

/-- Isomorphism form of `rightAdjointDoubleCategory.horizontalEvaluation_repCompIso_hom`. -/
theorem horizontalEvaluation_repCompIso {a b c : B}
    (p : Path a b) (q : Path b c) :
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
    (p : Path a b) (q : Path b c) :
    (horizontalEvaluation B a c).map
        ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom =
      eqToHom (congrArg₂ (· ≫ ·)
          (horizontalRepresentation_rep B p)
          (horizontalRepresentation_rep B q)) ≫
        (Path.evalComp p q).inv ≫
        eqToHom (horizontalRepresentation_rep B (p.comp q)).symm := by
  have h := congrArg Iso.inv (horizontalEvaluation_repCompIso (B := B) p q)
  dsimp only [StrictDoubleCategory.singletonFunctor, inducedFunctor_obj] at h
  simpa only [Functor.mapIso_inv, CategoryTheory.inducedFunctor_map, Iso.trans_inv,
    eqToIso.inv, Category.assoc] using h

/-- The underlying cell of the forward horizontal `repCompIso` in `rightAdjointDoubleCategory`
is `Path.evalComp.hom` flanked by the evaluation equalities and horizontal globular unitors. -/
theorem horizontalRepCompIso_hom_cell {a b c : B}
    (p : Path a b) (q : Path b c) :
    ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell =
      (λ_ ((horizontalRepresentation B).rep (p.comp q))).hom ≫
        (eqToHom (horizontalRepresentation_rep B (p.comp q)) ≫
          (Path.evalComp p q).hom ≫
          eqToHom (congrArg₂ (· ≫ ·)
            (horizontalRepresentation_rep B p).symm
            (horizontalRepresentation_rep B q).symm)) ≫
        (ρ_ ((horizontalRepresentation B).rep p ≫
          (horizontalRepresentation B).rep q)).inv := by
  have h := horizontalGlobular_cell ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom
  -- Unfold singleton horizontal representatives (`Path.eval_toPath`) before rewriting evaluation.
  erw [horizontalEvaluation_repCompIso_hom] at h
  exact h

/-- The underlying cell of the inverse horizontal `repCompIso` in `rightAdjointDoubleCategory`
is `Path.evalComp.inv` flanked by the evaluation equalities and horizontal globular unitors. -/
theorem horizontalRepCompIso_inv_cell {a b c : B}
    (p : Path a b) (q : Path b c) :
    ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell =
      (λ_ ((horizontalRepresentation B).rep p ≫
          (horizontalRepresentation B).rep q)).hom ≫
        (eqToHom (congrArg₂ (· ≫ ·)
            (horizontalRepresentation_rep B p)
            (horizontalRepresentation_rep B q)) ≫
          (Path.evalComp p q).inv ≫
          eqToHom (horizontalRepresentation_rep B (p.comp q)).symm) ≫
        (ρ_ ((horizontalRepresentation B).rep (p.comp q))).inv := by
  have h := horizontalGlobular_cell ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom
  -- Unfold singleton horizontal representatives (`Path.eval_toPath`) before rewriting evaluation.
  erw [horizontalEvaluation_repCompIso_inv] at h
  exact h

/-- Right-adjoint vertical evaluation sends `repCompIso` of arbitrary adjunction paths to the
reversed opposite of `Path.evalAdjunctionComp`, derived from the left-adjoint theorem via mates. -/
theorem verticalEvaluation_repCompIso_hom {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).map
        ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≫
        (Path.evalAdjunctionComp p q).symm.op.hom ≫
        eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (congrArg₂ (CategoryStruct.comp (obj := Adj B))
            (verticalRepresentation_rep B p).symm
            (verticalRepresentation_rep B q).symm)) := by
  have hev := verticalEvaluation_map_heq_of_mates_map_cell_heq
    (congrArg (@Hom.toPath B (adjunctionQuiver B) a c)
      (verticalRepresentation_rep_eq (B := B) (@Path.comp B (adjunctionQuiver B) _ _ _ p q)))
    (congrArg (@Hom.toPath B (adjunctionQuiver B) a c)
      (congrArg₂ (verticalRepresentation B).mul
        (verticalRepresentation_rep_eq (B := B) p) (verticalRepresentation_rep_eq (B := B) q)))
    (mates_map_verticalRepCompIso_hom_heq p q)
  -- `repCompIso` endpoints live in singleton `toPath` objects of `VerticalGlobular`.
  erw [leftAdjointDoubleCategory.verticalEvaluation_repCompIso_hom] at hev
  apply eq_of_heq
  refine hev.trans ?_
  refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
  exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

/-- Isomorphism form of `rightAdjointDoubleCategory.verticalEvaluation_repCompIso_hom`. -/
theorem verticalEvaluation_repCompIso {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).mapIso
        (((rightAdjointDoubleCategory B).transpose.singletonFunctor a c).mapIso
          ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≪≫
        (Path.evalAdjunctionComp p q).symm.op ≪≫
        eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (congrArg₂ (CategoryStruct.comp (obj := Adj B))
            (verticalRepresentation_rep B p).symm
            (verticalRepresentation_rep B q).symm)) :=
  Iso.ext (verticalEvaluation_repCompIso_hom p q)

/-- Evaluating the inverse right-adjoint vertical `repCompIso` yields the opposite of
`Path.evalAdjunctionComp`. -/
theorem verticalEvaluation_repCompIso_inv {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (verticalEvaluation B a c).map
        ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (congrArg₂ (CategoryStruct.comp (obj := Adj B))
            (verticalRepresentation_rep B p)
            (verticalRepresentation_rep B q))) ≫
        (Path.evalAdjunctionComp p q).op.hom ≫
        eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q)).symm) := by
  have h := congrArg Iso.inv (verticalEvaluation_repCompIso (B := B) p q)
  dsimp only [StrictDoubleCategory.singletonFunctor, inducedFunctor_obj] at h
  simpa only [Functor.mapIso_inv, CategoryTheory.inducedFunctor_map, Iso.trans_inv,
    Iso.op_inv, Iso.op_hom, Iso.symm_hom, Iso.symm_inv, eqToIso.inv, Category.assoc] using h

/-- The underlying cell of the forward vertical `repCompIso` in `rightAdjointDoubleCategory`
is `(Adj.rIso (Path.evalAdjunctionComp p q)).hom` flanked by the right-adjoint evaluation
equalities and vertical globular unitors. -/
theorem verticalRepCompIso_hom_cell {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell =
      (ρ_ ((verticalRepresentation B).rep (@Path.comp B (adjunctionQuiver B) _ _ _ p q)).r).hom ≫
        (eqToHom (congrArg Adj.Hom.r
            (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≫
          (Adj.rIso (Path.evalAdjunctionComp p q)).hom ≫
          eqToHom (congrArg Adj.Hom.r
            (congrArg₂ (CategoryStruct.comp (obj := Adj B))
              (verticalRepresentation_rep B p)
              (verticalRepresentation_rep B q))).symm) ≫
        (λ_ (((((verticalRepresentation B).rep p : (⟨a⟩ : Adj B) ⟶ ⟨b⟩) ≫
          (verticalRepresentation B).rep q) : (⟨a⟩ : Adj B) ⟶ ⟨c⟩).r)).inv := by
  have h := verticalGlobular_cell ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom
  -- Unfold singleton vertical representatives and project `.unop.τr` from `verticalEvaluation`.
  erw [verticalEvaluation_repCompIso_hom, unop_comp, unop_comp, eqToHom_unop, eqToHom_unop,
    Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op, Adj.comp_τr, Adj.comp_τr,
    Adj.eqToHom_τr, Adj.eqToHom_τr, ← Adj.rIso_hom] at h
  exact h

/-- The underlying cell of the inverse vertical `repCompIso` in `rightAdjointDoubleCategory`
is `(Adj.rIso (Path.evalAdjunctionComp p q)).inv` flanked by the right-adjoint evaluation
equalities and vertical globular unitors. -/
theorem verticalRepCompIso_inv_cell {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom.cell =
      (ρ_ (((((verticalRepresentation B).rep p : (⟨a⟩ : Adj B) ⟶ ⟨b⟩) ≫
          (verticalRepresentation B).rep q) : (⟨a⟩ : Adj B) ⟶ ⟨c⟩).r)).hom ≫
        (eqToHom (congrArg Adj.Hom.r
            (congrArg₂ (CategoryStruct.comp (obj := Adj B))
              (verticalRepresentation_rep B p)
              (verticalRepresentation_rep B q))) ≫
          (Adj.rIso (Path.evalAdjunctionComp p q)).inv ≫
          eqToHom (congrArg Adj.Hom.r
            (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))).symm) ≫
        (λ_ ((verticalRepresentation B).rep
          (@Path.comp B (adjunctionQuiver B) _ _ _ p q)).r).inv := by
  have h := verticalGlobular_cell ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom
  -- Unfold singleton vertical representatives and project `.unop.τr` from `verticalEvaluation`.
  erw [verticalEvaluation_repCompIso_inv, unop_comp, unop_comp, eqToHom_unop, eqToHom_unop,
    Iso.op_hom, Quiver.Hom.unop_op, Adj.comp_τr, Adj.comp_τr,
    Adj.eqToHom_τr, Adj.eqToHom_τr, ← Adj.rIso_inv] at h
  exact h

/-- Taking mates commutes with the four-sided boundary reduction `reduceCellEquiv`, up to the
canonical equalities identifying the left- and right-adjoint representatives. -/
theorem mates_map_reduceCellEquiv_heq {a b c d : B}
    {p : Quiver.Path a b} {q : Quiver.Path c d}
    {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d}
    (α : (leftAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r α) ≍
      (representation B).reduceCellEquiv p q l r ((matesDoubleIso B).hom.map α) := by
  have hmap := (representedMatesDoubleIso B).hom.mapSquare_reduceCellEquiv α
  rw [ImplicitDoubleFunctor.mapSquare_def, representedMatesDoubleIso_hom_map] at hmap
  -- `representedMatesDoubleIso.hom` shares boundary maps with `matesDoubleIso.hom` (`rfl`).
  exact (heq_of_eq hmap).trans (DoubleCategoryStruct.Cell.cast_heq
    (D := (rightAdjointDoubleCategory B).toDoubleCategoryStruct) ..)

/-- Taking the inverse mate commutes with the four-sided boundary reduction `reduceCellEquiv`,
up to the canonical equalities identifying the left- and right-adjoint representatives. -/
theorem mates_inv_map_reduceCellEquiv_heq {a b c d : B}
    {p : Quiver.Path a b} {q : Quiver.Path c d}
    {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d}
    (β : (rightAdjointDoubleCategory B).Cell p q l r) :
    (matesDoubleIso B).inv.map ((representation B).reduceCellEquiv p q l r β) ≍
      (leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r
        ((matesDoubleIso B).inv.map β) := by
  have hmap := (representedMatesDoubleIso B).inv.mapSquare_reduceCellEquiv β
  rw [ImplicitDoubleFunctor.mapSquare_def] at hmap
  -- `representedMatesDoubleIso.inv` has the same boundary maps as `matesDoubleIso.inv`.
  exact (heq_of_eq hmap).trans (DoubleCategoryStruct.Cell.cast_heq
    (D := (leftAdjointDoubleCategory B).toDoubleCategoryStruct) ..)

/-- Taking mates commutes with the inverse four-sided boundary reduction `reduceCellEquiv.symm`
after transporting the reduced boundaries along the equalities of left and right representatives. -/
theorem mates_map_reduceCellEquiv_symm {a b c d : B}
    {p : Quiver.Path a b} {q : Quiver.Path c d}
    {l : @Path B (adjunctionQuiver B) a c} {r : @Path B (adjunctionQuiver B) b d}
    (α : (leftAdjointDoubleCategory B).Square
      ((leftAdjointDoubleCategory.horizontalRepresentation B).rep p)
      ((leftAdjointDoubleCategory.horizontalRepresentation B).rep q)
      ((leftAdjointDoubleCategory.verticalRepresentation B).rep l)
      ((leftAdjointDoubleCategory.verticalRepresentation B).rep r)) :
    (matesDoubleIso B).hom.map
        (((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r).symm α) =
      ((representation B).reduceCellEquiv p q l r).symm
        (((matesDoubleIso B).hom.map α).cast
          (congrArg Quiver.Hom.toPath (horizontalRepresentation_rep_eq p))
          (congrArg Quiver.Hom.toPath (horizontalRepresentation_rep_eq q))
          (congrArg (@Quiver.Hom.toPath B (adjunctionQuiver B) a c)
            (verticalRepresentation_rep_eq l))
          (congrArg (@Quiver.Hom.toPath B (adjunctionQuiver B) b d)
            (verticalRepresentation_rep_eq r))) := by
  apply ((representation B).reduceCellEquiv p q l r).injective
  rw [Equiv.apply_symm_apply]
  apply eq_of_heq
  refine (mates_map_reduceCellEquiv_heq
    (((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r).symm α)).symm.trans ?_
  have hα := Equiv.apply_symm_apply
    ((leftAdjointDoubleCategory.representation B).reduceCellEquiv p q l r) α
  -- Unfold `leftAdjointDoubleCategory.representation` fields in `hα` to match the goal.
  erw [hα]
  exact (DoubleCategoryStruct.Cell.cast_heq ..).symm

end rightAdjointDoubleCategory

end TauCeti.Bicategory
