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
import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Concatenation

/-!
# Evaluation and mates preservation of path concatenation comparisons

In `leftAdjointDoubleCategory B` and `rightAdjointDoubleCategory B` for an arbitrary (non-strict)
bicategory `B`, the horizontal and vertical concatenation comparisons `repCompIso` evaluate to the
ambient path comparisons `Quiver.Path.evalComp` and `Quiver.Path.evalAdjunctionComp` (reversed in
the 2-cell dual of `Adj B`), flanked by the canonical path-evaluation equalities.

Because the left- and right-adjoint representations choose propositionally equal generators on
every path, taking mates preserves the horizontal and vertical concatenation comparisons
`repCompIso` up to those canonical equalities of representatives (and hence heterogeneously on
cells); the right-adjoint evaluations are derived from the left-adjoint evaluations via mates.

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
theorem cellEquiv_horizontalRepresentation_repCompIso_hom {a b c : B}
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
theorem cellEquiv_horizontalRepresentation_repCompIso_inv {a b c : B}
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

private theorem evalAdjunctionComp_toPath_toPath {a b c : B}
    (f : Adj.Hom a b) (g : Adj.Hom b c) :
    Path.evalAdjunctionComp (@Hom.toPath B (adjunctionQuiver B) a b f)
      (@Hom.toPath B (adjunctionQuiver B) b c g) = Iso.refl _ :=
  Path.evalAdjunctionComp_cons_toPath (@Path.nil B (adjunctionQuiver B) a) f g

private theorem verticalEvaluation_repIso_hom_unop {a b : B}
    (l : @Path B (adjunctionQuiver B) a b) :
    ((verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).hom).unop =
      eqToHom (C := ((⟨a⟩ : Adj B) ⟶ ⟨b⟩)) (verticalRepresentation_rep B l) := by
  have h := congrArg Quiver.Hom.unop (verticalRepresentation_repIso_hom l)
  erw [eqToHom_unop] at h
  exact h

private theorem verticalEvaluation_repIso_inv_unop {a b : B}
    (l : @Path B (adjunctionQuiver B) a b) :
    ((verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).inv).unop =
      eqToHom (C := ((⟨a⟩ : Adj B) ⟶ ⟨b⟩)) (verticalRepresentation_rep B l).symm := by
  have h := congrArg Quiver.Hom.unop (verticalRepresentation_repIso_inv l)
  erw [eqToHom_unop] at h
  exact h

private theorem evalAdjunction_edgeComp_toPath {a b c : B}
    (f : Adj.Hom a b) (g : Adj.Hom b c) :
    (edgeComp (pathCategory B (adjunctionQuiver B))
      (@Hom.toPath B (adjunctionQuiver B) a b f)
      (@Hom.toPath B (adjunctionQuiver B) b c g)).evalAdjunction =
      (f : (⟨a⟩ : Adj B) ⟶ ⟨b⟩) ≫ g := rfl

private theorem verticalCellEquiv_eq_of_verticalEvaluation_eq {a b : B}
    {l r : @Path B (adjunctionQuiver B) a b}
    (σ : (⟨l⟩ : (leftAdjointDoubleCategory B).VerticalGlobular a b) ⟶ ⟨r⟩)
    {f₂ g₂ : (⟨a⟩ : Adj B) ⟶ ⟨b⟩}
    (hf : l.evalAdjunction = f₂) (hg : r.evalAdjunction = g₂)
    (φ : Opposite.op f₂ ⟶ Opposite.op g₂)
    (h : (verticalEvaluation B a b).map σ =
      eqToHom (congrArg Opposite.op hf) ≫ φ ≫ eqToHom (congrArg Opposite.op hg.symm)) :
    verticalCellEquiv l r σ.cell =
      eqToHom (congrArg Adj.Hom.l hg) ≫ φ.unop.τl ≫
        eqToHom (congrArg Adj.Hom.l hf.symm) := by
  subst hf hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  have h' := congrArg (fun τ ↦ τ.unop.τl) h
  erw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply] at h'
  exact h'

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
  rw [HorizontalRepresentation.repCompIso_hom_hom]
  dsimp only [StrictDoubleCategory.HorizontalGlobular.edge]
  rw [Functor.map_comp, Functor.map_comp, unop_comp, unop_comp,
    verticalEvaluation_hCompIso_hom]
  have hrep : ((verticalRepresentation B).rep p : (⟨a⟩ : Adj B) ⟶ ⟨b⟩) ≫
      (verticalRepresentation B).rep q = p.evalAdjunction ≫ q.evalAdjunction :=
    congrArg₂ (CategoryStruct.comp (obj := Adj B))
      (verticalRepresentation_rep B p) (verticalRepresentation_rep B q)
  have hrep_q : p.evalAdjunction ≫
      ((verticalRepresentation B).rep q : (⟨b⟩ : Adj B) ⟶ ⟨c⟩) =
      p.evalAdjunction ≫ q.evalAdjunction :=
    congrArg (fun y : (⟨b⟩ : Adj B) ⟶ ⟨c⟩ ↦ p.evalAdjunction ≫ y)
      (verticalRepresentation_rep B q)
  apply eq_of_heq
  refine (?_ : _ ≍ ((𝟙 (p.evalAdjunction ≫ q.evalAdjunction) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
      (Path.evalAdjunctionComp p q).inv) ≫
      𝟙 (@Path.comp B (adjunctionQuiver B) _ _ _ p q).evalAdjunction)).trans ?_
  · refine heq_comp hrep rfl
      (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))
      (heq_comp hrep ((evalAdjunction_edgeComp_toPath _ _).trans hrep) rfl ?_
        (heq_comp ((evalAdjunction_edgeComp_toPath _ _).trans hrep) hrep rfl ?_
          (heq_comp hrep hrep_q rfl ?_
            (heq_comp hrep_q rfl rfl ?_ HEq.rfl)))) ?_
    · exact (heq_of_eq (congrArg Quiver.Hom.unop
        (verticalRepresentation_mulIso_hom B ((verticalRepresentation B).rep p)
          ((verticalRepresentation B).rep q)))).trans
        (by erw [unop_id]; exact congr_arg_heq (fun x ↦ 𝟙 x) hrep)
    · have h := congrArg Iso.hom (evalAdjunctionComp_toPath_toPath
        ((verticalRepresentation B).rep p) ((verticalRepresentation B).rep q))
      rw [Iso.refl_hom] at h
      exact (heq_of_eq h).trans (congr_arg_heq (fun x ↦ 𝟙 x) hrep)
    · erw [verticalEvaluation_repIso_hom_unop, Bicategory.eqToHom_whiskerRight]
      exact (eqToHom_heq_id_cod _ _ _).trans (congr_arg_heq (fun x ↦ 𝟙 x) hrep_q)
    · erw [verticalEvaluation_repIso_hom_unop, Bicategory.whiskerLeft_eqToHom]
      exact eqToHom_heq_id_cod _ _ _
    · exact (heq_of_eq (verticalEvaluation_repIso_inv_unop _)).trans (eqToHom_heq_id_dom _ _ _)
  · simp only [Category.id_comp, Category.comp_id, Iso.op_hom, Iso.symm_hom]
    erw [unop_comp, unop_comp, eqToHom_unop, eqToHom_unop, Quiver.Hom.unop_op]
    simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff, HEq.rfl]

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
theorem verticalCellEquiv_verticalRepresentation_repCompIso_hom {a b c : B}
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
  exact verticalCellEquiv_eq_of_verticalEvaluation_eq
    ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom
    (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))
    (congrArg₂ (CategoryStruct.comp (obj := Adj B))
      (verticalRepresentation_rep B p) (verticalRepresentation_rep B q))
    (Path.evalAdjunctionComp p q).symm.op.hom
    (verticalEvaluation_repCompIso_hom p q) |>.trans (by
      simp only [Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op, ← Adj.lIso_inv]
      rfl)

/-- The reversed left component of the inverse vertical `repCompIso` cell is the forward
left-adjoint comparison `(Adj.lIso (Path.evalAdjunctionComp p q)).hom` flanked by the
left-adjoint evaluation equalities. -/
theorem verticalCellEquiv_verticalRepresentation_repCompIso_inv {a b c : B}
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
  exact verticalCellEquiv_eq_of_verticalEvaluation_eq
    ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom
    (congrArg₂ (CategoryStruct.comp (obj := Adj B))
      (verticalRepresentation_rep B p) (verticalRepresentation_rep B q))
    (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))
    (Path.evalAdjunctionComp p q).op.hom
    (verticalEvaluation_repCompIso_inv p q) |>.trans (by
      simp only [Iso.op_hom, Quiver.Hom.unop_op, ← Adj.lIso_hom]
      rfl)

end leftAdjointDoubleCategory

/-! ### Mates preservation of representation comparisons -/

namespace rightAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Taking mates sends the forward horizontal `repCompIso` cell of arbitrary paths to the
corresponding right-adjoint `repCompIso` cell, up to the equality of representatives. -/
theorem mates_map_horizontalRepresentation_repCompIso_hom_heq {a b c : B}
    (p : Path a b) (q : Path b c) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell ≍
      ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell :=
  (mates_preservesHorizontalRepresentation B).map_repCompIso_hom_heq p q

/-- Taking mates carries the horizontal concatenation comparison `repCompIso` in `L(B)` to
that in `R(B)` up to the canonical equalities of representing arrows. -/
theorem mates_horizontalGlobularFunctor_mapIso_repCompIso {a b c : B}
    (p : Path a b) (q : Path b c) :
    ((matesDoubleIso B).hom.horizontalGlobularFunctor a c).mapIso
        (((leftAdjointDoubleCategory B).singletonFunctor a c).mapIso
          ((leftAdjointDoubleCategory.horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩)) =
      eqToIso (congrArg (fun f : a ⟶ c ↦
          (⟨f.toPath⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a c))
          ((mates_preservesHorizontalRepresentation B).map_rep (p.comp q))) ≪≫
        ((rightAdjointDoubleCategory B).singletonFunctor a c).mapIso
          ((horizontalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩) ≪≫
        eqToIso (congrArg (fun f : a ⟶ c ↦
          (⟨f.toPath⟩ : (rightAdjointDoubleCategory B).HorizontalGlobular a c))
          (congrArg₂ (· ≫ ·)
            ((mates_preservesHorizontalRepresentation B).map_rep p).symm
            ((mates_preservesHorizontalRepresentation B).map_rep q).symm)) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  simp only [Functor.mapIso_hom, inducedFunctor_map, Iso.trans_hom, eqToIso.hom,
    HorizontalGlobular.eqToHom_comp_eqToHom_cell,
    StrictDoubleFunctor.horizontalGlobularFunctor_map_cell]
  exact eq_of_heq ((DoubleCategoryStruct.Cell.cast_heq ..).trans
    ((mates_map_horizontalRepresentation_repCompIso_hom_heq p q).trans
      (DoubleCategoryStruct.Cell.cast_heq ..).symm))

/-- Taking mates sends the inverse horizontal `repCompIso` cell of arbitrary paths to the
inverse right-adjoint `repCompIso` cell, up to the equality of representatives. -/
theorem mates_map_horizontalRepresentation_repCompIso_inv_heq {a b c : B}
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

/-- Taking mates sends the forward vertical `repCompIso` cell of arbitrary adjunction paths to
the corresponding right-adjoint `repCompIso` cell, up to the equality of representatives. -/
theorem mates_map_verticalRepresentation_repCompIso_hom_heq {a b c : B}
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory.verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell ≍
      ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom.cell :=
  (mates_preservesVerticalRepresentation B).map_repCompIso_hom_heq p q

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
          ((mates_preservesVerticalRepresentation B).map_rep
            (@Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≪≫
        ((rightAdjointDoubleCategory B).transpose.singletonFunctor a c).mapIso
          ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩) ≪≫
        eqToIso (congrArg (fun f : Adj.Hom a c ↦
          (⟨@Hom.toPath B (adjunctionQuiver B) a c f⟩ :
            (rightAdjointDoubleCategory B).VerticalGlobular a c))
          (congrArg₂ (verticalRepresentation B).mul
            ((mates_preservesVerticalRepresentation B).map_rep p).symm
            ((mates_preservesVerticalRepresentation B).map_rep q).symm)) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  simp only [Functor.mapIso_hom, inducedFunctor_map, Iso.trans_hom, eqToIso.hom]
  erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell,
    StrictDoubleFunctor.verticalGlobularFunctor_map_cell]
  exact eq_of_heq ((DoubleCategoryStruct.Cell.cast_heq ..).trans
    ((mates_map_verticalRepresentation_repCompIso_hom_heq p q).trans
      (DoubleCategoryStruct.Cell.cast_heq ..).symm))

/-- Taking mates sends the inverse vertical `repCompIso` cell of arbitrary adjunction paths
to the inverse right-adjoint `repCompIso` cell, up to the equality of representatives. -/
theorem mates_map_verticalRepresentation_repCompIso_inv_heq {a b c : B}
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

/-- Right-adjoint horizontal evaluation sends `repCompIso` of arbitrary paths to `Path.evalComp`. -/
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
    (congrArg Quiver.Hom.toPath
      ((mates_preservesHorizontalRepresentation B).map_rep (p.comp q)))
    (congrArg Quiver.Hom.toPath (congrArg₂ (· ≫ ·)
      ((mates_preservesHorizontalRepresentation B).map_rep p)
      ((mates_preservesHorizontalRepresentation B).map_rep q)))
    (mates_map_horizontalRepresentation_repCompIso_hom_heq p q)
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
theorem horizontalRepresentation_repCompIso_hom_cell {a b c : B}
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
theorem horizontalRepresentation_repCompIso_inv_cell {a b c : B}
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
reversed opposite of `Path.evalAdjunctionComp`. -/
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
      ((mates_preservesVerticalRepresentation B).map_rep
        (@Path.comp B (adjunctionQuiver B) _ _ _ p q)))
    (congrArg (@Hom.toPath B (adjunctionQuiver B) a c)
      (congrArg₂ (verticalRepresentation B).mul
        ((mates_preservesVerticalRepresentation B).map_rep p)
        ((mates_preservesVerticalRepresentation B).map_rep q)))
    (mates_map_verticalRepresentation_repCompIso_hom_heq p q)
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

private theorem verticalGlobular_cell_eq_of_verticalEvaluation_eq {a b : B}
    {l r : @Path B (adjunctionQuiver B) a b}
    (β : (⟨l⟩ : (rightAdjointDoubleCategory B).VerticalGlobular a b) ⟶ ⟨r⟩)
    {f₂ g₂ : (⟨a⟩ : Adj B) ⟶ ⟨b⟩}
    (hf : l.evalAdjunction = f₂) (hg : r.evalAdjunction = g₂)
    (φ : Opposite.op f₂ ⟶ Opposite.op g₂)
    (h : (verticalEvaluation B a b).map β =
      eqToHom (congrArg Opposite.op hf) ≫ φ ≫ eqToHom (congrArg Opposite.op hg.symm)) :
    β.cell =
      (ρ_ l.evalAdjunction.r).hom ≫
        (eqToHom (congrArg Adj.Hom.r hf) ≫ φ.unop.τr ≫
          eqToHom (congrArg Adj.Hom.r hg.symm)) ≫
        (λ_ r.evalAdjunction.r).inv := by
  subst hf hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact (verticalGlobular_cell β).trans
    (congrArg (fun τ ↦ (ρ_ l.evalAdjunction.r).hom ≫ τ.unop.τr ≫ (λ_ r.evalAdjunction.r).inv) h)

/-- The underlying cell of the forward vertical `repCompIso` in `rightAdjointDoubleCategory`
is `(Adj.rIso (Path.evalAdjunctionComp p q)).hom` flanked by the right-adjoint evaluation
equalities and vertical globular unitors. -/
theorem verticalRepresentation_repCompIso_hom_cell {a b c : B}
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
  have h := verticalGlobular_cell_eq_of_verticalEvaluation_eq
    ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom
    (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))
    (congrArg₂ (CategoryStruct.comp (obj := Adj B))
      (verticalRepresentation_rep B p) (verticalRepresentation_rep B q))
    (Path.evalAdjunctionComp p q).symm.op.hom
    (verticalEvaluation_repCompIso_hom p q)
  simp only [Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op, ← Adj.rIso_hom] at h
  exact h

/-- The underlying cell of the inverse vertical `repCompIso` in `rightAdjointDoubleCategory`
is `(Adj.rIso (Path.evalAdjunctionComp p q)).inv` flanked by the right-adjoint evaluation
equalities and vertical globular unitors. -/
theorem verticalRepresentation_repCompIso_inv_cell {a b c : B}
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
  have h := verticalGlobular_cell_eq_of_verticalEvaluation_eq
    ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom
    (congrArg₂ (CategoryStruct.comp (obj := Adj B))
      (verticalRepresentation_rep B p) (verticalRepresentation_rep B q))
    (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))
    (Path.evalAdjunctionComp p q).op.hom
    (verticalEvaluation_repCompIso_inv p q)
  simp only [Iso.op_hom, Quiver.Hom.unop_op, ← Adj.rIso_inv] at h
  exact h

end rightAdjointDoubleCategory

end TauCeti.Bicategory
