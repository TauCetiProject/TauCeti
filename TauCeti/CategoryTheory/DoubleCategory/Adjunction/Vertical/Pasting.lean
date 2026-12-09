/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Globular
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Pasting

/-!
# Pasting vertical globular adjunction squares

Vertical globular evaluation reverses the left components of adjunction maps.
Pasting along consecutive paths therefore evaluates to horizontal composition
of conjugate pairs, conjugated by the specified-adjunction path comparisons, and
the vertical concatenation comparisons `repCompIso` evaluate to the reversed
opposite of `Path.evalAdjunctionComp`.
These comparisons retain the units and counits and reverse the right components.
Empty paths are allowed throughout.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
* Mathlib's bicategory of specified adjunctions, by Joël Riou.
-/

public section

universe w v u

namespace TauCeti.Bicategory.leftAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b c : B}

/-- The horizontal identity square evaluates to the identity left component, even
when its vertical boundary is empty. -/
-- Use this formula explicitly: simp normalizes the dependent cell type before matching.
theorem verticalCellEquiv_hId (l : @Path B (adjunctionQuiver B) a b) :
    verticalCellEquiv l l ((leftAdjointDoubleCategory B).hId l) =
      𝟙 l.evalAdjunction.l := by
  rw [verticalCellEquiv_apply, cellEquiv_hId]
  simp

/-- Consecutive vertical globular squares paste as reversed left components, with
the comparisons of the fully specified evaluated adjunctions at both ends. -/
theorem verticalCellEquiv_vComp
    {l r : @Path B (adjunctionQuiver B) a b}
    {l' r' : @Path B (adjunctionQuiver B) b c}
    (α : (leftAdjointDoubleCategory B).Cell Path.nil Path.nil l r)
    (β : (leftAdjointDoubleCategory B).Cell Path.nil Path.nil l' r') :
    verticalCellEquiv (@Path.comp B (adjunctionQuiver B) _ _ _ l l')
        (@Path.comp B (adjunctionQuiver B) _ _ _ r r')
        ((leftAdjointDoubleCategory B).vComp α β) =
      (Adj.lIso (Path.evalAdjunctionComp r r')).hom ≫
        verticalCellEquiv l r α ▷ r'.evalAdjunction.l ≫
          l.evalAdjunction.l ◁ verticalCellEquiv l' r' β ≫
            (Adj.lIso (Path.evalAdjunctionComp l l')).inv := by
  rw [verticalCellEquiv_apply, cellEquiv_vComp,
    verticalCellEquiv_apply, verticalCellEquiv_apply]
  simp only [Path.eval_nil, leftAdjointSquare.hcomp]
  bicategory

/-- Evaluation preserves consecutive pasting as an equality of full conjugate pairs.
The left component points from the right boundary to the left boundary; the right
component and its conjugacy follow in Mathlib's bicategory of specified adjunctions. -/
theorem verticalEvaluation_vComp
    {l r : (leftAdjointDoubleCategory B).VerticalGlobular a b}
    {l' r' : (leftAdjointDoubleCategory B).VerticalGlobular b c}
    (α : l ⟶ r) (β : l' ⟶ r') :
    ((verticalEvaluation B a c).map
        ((leftAdjointDoubleCategory B).transpose.hCompFunctor.map (Prod.mkHom α β))).unop =
      (Path.evalAdjunctionComp r.edge r'.edge).hom ≫
        ((verticalEvaluation B a b).map α).unop ▷ r'.edge.evalAdjunction ≫
          l.edge.evalAdjunction ◁ ((verticalEvaluation B b c).map β).unop ≫
            (Path.evalAdjunctionComp l.edge l'.edge).inv := by
  apply Adj.hom₂_ext
  -- Evaluation objects are opaque functor applications; erw identifies their
  -- underlying specified adjunctions before projecting composition and whiskering.
  erw [verticalEvaluation_map_τl, Adj.comp_τl, Adj.comp_τl, Adj.comp_τl,
    Adj.whiskerRight_τl, Adj.whiskerLeft_τl, verticalEvaluation_map_τl,
    verticalEvaluation_map_τl]
  rw [VerticalGlobular.homEquiv_apply, VerticalGlobular.homEquiv_apply,
    VerticalGlobular.homEquiv_apply]
  -- Vertical globular morphisms are horizontal globular morphisms in the transpose.
  -- erw reduces that wrapper to expose hCompFunctor.map and then vertical pasting.
  erw [hCompFunctor_map_cell, DoubleCategoryStruct.transpose_hComp]
  exact verticalCellEquiv_vComp α.cell β.cell

/-- Evaluating right whiskering of a vertical globular cell between nonempty adjunction paths
by a singleton adjunction path simply whiskers the evaluated conjugate pair on the right. -/
@[simp]
theorem verticalEvaluation_hWhiskerRight_toPath {a b c b' d : B}
    {l : @Path B (adjunctionQuiver B) a b} {g : Adj.Hom b c}
    {r : @Path B (adjunctionQuiver B) a b'} {h : Adj.Hom b' c}
    (α : (⟨@Path.cons B (adjunctionQuiver B) _ _ _ l g⟩ :
        (leftAdjointDoubleCategory B).VerticalGlobular a c) ⟶
      ⟨@Path.cons B (adjunctionQuiver B) _ _ _ r h⟩)
    (f : Adj.Hom c d) :
    ((verticalEvaluation B a d).map
        (((leftAdjointDoubleCategory B).transpose.hWhiskerRight
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f)).map α)).unop =
      ((verticalEvaluation B a c).map α).unop ▷ f := by
  -- Vertical globular whiskering is the composition bifunctor evaluated at an identity.
  change ((verticalEvaluation B a d).map
    ((leftAdjointDoubleCategory B).transpose.hCompFunctor.map
      (Prod.mkHom α (𝟙 _)))).unop = _
  rw [verticalEvaluation_vComp]
  -- Singleton comparison maps and functor identities live in evaluated adjunction
  -- hom-categories; semireducible rewriting identifies those endpoint wrappers.
  erw [Path.evalAdjunctionComp_cons_toPath, Path.evalAdjunctionComp_cons_toPath,
    (verticalEvaluation B c d).map_id, unop_id]
  -- Normalize the comparison identities and singleton evaluation before category simp.
  change 𝟙 _ ≫ ((verticalEvaluation B a c).map α).unop ▷ f ≫ _ ◁ (𝟙 _) ≫ 𝟙 _ = _
  simp

/-- Evaluating the recursive vertical representation isomorphism yields the opposite
equality map identifying the evaluated adjunction with its representative. -/
@[simp]
theorem verticalRepresentation_repIso_hom
    (l : @Path B (adjunctionQuiver B) a b) :
    (verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).hom =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l).symm) := by
  induction l with
  | nil =>
    -- `VerticalGlobular` endpoints compute `edgeId` to `Path.nil`.
    erw [HorizontalRepresentation.repIso_nil, verticalRepresentation_unitIso_hom]
    rfl
  | cons l f ih =>
    cases l with
    | nil =>
      -- Singleton paths compute `Quiver.Hom.toPath` to `nil.cons f`.
      erw [HorizontalRepresentation.repIso_cons_nil, Iso.refl_hom,
        (verticalEvaluation B a _).map_id]
      rfl
    | cons l g =>
      -- erw unfolds the transposed globular endpoints in the evaluation functor.
      erw [HorizontalRepresentation.repIso_cons_cons, Iso.trans_hom, Functor.map_comp,
        verticalRepresentation_mulIso_hom, Category.comp_id]
      apply Quiver.Hom.unop_inj
      exact (verticalEvaluation_hWhiskerRight_toPath (r := @Path.nil B (adjunctionQuiver B) a)
        ((verticalRepresentation B).repIso
          (@Path.cons B (adjunctionQuiver B) _ _ _ l g)).hom f).trans
        (by
          -- Unop exposes the adjunction equality map and its right whiskering.
          erw [congrArg Quiver.Hom.unop ih, eqToHom_unop, eqToHom_unop,
            eqToHom_whiskerRight]
          rfl)

/-- Evaluating the inverse recursive vertical comparison gives the opposite equality map. -/
@[simp]
theorem verticalRepresentation_repIso_inv
    (l : @Path B (adjunctionQuiver B) a b) :
    (verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).inv =
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l)) := by
  have h : (verticalEvaluation B a b).mapIso ((verticalRepresentation B).repIso l) =
      eqToIso (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨b⟩) → _)
        (verticalRepresentation_rep B l).symm) :=
    Iso.ext (verticalRepresentation_repIso_hom l)
  exact congrArg Iso.inv h

/-- Under `verticalCellEquiv`, the forward recursive vertical comparison is the equality
transport on left adjoints. -/
theorem verticalCellEquiv_verticalRepresentation_repIso_hom
    (r : @Path B (adjunctionQuiver B) a b) :
    verticalCellEquiv r
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).rep r))
        ((verticalRepresentation B).repIso r).hom.cell =
      eqToHom (by
        rw [Path.evalAdjunction_toPath]
        exact congrArg Adj.Hom.l (verticalRepresentation_rep B r)) :=
  verticalCellEquiv_eq_eqToHom_of_verticalEvaluation_map_eq B _
    (by simpa only [Path.evalAdjunction_toPath] using verticalRepresentation_rep B r)
    (verticalRepresentation_repIso_hom r)

/-- Under `verticalCellEquiv`, the inverse recursive vertical comparison is the opposite
equality transport on left adjoints. -/
theorem verticalCellEquiv_verticalRepresentation_repIso_inv
    (l : @Path B (adjunctionQuiver B) a b) :
    verticalCellEquiv
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).rep l)) l
        ((verticalRepresentation B).repIso l).inv.cell =
      eqToHom (by
        rw [Path.evalAdjunction_toPath]
        exact congrArg Adj.Hom.l (verticalRepresentation_rep B l).symm) :=
  verticalCellEquiv_eq_eqToHom_of_verticalEvaluation_map_eq B _
    (by simpa only [Path.evalAdjunction_toPath] using (verticalRepresentation_rep B l).symm)
    (verticalRepresentation_repIso_inv l)

/-- Under `cellEquiv`, the forward recursive vertical comparison is the equality transport on
left adjoints flanked by horizontal unitors. -/
theorem cellEquiv_verticalRepresentation_repIso_hom
    (r : @Path B (adjunctionQuiver B) a b) :
    cellEquiv Path.nil Path.nil r
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).rep r))
        ((verticalRepresentation B).repIso r).hom.cell =
      (λ_ ((verticalRepresentation B).rep r).l).hom ≫
        eqToHom (congrArg Adj.Hom.l (verticalRepresentation_rep B r)) ≫
        (ρ_ r.evalAdjunction.l).inv := by
  have h := cellEquiv_verticalGlobular ((verticalRepresentation B).repIso r).hom
  -- `verticalEvaluation` has a semireducible object map, so `erw` aligns the endpoints.
  erw [verticalRepresentation_repIso_hom, eqToHom_unop, Adj.eqToHom_τl] at h
  exact h

/-- Under `cellEquiv`, the inverse recursive vertical comparison is the opposite equality
transport on left adjoints flanked by horizontal unitors. -/
theorem cellEquiv_verticalRepresentation_repIso_inv
    (l : @Path B (adjunctionQuiver B) a b) :
    cellEquiv Path.nil Path.nil
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).rep l)) l
        ((verticalRepresentation B).repIso l).inv.cell =
      (λ_ l.evalAdjunction.l).hom ≫
        eqToHom (congrArg Adj.Hom.l (verticalRepresentation_rep B l).symm) ≫
        (ρ_ ((verticalRepresentation B).rep l).l).inv := by
  have h := cellEquiv_verticalGlobular ((verticalRepresentation B).repIso l).inv
  -- `verticalEvaluation` has a semireducible object map, so `erw` aligns the endpoints.
  erw [verticalRepresentation_repIso_inv, eqToHom_unop, Adj.eqToHom_τl] at h
  exact h

/-- Vertical globular evaluation preserves right whiskering, with the specified
adjunction path comparisons at the source and target. -/
theorem verticalEvaluation_hWhiskerRight
    {l r : (leftAdjointDoubleCategory B).VerticalGlobular a b}
    (α : l ⟶ r) (p : (leftAdjointDoubleCategory B).VerticalGlobular b c) :
    ((verticalEvaluation B a c).map
        (((leftAdjointDoubleCategory B).transpose.hWhiskerRight p.edge).map α)).unop =
      (Path.evalAdjunctionComp r.edge p.edge).hom ≫
        ((verticalEvaluation B a b).map α).unop ▷ p.edge.evalAdjunction ≫
          (Path.evalAdjunctionComp l.edge p.edge).inv := by
  -- Whiskering is the composition bifunctor applied to α and an identity.
  have h := verticalEvaluation_vComp α (𝟙 p)
  erw [(verticalEvaluation B b c).map_id, unop_id, whiskerLeft_id, Category.id_comp] at h
  exact h

/-- Vertical globular evaluation preserves left whiskering, with the specified
adjunction path comparisons at the source and target. -/
theorem verticalEvaluation_hWhiskerLeft
    (p : (leftAdjointDoubleCategory B).VerticalGlobular a b)
    {l r : (leftAdjointDoubleCategory B).VerticalGlobular b c} (α : l ⟶ r) :
    ((verticalEvaluation B a c).map
        (((leftAdjointDoubleCategory B).transpose.hWhiskerLeft p.edge).map α)).unop =
      (Path.evalAdjunctionComp p.edge r.edge).hom ≫
        p.edge.evalAdjunction ◁ ((verticalEvaluation B b c).map α).unop ≫
          (Path.evalAdjunctionComp p.edge l.edge).inv := by
  -- Whiskering is the composition bifunctor applied to an identity and α.
  have h := verticalEvaluation_vComp (𝟙 p) α
  erw [(verticalEvaluation B a b).map_id, unop_id, id_whiskerRight, Category.id_comp] at h
  exact h

private theorem verticalEvaluation_hCompIso_hom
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

private theorem verticalEvaluation_repIso_hom_unop
    (l : @Path B (adjunctionQuiver B) a b) :
    ((verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).hom).unop =
      eqToHom (C := ((⟨a⟩ : Adj B) ⟶ ⟨b⟩)) (verticalRepresentation_rep B l) := by
  have h := congrArg Quiver.Hom.unop (verticalRepresentation_repIso_hom l)
  erw [eqToHom_unop] at h
  exact h

private theorem verticalEvaluation_repIso_inv_unop
    (l : @Path B (adjunctionQuiver B) a b) :
    ((verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).inv).unop =
      eqToHom (C := ((⟨a⟩ : Adj B) ⟶ ⟨b⟩)) (verticalRepresentation_rep B l).symm := by
  have h := congrArg Quiver.Hom.unop (verticalRepresentation_repIso_inv l)
  erw [eqToHom_unop] at h
  exact h

private theorem verticalCellEquiv_eq_of_verticalEvaluation_eq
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
theorem verticalEvaluation_repCompIso_hom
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
      (heq_comp hrep ((Path.evalAdjunction_toPath_comp_toPath _ _).trans hrep) rfl ?_
        (heq_comp ((Path.evalAdjunction_toPath_comp_toPath _ _).trans hrep) hrep rfl ?_
          (heq_comp hrep hrep_q rfl ?_
            (heq_comp hrep_q rfl rfl ?_ HEq.rfl)))) ?_
    · exact (heq_of_eq (congrArg Quiver.Hom.unop
        (verticalRepresentation_mulIso_hom B ((verticalRepresentation B).rep p)
          ((verticalRepresentation B).rep q)))).trans
        (by erw [unop_id]; exact congr_arg_heq (fun x ↦ 𝟙 x) hrep)
    · have h := congrArg Iso.hom (Path.evalAdjunctionComp_toPath_toPath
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
theorem verticalEvaluation_repCompIso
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
theorem verticalEvaluation_repCompIso_inv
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
theorem verticalCellEquiv_verticalRepresentation_repCompIso_hom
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
theorem verticalCellEquiv_verticalRepresentation_repCompIso_inv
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

end TauCeti.Bicategory.leftAdjointDoubleCategory

namespace TauCeti.Bicategory.rightAdjointDoubleCategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b c : B}

/-- The horizontal identity square evaluates to the identity right component. -/
-- Use this formula explicitly: simp normalizes the dependent cell type before matching.
theorem verticalCellEquiv_hId (l : @Path B (adjunctionQuiver B) a b) :
    verticalCellEquiv l l ((rightAdjointDoubleCategory B).hId l) =
      𝟙 l.evalAdjunction.r := by
  rw [verticalCellEquiv_apply, hId]
  simp

/-- Right components paste in reverse path order. The end comparisons are the right
components of isomorphisms of fully specified adjunctions. -/
theorem verticalCellEquiv_vComp
    {l r : @Path B (adjunctionQuiver B) a b}
    {l' r' : @Path B (adjunctionQuiver B) b c}
    (α : (rightAdjointDoubleCategory B).Cell Path.nil Path.nil l r)
    (β : (rightAdjointDoubleCategory B).Cell Path.nil Path.nil l' r') :
    verticalCellEquiv (@Path.comp B (adjunctionQuiver B) _ _ _ l l')
        (@Path.comp B (adjunctionQuiver B) _ _ _ r r')
        ((rightAdjointDoubleCategory B).vComp α β) =
      (Adj.rIso (Path.evalAdjunctionComp l l')).hom ≫
        l'.evalAdjunction.r ◁ verticalCellEquiv l r α ≫
          verticalCellEquiv l' r' β ▷ r.evalAdjunction.r ≫
            (Adj.rIso (Path.evalAdjunctionComp r r')).inv := by
  rw [verticalCellEquiv_apply, vComp_def,
    verticalCellEquiv_apply, verticalCellEquiv_apply]
  simp only [Path.eval_nil, rightAdjointSquare.hcomp]
  -- The cell carrier is opaque across modules; expose its ambient 2-cell type
  -- so bicategory coherence can recognize the two nonstructural morphisms.
  change l.evalAdjunction.r ≫ 𝟙 a ⟶ 𝟙 b ≫ r.evalAdjunction.r at α
  change l'.evalAdjunction.r ≫ 𝟙 b ⟶ 𝟙 c ≫ r'.evalAdjunction.r at β
  bicategory

/-- Right-adjoint globular evaluation preserves consecutive pasting as the same
horizontal composite of conjugate pairs as left-adjoint evaluation. -/
theorem verticalEvaluation_vComp
    {l r : (rightAdjointDoubleCategory B).VerticalGlobular a b}
    {l' r' : (rightAdjointDoubleCategory B).VerticalGlobular b c}
    (α : l ⟶ r) (β : l' ⟶ r') :
    ((verticalEvaluation B a c).map
        ((rightAdjointDoubleCategory B).transpose.hCompFunctor.map (Prod.mkHom α β))).unop =
      (Path.evalAdjunctionComp r.edge r'.edge).hom ≫
        ((verticalEvaluation B a b).map α).unop ▷ r'.edge.evalAdjunction ≫
          l.edge.evalAdjunction ◁ ((verticalEvaluation B b c).map β).unop ≫
            (Path.evalAdjunctionComp l.edge l'.edge).inv := by
  apply Adj.hom₂_ext
  apply (conjugateEquiv _ _).injective
  -- Evaluation objects are opaque functor applications; erw identifies their
  -- underlying specified adjunctions before projecting composition and whiskering.
  erw [Adj.Hom₂.conjugateEquiv_τl, Adj.Hom₂.conjugateEquiv_τl]
  erw [verticalEvaluation_map_τr, Adj.comp_τr, Adj.comp_τr, Adj.comp_τr,
    Adj.whiskerRight_τr, Adj.whiskerLeft_τr, verticalEvaluation_map_τr,
    verticalEvaluation_map_τr]
  -- Reduce the vertical-globular transpose wrapper to expose the pasted cell.
  erw [hCompFunctor_map_cell, DoubleCategoryStruct.transpose_hComp]
  erw [verticalCellEquiv_vComp]
  simp only [Adj.rIso_hom, Adj.rIso_inv]
  erw [Category.assoc, Category.assoc, whisker_exchange_assoc]
  -- The transpose cell carrier and Prod.mkHom projections reduce definitionally
  -- to the original right-adjoint squares α.cell and β.cell.
  rfl

/-- Right-adjoint vertical globular evaluation preserves right whiskering, with the
specified-adjunction path comparisons at both ends. -/
theorem verticalEvaluation_hWhiskerRight
    {l r : (rightAdjointDoubleCategory B).VerticalGlobular a b}
    (β : l ⟶ r) (p : (rightAdjointDoubleCategory B).VerticalGlobular b c) :
    ((verticalEvaluation B a c).map
        (((rightAdjointDoubleCategory B).transpose.hWhiskerRight p.edge).map β)).unop =
      (Path.evalAdjunctionComp r.edge p.edge).hom ≫
        ((verticalEvaluation B a b).map β).unop ▷ p.edge.evalAdjunction ≫
          (Path.evalAdjunctionComp l.edge p.edge).inv := by
  -- Whiskering is the composition bifunctor applied to `β` and an identity.
  have h := verticalEvaluation_vComp β (𝟙 p)
  erw [(verticalEvaluation B b c).map_id, unop_id, whiskerLeft_id, Category.id_comp] at h
  exact h

/-- Right-adjoint vertical globular evaluation preserves left whiskering, with the
specified-adjunction path comparisons at both ends. -/
theorem verticalEvaluation_hWhiskerLeft
    (p : (rightAdjointDoubleCategory B).VerticalGlobular a b)
    {l r : (rightAdjointDoubleCategory B).VerticalGlobular b c} (β : l ⟶ r) :
    ((verticalEvaluation B a c).map
        (((rightAdjointDoubleCategory B).transpose.hWhiskerLeft p.edge).map β)).unop =
      (Path.evalAdjunctionComp p.edge r.edge).hom ≫
        p.edge.evalAdjunction ◁ ((verticalEvaluation B b c).map β).unop ≫
          (Path.evalAdjunctionComp p.edge l.edge).inv := by
  -- Whiskering is the composition bifunctor applied to an identity and `β`.
  have h := verticalEvaluation_vComp (𝟙 p) β
  erw [(verticalEvaluation B a b).map_id, unop_id, id_whiskerRight, Category.id_comp] at h
  exact h

end TauCeti.Bicategory.rightAdjointDoubleCategory
