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
of conjugate pairs, conjugated by the specified-adjunction path comparisons.
These comparisons retain the units and counits and reverse the right components,
and supply both recursive representation cell formulas in `L(B)` and right-adjoint
vertical whiskering formulas in `R(B)`. Empty paths are allowed throughout.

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

/-- Under `cellEquiv`, the forward recursive vertical comparison cell is the equality
transport between evaluated left adjoints flanked by the horizontal unitors. -/
theorem cellEquiv_verticalRepresentation_repIso_hom
    (l : @Path B (adjunctionQuiver B) a b) :
    cellEquiv Path.nil Path.nil l
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).rep l))
        ((verticalRepresentation B).repIso l).hom.cell =
      (λ_ ((verticalRepresentation B).rep l).l).hom ≫
        eqToHom (congrArg Adj.Hom.l (verticalRepresentation_rep B l)) ≫
          (ρ_ l.evalAdjunction.l).inv :=
  cellEquiv_eq_of_verticalEvaluation_map_eqToHom
    ((verticalRepresentation B).repIso l).hom (verticalRepresentation_rep B l)
    (verticalRepresentation_repIso_hom l)

/-- Under `cellEquiv`, the inverse recursive vertical comparison cell is the reversed
equality transport between evaluated left adjoints flanked by the horizontal unitors. -/
theorem cellEquiv_verticalRepresentation_repIso_inv
    (l : @Path B (adjunctionQuiver B) a b) :
    cellEquiv Path.nil Path.nil
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).rep l)) l
        ((verticalRepresentation B).repIso l).inv.cell =
      (λ_ l.evalAdjunction.l).hom ≫
        eqToHom (congrArg Adj.Hom.l (verticalRepresentation_rep B l).symm) ≫
          (ρ_ ((verticalRepresentation B).rep l).l).inv :=
  cellEquiv_eq_of_verticalEvaluation_map_eqToHom
    ((verticalRepresentation B).repIso l).inv (verticalRepresentation_rep B l).symm
    (verticalRepresentation_repIso_inv l)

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
specified adjunction path comparisons at the source and target. -/
theorem verticalEvaluation_hWhiskerRight
    {l r : (rightAdjointDoubleCategory B).VerticalGlobular a b}
    (β : l ⟶ r) (p : (rightAdjointDoubleCategory B).VerticalGlobular b c) :
    ((verticalEvaluation B a c).map
        (((rightAdjointDoubleCategory B).transpose.hWhiskerRight p.edge).map β)).unop =
      (Path.evalAdjunctionComp r.edge p.edge).hom ≫
        ((verticalEvaluation B a b).map β).unop ▷ p.edge.evalAdjunction ≫
          (Path.evalAdjunctionComp l.edge p.edge).inv := by
  -- Whiskering is the composition bifunctor applied to `β` and an identity.
  have hid : ((verticalEvaluation B b c).map (𝟙 p)).unop = 𝟙 p.edge.evalAdjunction :=
    (congrArg Quiver.Hom.unop ((verticalEvaluation B b c).map_id p)).trans unop_id
  have h₁ : l.edge.evalAdjunction ◁ ((verticalEvaluation B b c).map (𝟙 p)).unop ≫
      (Path.evalAdjunctionComp l.edge p.edge).inv =
      (Path.evalAdjunctionComp l.edge p.edge).inv :=
    (congrArg (· ≫ _) ((congrArg (l.edge.evalAdjunction ◁ ·) hid).trans
      (whiskerLeft_id l.edge.evalAdjunction p.edge.evalAdjunction))).trans (Category.id_comp _)
  exact (verticalEvaluation_vComp β (𝟙 p)).trans
    (congrArg ((Path.evalAdjunctionComp r.edge p.edge).hom ≫
      ((verticalEvaluation B a b).map β).unop ▷ p.edge.evalAdjunction ≫ ·) h₁)

/-- Right-adjoint vertical globular evaluation preserves left whiskering, with the
specified adjunction path comparisons at the source and target. -/
theorem verticalEvaluation_hWhiskerLeft
    (p : (rightAdjointDoubleCategory B).VerticalGlobular a b)
    {l r : (rightAdjointDoubleCategory B).VerticalGlobular b c} (β : l ⟶ r) :
    ((verticalEvaluation B a c).map
        (((rightAdjointDoubleCategory B).transpose.hWhiskerLeft p.edge).map β)).unop =
      (Path.evalAdjunctionComp p.edge r.edge).hom ≫
        p.edge.evalAdjunction ◁ ((verticalEvaluation B b c).map β).unop ≫
          (Path.evalAdjunctionComp p.edge l.edge).inv := by
  -- Whiskering is the composition bifunctor applied to an identity and `β`.
  have hid : ((verticalEvaluation B a b).map (𝟙 p)).unop = 𝟙 p.edge.evalAdjunction :=
    (congrArg Quiver.Hom.unop ((verticalEvaluation B a b).map_id p)).trans unop_id
  have h₁ : ((verticalEvaluation B a b).map (𝟙 p)).unop ▷ r.edge.evalAdjunction ≫
      p.edge.evalAdjunction ◁ ((verticalEvaluation B b c).map β).unop ≫
        (Path.evalAdjunctionComp p.edge l.edge).inv =
      p.edge.evalAdjunction ◁ ((verticalEvaluation B b c).map β).unop ≫
        (Path.evalAdjunctionComp p.edge l.edge).inv :=
    (congrArg (· ≫ _) ((congrArg (· ▷ r.edge.evalAdjunction) hid).trans
      (id_whiskerRight p.edge.evalAdjunction r.edge.evalAdjunction))).trans (Category.id_comp _)
  exact (verticalEvaluation_vComp (𝟙 p) β).trans
    (congrArg ((Path.evalAdjunctionComp p.edge r.edge).hom ≫ ·) h₁)

/-- Evaluating right whiskering of a right-adjoint vertical globular cell between nonempty
adjunction paths by a singleton adjunction path simply whiskers the evaluated conjugate pair
on the right. -/
@[simp]
theorem verticalEvaluation_hWhiskerRight_toPath {a b c b' d : B}
    {l : @Path B (adjunctionQuiver B) a b} {g : Adj.Hom b c}
    {r : @Path B (adjunctionQuiver B) a b'} {h : Adj.Hom b' c}
    (β : (⟨@Path.cons B (adjunctionQuiver B) _ _ _ l g⟩ :
        (rightAdjointDoubleCategory B).VerticalGlobular a c) ⟶
      ⟨@Path.cons B (adjunctionQuiver B) _ _ _ r h⟩)
    (f : Adj.Hom c d) :
    ((verticalEvaluation B a d).map
        (((rightAdjointDoubleCategory B).transpose.hWhiskerRight
          (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f)).map β)).unop =
      ((verticalEvaluation B a c).map β).unop ▷ f := by
  have hβ := verticalEvaluation_hWhiskerRight β
    (⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f⟩ :
      (rightAdjointDoubleCategory B).VerticalGlobular c d)
  have hid₁ : (Path.evalAdjunctionComp (@Path.cons B (adjunctionQuiver B) _ _ _ r h)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f)).hom =
      𝟙 ((@Path.cons B (adjunctionQuiver B) _ _ _ r h).evalAdjunction ≫
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f).evalAdjunction) :=
    (congrArg Iso.hom (Path.evalAdjunctionComp_cons_toPath r h f)).trans (Iso.refl_hom _)
  have hid₂ : (Path.evalAdjunctionComp (@Path.cons B (adjunctionQuiver B) _ _ _ l g)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f)).inv =
      𝟙 ((@Path.cons B (adjunctionQuiver B) _ _ _ l g).evalAdjunction ≫
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f).evalAdjunction) :=
    (congrArg Iso.inv (Path.evalAdjunctionComp_cons_toPath l g f)).trans (Iso.refl_inv _)
  have h₁ := congrArg (fun σ ↦ σ ≫ ((verticalEvaluation B a c).map β).unop ▷
    (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f).evalAdjunction ≫
    (Path.evalAdjunctionComp (@Path.cons B (adjunctionQuiver B) _ _ _ l g)
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f)).inv) hid₁
  have h₂ := congrArg (fun σ ↦ 𝟙 _ ≫ ((verticalEvaluation B a c).map β).unop ▷
    (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f).evalAdjunction ≫ σ) hid₂
  exact hβ.trans (h₁.trans (h₂.trans ((Category.id_comp _).trans (Category.comp_id _))))

end TauCeti.Bicategory.rightAdjointDoubleCategory
