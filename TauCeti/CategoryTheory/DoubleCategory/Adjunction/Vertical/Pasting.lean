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
  have hlhs :
      (((verticalEvaluation B a c).map
          ((leftAdjointDoubleCategory B).transpose.hCompFunctor.map (Prod.mkHom α β))).unop).τl =
        verticalCellEquiv
          (@Path.comp B (adjunctionQuiver B) _ _ _ l.edge l'.edge)
          (@Path.comp B (adjunctionQuiver B) _ _ _ r.edge r'.edge)
          ((leftAdjointDoubleCategory B).vComp α.cell β.cell) := by
    rw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply]
    have hcell :
        ((leftAdjointDoubleCategory B).transpose.hCompFunctor.map (Prod.mkHom α β)).cell =
          (leftAdjointDoubleCategory B).vComp α.cell β.cell :=
      (hCompFunctor_map_cell (D := (leftAdjointDoubleCategory B).transpose)
        (Prod.mkHom α β)).trans
        (DoubleCategoryStruct.transpose_hComp
          (leftAdjointDoubleCategory B).toDoubleCategoryStruct α.cell β.cell)
    exact congrArg (verticalCellEquiv _ _) hcell
  refine hlhs.trans ((verticalCellEquiv_vComp α.cell β.cell).trans ?_)
  dsimp only [Adj.comp_τl, Adj.whiskerRight_τl, Adj.whiskerLeft_τl]
  simp only [Adj.lIso_hom, Adj.lIso_inv]
  have hα : verticalCellEquiv l.edge r.edge α.cell = ((verticalEvaluation B a b).map α).unop.τl :=
    (congrArg (verticalCellEquiv l.edge r.edge) (VerticalGlobular.homEquiv_apply α).symm).trans
      (verticalEvaluation_map_τl B α).symm
  have hβ : verticalCellEquiv l'.edge r'.edge β.cell = ((verticalEvaluation B b c).map β).unop.τl :=
    (congrArg (verticalCellEquiv l'.edge r'.edge) (VerticalGlobular.homEquiv_apply β).symm).trans
      (verticalEvaluation_map_τl B β).symm
  rw [hα, hβ]
  rfl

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
  have hw :
      ((leftAdjointDoubleCategory B).transpose.hWhiskerRight p.edge).map α =
        (leftAdjointDoubleCategory B).transpose.hCompFunctor.map (Prod.mkHom α (𝟙 p)) :=
    HorizontalGlobular.hom_ext
      ((hWhiskerRight_map_cell (D := (leftAdjointDoubleCategory B).transpose) p.edge α).trans
        (hCompFunctor_map_cell (D := (leftAdjointDoubleCategory B).transpose)
          (Prod.mkHom α (𝟙 p))).symm)
  refine (congrArg (fun φ ↦ ((verticalEvaluation B a c).map φ).unop) hw).trans
    ((verticalEvaluation_vComp α (𝟙 p)).trans ?_)
  have hid : ((verticalEvaluation B b c).map (𝟙 p)).unop = 𝟙 p.edge.evalAdjunction :=
    (congrArg Quiver.Hom.unop ((verticalEvaluation B b c).map_id p)).trans unop_id
  refine (congrArg (fun ψ ↦ (Path.evalAdjunctionComp r.edge p.edge).hom ≫
      ((verticalEvaluation B a b).map α).unop ▷ p.edge.evalAdjunction ≫
      l.edge.evalAdjunction ◁ ψ ≫ (Path.evalAdjunctionComp l.edge p.edge).inv) hid).trans ?_
  rw [whiskerLeft_id]
  exact congrArg (fun ψ ↦ (Path.evalAdjunctionComp r.edge p.edge).hom ≫
      ((verticalEvaluation B a b).map α).unop ▷ p.edge.evalAdjunction ≫ ψ)
    (Category.id_comp _)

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
  have hw :
      ((leftAdjointDoubleCategory B).transpose.hWhiskerLeft p.edge).map α =
        (leftAdjointDoubleCategory B).transpose.hCompFunctor.map (Prod.mkHom (𝟙 p) α) :=
    HorizontalGlobular.hom_ext
      ((hWhiskerLeft_map_cell (D := (leftAdjointDoubleCategory B).transpose) p.edge α).trans
        (hCompFunctor_map_cell (D := (leftAdjointDoubleCategory B).transpose)
          (Prod.mkHom (𝟙 p) α)).symm)
  refine (congrArg (fun φ ↦ ((verticalEvaluation B a c).map φ).unop) hw).trans
    ((verticalEvaluation_vComp (𝟙 p) α).trans ?_)
  have hid : ((verticalEvaluation B a b).map (𝟙 p)).unop = 𝟙 p.edge.evalAdjunction :=
    (congrArg Quiver.Hom.unop ((verticalEvaluation B a b).map_id p)).trans unop_id
  refine (congrArg (fun ψ ↦ (Path.evalAdjunctionComp p.edge r.edge).hom ≫
      ψ ▷ r.edge.evalAdjunction ≫
      p.edge.evalAdjunction ◁ ((verticalEvaluation B b c).map α).unop ≫
      (Path.evalAdjunctionComp p.edge l.edge).inv) hid).trans ?_
  rw [id_whiskerRight]
  exact congrArg (fun ψ ↦ (Path.evalAdjunctionComp p.edge r.edge).hom ≫ ψ) (Category.id_comp _)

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
  let pf : (leftAdjointDoubleCategory B).VerticalGlobular c d :=
    ⟨@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f⟩
  have hw := verticalEvaluation_hWhiskerRight α pf
  have h1 : (Path.evalAdjunctionComp
      (@Path.cons B (adjunctionQuiver B) _ _ _ r h) pf.edge).hom = 𝟙 _ :=
    (congrArg Iso.hom (Path.evalAdjunctionComp_cons_toPath r h f)).trans (Iso.refl_hom _)
  have h2 : (Path.evalAdjunctionComp
      (@Path.cons B (adjunctionQuiver B) _ _ _ l g) pf.edge).inv = 𝟙 _ :=
    (congrArg Iso.inv (Path.evalAdjunctionComp_cons_toPath l g f)).trans (Iso.refl_inv _)
  refine hw.trans ?_
  rw [h1, h2]
  exact (Category.id_comp _).trans (Category.comp_id _)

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
    have hunit := verticalRepresentation_unitIso_hom (B := B) a
    refine (congrArg (fun φ ↦ (verticalEvaluation B a a).map φ.hom)
      (HorizontalRepresentation.repIso_nil (verticalRepresentation B) a)).trans ?_
    exact hunit.trans (eqToHom_refl _ _).symm
  | cons l f ih =>
    cases l with
    | nil =>
      refine (congrArg (fun φ ↦ (verticalEvaluation B a _).map φ.hom)
        (HorizontalRepresentation.repIso_cons_nil (verticalRepresentation B) f)).trans ?_
      exact ((verticalEvaluation B a _).map_id _).trans (eqToHom_refl _ _).symm
    | cons l g =>
      have hstep := congrArg (fun φ ↦ (verticalEvaluation B a _).map φ.hom)
        (HorizontalRepresentation.repIso_cons_cons (verticalRepresentation B) l g f)
      refine hstep.trans ?_
      let fp : @Path B (adjunctionQuiver B) _ _ :=
        @Quiver.Hom.toPath B (adjunctionQuiver B) _ _ f
      let lg : @Path B (adjunctionQuiver B) _ _ :=
        @Path.cons B (adjunctionQuiver B) _ _ _ l g
      have hcomp :
          (verticalEvaluation B a _).map
            (((leftAdjointDoubleCategory B).transpose.hWhiskerRight fp).mapIso
              ((verticalRepresentation B).repIso lg) ≪≫
              (verticalRepresentation B).mulIso ((verticalRepresentation B).rep lg) f).hom =
          (verticalEvaluation B a _).map
            (((leftAdjointDoubleCategory B).transpose.hWhiskerRight fp).map
              ((verticalRepresentation B).repIso lg).hom) ≫
            (verticalEvaluation B a _).map
              ((verticalRepresentation B).mulIso ((verticalRepresentation B).rep lg) f).hom :=
        (verticalEvaluation B a _).map_comp _ _
      refine hcomp.trans ?_
      refine (congrArg₂ CategoryStruct.comp rfl
        (verticalRepresentation_mulIso_hom B ((verticalRepresentation B).rep lg) f)).trans ?_
      refine (Category.comp_id _).trans ?_
      apply Quiver.Hom.unop_inj
      refine (verticalEvaluation_hWhiskerRight_toPath
        (r := @Path.nil B (adjunctionQuiver B) a)
        ((verticalRepresentation B).repIso lg).hom f).trans ?_
      refine (congrArg (fun φ ↦ φ.unop ▷ f) ih).trans ?_
      exact (congrArg (fun φ ↦ φ ▷ f)
        (eqToHom_unop (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ _) → _)
          (verticalRepresentation_rep B lg).symm))).trans
        ((Bicategory.eqToHom_whiskerRight
          (congrArg (fun x : (⟨a⟩ : Adj B) ⟶ _ ↦ x)
            (verticalRepresentation_rep B lg)) f).trans
          (eqToHom_unop _).symm)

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
  exact (cellEquiv_verticalGlobular ((verticalRepresentation B).repIso r).hom).trans
    (congrArg (fun σ ↦ (λ_ _).hom ≫ σ ≫ (ρ_ _).inv)
      ((congrArg (fun τ ↦ τ.unop.τl) (verticalRepresentation_repIso_hom r)).trans
        ((congrArg Adj.Hom₂.τl (eqToHom_unop _)).trans (Adj.eqToHom_τl _))))

/-- Under `cellEquiv`, the inverse recursive vertical comparison is the opposite equality
transport on left adjoints flanked by horizontal unitors. -/
theorem cellEquiv_verticalRepresentation_repIso_inv
    (l : @Path B (adjunctionQuiver B) a b) :
    cellEquiv Path.nil Path.nil
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ ((verticalRepresentation B).rep l)) l
        ((verticalRepresentation B).repIso l).inv.cell =
      (λ_ l.evalAdjunction.l).hom ≫
        eqToHom (congrArg Adj.Hom.l (verticalRepresentation_rep B l).symm) ≫
        (ρ_ ((verticalRepresentation B).rep l).l).inv :=
  (cellEquiv_verticalGlobular ((verticalRepresentation B).repIso l).inv).trans
    (congrArg (fun σ ↦ (λ_ _).hom ≫ σ ≫ (ρ_ _).inv)
      ((congrArg (fun τ ↦ τ.unop.τl) (verticalRepresentation_repIso_inv l)).trans
        ((congrArg Adj.Hom₂.τl (eqToHom_unop _)).trans (Adj.eqToHom_τl _))))

private theorem verticalEvaluation_repIso_hom_unop
    (l : @Path B (adjunctionQuiver B) a b) :
    ((verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).hom).unop =
      eqToHom (C := ((⟨a⟩ : Adj B) ⟶ ⟨b⟩)) (verticalRepresentation_rep B l) :=
  (congrArg Quiver.Hom.unop (verticalRepresentation_repIso_hom l)).trans (eqToHom_unop _)

private theorem verticalEvaluation_repIso_inv_unop
    (l : @Path B (adjunctionQuiver B) a b) :
    ((verticalEvaluation B a b).map ((verticalRepresentation B).repIso l).inv).unop =
      eqToHom (C := ((⟨a⟩ : Adj B) ⟶ ⟨b⟩)) (verticalRepresentation_rep B l).symm :=
  (congrArg Quiver.Hom.unop (verticalRepresentation_repIso_inv l)).trans (eqToHom_unop _)

private theorem verticalEvaluation_hCompIso_repIso_hom
    (p : @Path B (adjunctionQuiver B) a b) (q : @Path B (adjunctionQuiver B) b c) :
    ((verticalEvaluation B a c).map
        ((leftAdjointDoubleCategory B).transpose.hCompIso
          ((verticalRepresentation B).repIso p)
          ((verticalRepresentation B).repIso q)).hom).unop =
      eqToHom (C := ((⟨a⟩ : Adj B) ⟶ ⟨c⟩))
        (congrArg₂ (CategoryStruct.comp (obj := Adj B))
          (verticalRepresentation_rep B p) (verticalRepresentation_rep B q)) ≫
        (Path.evalAdjunctionComp p q).inv := by
  set fp : (⟨a⟩ : Adj B) ⟶ ⟨b⟩ := (verticalRepresentation B).rep p
  set fq : (⟨b⟩ : Adj B) ⟶ ⟨c⟩ := (verticalRepresentation B).rep q
  have hcomp : (Path.evalAdjunctionComp
      (@Hom.toPath B (adjunctionQuiver B) a b fp)
      (@Hom.toPath B (adjunctionQuiver B) b c fq)).hom = 𝟙 (fp ≫ fq) :=
    congrArg Iso.hom (Path.evalAdjunctionComp_toPath_toPath fp fq)
  have hvComp :
      ((verticalEvaluation B a c).map
          ((leftAdjointDoubleCategory B).transpose.hCompIso
            ((verticalRepresentation B).repIso p)
            ((verticalRepresentation B).repIso q)).hom).unop =
        (Path.evalAdjunctionComp
            (@Hom.toPath B (adjunctionQuiver B) a b fp)
            (@Hom.toPath B (adjunctionQuiver B) b c fq)).hom ≫
          ((verticalEvaluation B a b).map ((verticalRepresentation B).repIso p).hom).unop ▷
              (@Hom.toPath B (adjunctionQuiver B) b c fq).evalAdjunction ≫
            p.evalAdjunction ◁
              ((verticalEvaluation B b c).map ((verticalRepresentation B).repIso q).hom).unop ≫
              (Path.evalAdjunctionComp p q).inv := by
    rw [StrictDoubleCategory.hCompIso_def, Functor.mapIso_hom]
    exact verticalEvaluation_vComp
      ((verticalRepresentation B).repIso p).hom
      ((verticalRepresentation B).repIso q).hom
  refine hvComp.trans ?_
  calc
    _ = 𝟙 (fp ≫ fq) ≫
          eqToHom (C := ((⟨a⟩ : Adj B) ⟶ ⟨b⟩)) (verticalRepresentation_rep B p) ▷ fq ≫
          p.evalAdjunction ◁
            eqToHom (C := ((⟨b⟩ : Adj B) ⟶ ⟨c⟩)) (verticalRepresentation_rep B q) ≫
          (Path.evalAdjunctionComp p q).inv := by
      rw [hcomp, verticalEvaluation_repIso_hom_unop p, verticalEvaluation_repIso_hom_unop q]
      -- `Path.evalAdjunction_toPath` identifies `fq.toPath.evalAdjunction` with `fq`.
      rfl
    _ = _ := by
      simp only [Category.id_comp, Bicategory.eqToHom_whiskerRight,
        Bicategory.whiskerLeft_eqToHom, eqToHom_trans_assoc]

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
  set fp : (⟨a⟩ : Adj B) ⟶ ⟨b⟩ := (verticalRepresentation B).rep p
  set fq : (⟨b⟩ : Adj B) ⟶ ⟨c⟩ := (verticalRepresentation B).rep q
  have hmul : ((verticalEvaluation B a c).map ((verticalRepresentation B).mulIso fp fq).hom).unop =
      𝟙 (fp ≫ fq) :=
    (congrArg Quiver.Hom.unop (verticalRepresentation_mulIso_hom B fp fq)).trans unop_id
  have hrhs : (eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
        (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))) ≫
      (Path.evalAdjunctionComp p q).symm.op.hom ≫
      eqToHom (congrArg (Opposite.op : ((⟨a⟩ : Adj B) ⟶ ⟨c⟩) → _)
        (congrArg₂ (CategoryStruct.comp (obj := Adj B))
          (verticalRepresentation_rep B p).symm
          (verticalRepresentation_rep B q).symm))).unop =
      eqToHom (C := ((⟨a⟩ : Adj B) ⟶ ⟨c⟩))
        (congrArg₂ (CategoryStruct.comp (obj := Adj B))
          (verticalRepresentation_rep B p) (verticalRepresentation_rep B q)) ≫
        (Path.evalAdjunctionComp p q).inv ≫
        eqToHom (C := ((⟨a⟩ : Adj B) ⟶ ⟨c⟩))
          (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q)).symm := by
    simp only [unop_comp, eqToHom_unop, Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op,
      Category.assoc]
  apply Quiver.Hom.unop_inj
  refine Eq.trans ?_ hrhs.symm
  rw [HorizontalRepresentation.repCompIso_hom_hom]
  dsimp only [StrictDoubleCategory.HorizontalGlobular.edge]
  rw [Functor.map_comp, Functor.map_comp, unop_comp, unop_comp]
  calc
    _ = (𝟙 (fp ≫ fq) ≫
          (eqToHom (C := ((⟨a⟩ : Adj B) ⟶ ⟨c⟩))
            (congrArg₂ (CategoryStruct.comp (obj := Adj B))
              (verticalRepresentation_rep B p) (verticalRepresentation_rep B q)) ≫
            (Path.evalAdjunctionComp p q).inv)) ≫
          eqToHom (C := ((⟨a⟩ : Adj B) ⟶ ⟨c⟩))
            (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q)).symm := by
      rw [hmul, verticalEvaluation_hCompIso_repIso_hom p q,
        verticalEvaluation_repIso_inv_unop (@Path.comp B (adjunctionQuiver B) _ _ _ p q)]
      -- `verticalEvaluation_obj`, `Path.evalAdjunction_toPath`, and
      -- `Path.evalAdjunction_toPath_comp_toPath` align the composition endpoints.
      rfl
    _ = _ := by
      simp only [Category.id_comp, Category.assoc]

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
  have h := verticalCellEquiv_eq_of_verticalEvaluation_eq
    ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).hom.hom
    (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))
    (congrArg₂ (CategoryStruct.comp (obj := Adj B))
      (verticalRepresentation_rep B p) (verticalRepresentation_rep B q))
    (Path.evalAdjunctionComp p q).symm.op.hom
    (verticalEvaluation_repCompIso_hom p q)
  simp only [Iso.op_hom, Iso.symm_hom, Quiver.Hom.unop_op, ← Adj.lIso_inv] at h
  exact h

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
  have h := verticalCellEquiv_eq_of_verticalEvaluation_eq
    ((verticalRepresentation B).repCompIso ⟨p⟩ ⟨q⟩).inv.hom
    (congrArg₂ (CategoryStruct.comp (obj := Adj B))
      (verticalRepresentation_rep B p) (verticalRepresentation_rep B q))
    (verticalRepresentation_rep B (@Path.comp B (adjunctionQuiver B) _ _ _ p q))
    (Path.evalAdjunctionComp p q).op.hom
    (verticalEvaluation_repCompIso_inv p q)
  simp only [Iso.op_hom, Quiver.Hom.unop_op, ← Adj.lIso_hom] at h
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
  have hcoh
      (σ : l.evalAdjunction.r ≫ 𝟙 a ⟶ 𝟙 b ≫ r.evalAdjunction.r)
      (τ : l'.evalAdjunction.r ≫ 𝟙 b ⟶ 𝟙 c ≫ r'.evalAdjunction.r) :
      (ρ_ (@Path.comp B (adjunctionQuiver B) _ _ _ l l').evalAdjunction.r).inv ≫
          (Adj.rIso (Path.evalAdjunctionComp l l')).hom ▷ 𝟙 a ≫
          rightAdjointSquare.hcomp σ τ ≫
          𝟙 c ◁ (Adj.rIso (Path.evalAdjunctionComp r r')).inv ≫
          (λ_ (@Path.comp B (adjunctionQuiver B) _ _ _ r r').evalAdjunction.r).hom =
        (Adj.rIso (Path.evalAdjunctionComp l l')).hom ≫
          l'.evalAdjunction.r ◁ ((ρ_ l.evalAdjunction.r).inv ≫ σ ≫ (λ_ r.evalAdjunction.r).hom) ≫
          ((ρ_ l'.evalAdjunction.r).inv ≫ τ ≫ (λ_ r'.evalAdjunction.r).hom) ▷
            r.evalAdjunction.r ≫
          (Adj.rIso (Path.evalAdjunctionComp r r')).inv := by
    simp only [rightAdjointSquare.hcomp]
    bicategory
  rw [verticalCellEquiv_apply, vComp_def,
    verticalCellEquiv_apply, verticalCellEquiv_apply]
  simp only [Path.eval_nil]
  simpa only [Category.assoc] using hcoh α β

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
  let α' : ((matesDoubleIso B).inv.verticalGlobularFunctor a b).obj l ⟶
      ((matesDoubleIso B).inv.verticalGlobularFunctor a b).obj r :=
    ((matesDoubleIso B).inv.verticalGlobularFunctor a b).map α
  let β' : ((matesDoubleIso B).inv.verticalGlobularFunctor b c).obj l' ⟶
      ((matesDoubleIso B).inv.verticalGlobularFunctor b c).obj r' :=
    ((matesDoubleIso B).inv.verticalGlobularFunctor b c).map β
  have hm :
      ((matesDoubleIso B).inv.verticalGlobularFunctor a c).map
          ((rightAdjointDoubleCategory B).transpose.hCompFunctor.map (Prod.mkHom α β)) =
        (leftAdjointDoubleCategory B).transpose.hCompFunctor.map (Prod.mkHom α' β') := by
    apply HorizontalGlobular.hom_ext
    rw [StrictDoubleFunctor.verticalGlobularFunctor_map_cell]
    have hR :
        ((rightAdjointDoubleCategory B).transpose.hCompFunctor.map (Prod.mkHom α β)).cell =
          (rightAdjointDoubleCategory B).vComp α.cell β.cell :=
      (hCompFunctor_map_cell (D := (rightAdjointDoubleCategory B).transpose)
        (Prod.mkHom α β)).trans
        (DoubleCategoryStruct.transpose_hComp
          (rightAdjointDoubleCategory B).toDoubleCategoryStruct α.cell β.cell)
    have hL :
        ((leftAdjointDoubleCategory B).transpose.hCompFunctor.map (Prod.mkHom α' β')).cell =
          (leftAdjointDoubleCategory B).vComp α'.cell β'.cell :=
      (hCompFunctor_map_cell (D := (leftAdjointDoubleCategory B).transpose)
        (Prod.mkHom α' β')).trans
        (DoubleCategoryStruct.transpose_hComp
          (leftAdjointDoubleCategory B).toDoubleCategoryStruct α'.cell β'.cell)
    refine (congrArg (fun γ ↦ ((matesDoubleIso B).inv.map γ).cast _ _ _ _) hR).trans ?_
    exact eq_of_heq ((DoubleCategoryStruct.Cell.cast_heq ..).trans
      ((heq_of_eq (mates_inv_map_vComp α.cell β.cell)).trans (heq_of_eq hL.symm)))
  have hl := leftAdjointDoubleCategory.verticalEvaluation_vComp α' β'
  exact (congrArg (fun φ ↦ (leftAdjointDoubleCategory.verticalEvaluation B a c).map φ |>.unop)
    hm).trans hl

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
  have hw :
      ((rightAdjointDoubleCategory B).transpose.hWhiskerRight p.edge).map β =
        (rightAdjointDoubleCategory B).transpose.hCompFunctor.map (Prod.mkHom β (𝟙 p)) :=
    HorizontalGlobular.hom_ext
      ((hWhiskerRight_map_cell (D := (rightAdjointDoubleCategory B).transpose) p.edge β).trans
        (hCompFunctor_map_cell (D := (rightAdjointDoubleCategory B).transpose)
          (Prod.mkHom β (𝟙 p))).symm)
  refine (congrArg (fun φ ↦ ((verticalEvaluation B a c).map φ).unop) hw).trans
    ((verticalEvaluation_vComp β (𝟙 p)).trans ?_)
  have hid : ((verticalEvaluation B b c).map (𝟙 p)).unop = 𝟙 p.edge.evalAdjunction :=
    (congrArg Quiver.Hom.unop ((verticalEvaluation B b c).map_id p)).trans unop_id
  refine (congrArg (fun ψ ↦ (Path.evalAdjunctionComp r.edge p.edge).hom ≫
      ((verticalEvaluation B a b).map β).unop ▷ p.edge.evalAdjunction ≫
      l.edge.evalAdjunction ◁ ψ ≫ (Path.evalAdjunctionComp l.edge p.edge).inv) hid).trans ?_
  rw [whiskerLeft_id]
  exact congrArg (fun ψ ↦ (Path.evalAdjunctionComp r.edge p.edge).hom ≫
      ((verticalEvaluation B a b).map β).unop ▷ p.edge.evalAdjunction ≫ ψ)
    (Category.id_comp _)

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
  have hw :
      ((rightAdjointDoubleCategory B).transpose.hWhiskerLeft p.edge).map β =
        (rightAdjointDoubleCategory B).transpose.hCompFunctor.map (Prod.mkHom (𝟙 p) β) :=
    HorizontalGlobular.hom_ext
      ((hWhiskerLeft_map_cell (D := (rightAdjointDoubleCategory B).transpose) p.edge β).trans
        (hCompFunctor_map_cell (D := (rightAdjointDoubleCategory B).transpose)
          (Prod.mkHom (𝟙 p) β)).symm)
  refine (congrArg (fun φ ↦ ((verticalEvaluation B a c).map φ).unop) hw).trans
    ((verticalEvaluation_vComp (𝟙 p) β).trans ?_)
  have hid : ((verticalEvaluation B a b).map (𝟙 p)).unop = 𝟙 p.edge.evalAdjunction :=
    (congrArg Quiver.Hom.unop ((verticalEvaluation B a b).map_id p)).trans unop_id
  refine (congrArg (fun ψ ↦ (Path.evalAdjunctionComp p.edge r.edge).hom ≫
      ψ ▷ r.edge.evalAdjunction ≫
      p.edge.evalAdjunction ◁ ((verticalEvaluation B b c).map β).unop ≫
      (Path.evalAdjunctionComp p.edge l.edge).inv) hid).trans ?_
  rw [id_whiskerRight]
  exact congrArg (fun ψ ↦ (Path.evalAdjunctionComp p.edge r.edge).hom ≫ ψ) (Category.id_comp _)

end TauCeti.Bicategory.rightAdjointDoubleCategory
