/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic
public import Mathlib.CategoryTheory.Limits.Fubini
public import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Pointwise limits and colimits of scalar-linear module functors

The forgetful functor creates the pointwise (co)limits preserved by the fixed
actors of the target. The lineators have the native forward lax orientation.
Right-exact module functors are closed under finite pointwise colimits; this
assertion does not extend to pointwise kernels.

## References

* `TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Limits` supplies the
  model for the diagram isomorphisms, lifted cones and cocones, and creation
  proofs using faithful forgetting.

* Emily Riehl, *Category Theory in Context*, Proposition 3.4.9, p. 107,
  and Theorem 3.8.1 and its explicit dual, pp. 125–126.
* Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, Definitions 7.2.1–7.2.2,
  printed p. 134; authors' corrections, 2026-12-17, p. 6.

Author: jcguu95@gmail.com; aided by Muse Spark and Codex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.LeftLinear NatTrans.IsLeftLinear
open scoped MonoidalLeftAction

namespace TauCeti.ModuleFunctor

section OrdinaryLimitAdditive

variable {M N J : Type*} [Category* M] [Category* N] [Category* J]
  [Preadditive M] [Preadditive N] (D : J ⥤ M ⥤ N) [∀ x : M, HasLimit (D.flip.obj x)]
  [∀ j : J, (D.obj j).Additive] {s : Cone D} (hs : IsLimit s)

include hs in
/-- The limit's maps preserve addition, checked on every evaluated projection. -/
theorem limit_additive : s.pt.Additive where
  map_add {X Y} {f g} := by
    apply (isLimitOfPreserves ((evaluation M N).obj _) hs).hom_ext
    intro j
    let π : s.pt ⟶ D.obj j := s.π.app j
    -- Evaluate the limiting cone at Y: its leg is the Y component of π.
    -- This expresses the pointwise hom_ext test in N before applying naturality.
    change s.pt.map (f + g) ≫ π.app Y = (s.pt.map f + s.pt.map g) ≫ π.app Y
    simp only [Preadditive.add_comp, π.naturality, Functor.map_add, Preadditive.comp_add]

end OrdinaryLimitAdditive

section OrdinaryLimitLinear

variable {M N J : Type*} [Category* M] [Category* N] [Category* J]
  [Preadditive M] [Preadditive N] {R : Type*} [Semiring R] [Linear R M] [Linear R N]
  (D : J ⥤ M ⥤ N) [∀ x : M, HasLimit (D.flip.obj x)]
  [∀ j : J, (D.obj j).Linear R] {s : Cone D} (hs : IsLimit s)

include hs in
/-- The underlying pointwise limit functor preserves scalar multiplication on morphisms in `M`. -/
theorem limit_linear : s.pt.Linear R where
  map_smul f r := by
    apply (isLimitOfPreserves ((evaluation M N).obj _) hs).hom_ext
    intro j
    let π : s.pt ⟶ D.obj j := s.π.app j
    -- Evaluation turns the limiting leg into a component of π in N.
    -- The scalar acts on a morphism of M before s.pt maps it.
    change s.pt.map (r • f) ≫ π.app _ = (r • s.pt.map f) ≫ π.app _
    simp only [Linear.smul_comp, π.naturality, Functor.map_smul, Linear.comp_smul]

end OrdinaryLimitLinear

section OrdinaryColimitAdditive

variable {M N J : Type*} [Category* M] [Category* N] [Category* J]
  [Preadditive M] [Preadditive N] (D : J ⥤ M ⥤ N) [∀ x : M, HasColimit (D.flip.obj x)]
  [∀ j : J, (D.obj j).Additive] {s : Cocone D} (hs : IsColimit s)

include hs in
/-- Addition is preserved by the colimit functor, checked on its injections. -/
theorem colimit_additive : s.pt.Additive where
  map_add {X Y} {f g} := by
    apply (isColimitOfPreserves ((evaluation M N).obj _) hs).hom_ext
    intro j
    let ι : D.obj j ⟶ s.pt := s.ι.app j
    -- Evaluation turns the colimiting leg into the X component of ι.
    -- This identifies the hom_ext test in N before rewriting naturality.
    change ι.app X ≫ s.pt.map (f + g) = ι.app X ≫ (s.pt.map f + s.pt.map g)
    rw [← ι.naturality, Functor.map_add, Preadditive.add_comp,
      ι.naturality, ι.naturality, Preadditive.comp_add]

end OrdinaryColimitAdditive

section OrdinaryColimitLinear

variable {M N J : Type*} [Category* M] [Category* N] [Category* J]
  [Preadditive M] [Preadditive N] {R : Type*} [Semiring R] [Linear R M] [Linear R N]
  (D : J ⥤ M ⥤ N) [∀ x : M, HasColimit (D.flip.obj x)]
  [∀ j : J, (D.obj j).Linear R] {s : Cocone D} (hs : IsColimit s)

include hs in
/-- The underlying pointwise colimit functor preserves scalar multiplication on morphisms in `M`. -/
theorem colimit_linear : s.pt.Linear R where
  map_smul f r := by
    apply (isColimitOfPreserves ((evaluation M N).obj _) hs).hom_ext
    intro j
    let ι : D.obj j ⟶ s.pt := s.ι.app j
    -- Evaluate the colimiting leg at the source of f to obtain ι.app _.
    -- The scalar acts on f in M; the resulting equality is a morphism equality in N.
    change ι.app _ ≫ s.pt.map (r • f) = ι.app _ ≫ (r • s.pt.map f)
    rw [← ι.naturality, Functor.map_smul, Linear.smul_comp, ι.naturality, Linear.comp_smul]

end OrdinaryColimitLinear

section RightExact

variable {M N J I : Type*} [Category* M] [Category* N] [Category* J] [Category* I]
  (D : J ⥤ M ⥤ N)
  [HasColimitsOfShape I N] (X : I ⥤ M) [HasColimit X]
  [∀ j : J, PreservesColimit X (D.obj j)]

/-- The mapped input cocone is colimiting componentwise. -/
private noncomputable def mappedInputIsColimit :
    IsColimit (D.flip.mapCocone (colimit.cocone X)) := by
  apply evaluationJointlyReflectsColimits
  intro j
  exact isColimitOfPreserves (D.obj j) (colimit.isColimit X)

/-- Component preservation identifies the mapped input colimit cocone with the native
pointwise colimit cocone, as an isomorphism in the functor category. -/
noncomputable def componentColimitIso :
    D.flip.obj (colimit X) ≅
      (D ⋙ (Functor.whiskeringLeft I M N).obj X) ⋙ colim :=
  (mappedInputIsColimit D X).coconePointUniqueUpToIso
    (colim.isColimitCoconeCompFlip X D)

/-- The component comparison sends mapped injections to the chosen injections. -/
@[reassoc (attr := simp)]
theorem componentColimitIso_ι_hom (j : J) (i : I) :
    (D.obj j).map (colimit.ι X i) ≫ (componentColimitIso D X).hom.app j =
      colimit.ι (X ⋙ D.obj j) i :=
  congrArg (fun τ ↦ τ.app j)
    ((mappedInputIsColimit D X).comp_coconePointUniqueUpToIso_hom
      (colim.isColimitCoconeCompFlip X D) i)

/-- The inverse component comparison sends injections back to mapped injections. -/
@[reassoc (attr := simp)]
theorem componentColimitIso_ι_inv (j : J) (i : I) :
    colimit.ι (X ⋙ D.obj j) i ≫ (componentColimitIso D X).inv.app j =
      (D.obj j).map (colimit.ι X i) := by
  apply (cancel_mono ((componentColimitIso D X).hom.app j)).1
  erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    componentColimitIso_ι_hom]


variable [HasColimitsOfShape J N]

/-- The actual Fubini comparison for pointwise colimits of colimit-preserving
ordinary functors. Both iterations are colimits, with no limit-colimit interchange. -/
noncomputable def rightExactFubiniIso :
    (colimit D).obj (colimit X) ≅ colimit (X ⋙ colimit D) :=
  colimitObjIsoColimitCompEvaluation D (colimit X) ≪≫
    HasColimit.isoOfNatIso (componentColimitIso D X) ≪≫
      (colimitFlipCompColimIsoColimitCompColim
        (D ⋙ (Functor.whiskeringLeft I M N).obj X)).symm ≪≫
          HasColimit.isoOfNatIso
            (Functor.isoWhiskerLeft X (colimitIsoFlipCompColim D).symm)

/-- The forward Fubini comparison respects both successive injections. -/
@[reassoc (attr := simp)] theorem rightExactFubiniIso_ι_ι_hom (j : J) (i : I) :
    (D.obj j).map (colimit.ι X i) ≫
      (colimit.ι D j).app (colimit X) ≫ (rightExactFubiniIso D X).hom =
        (colimit.ι D j).app (X.obj i) ≫
          colimit.ι (X ⋙ colimit D) i := by
  simp only [rightExactFubiniIso, Iso.trans_hom, Iso.symm_hom]
  -- Native forgetting has the same object, but its dependent injection type is opaque
  -- to implicit reduction; these canonical comparison rewrites identify it explicitly.
  erw [colimitObjIsoColimitCompEvaluation_ι_app_hom_assoc,
    HasColimit.ι_isoOfNatIso_hom_assoc]
  -- Whiskering and colim projections identify the dependent middle object together.
  erw [← Category.assoc, ← Category.assoc, componentColimitIso_ι_hom D X j i]
  -- Give the native whiskered diagram explicitly so the comparison uses the same
  -- dependent colimit instances as the original two iterations.
  erw [Category.assoc, colimitFlipCompColimIsoColimitCompColim_ι_ι_inv_assoc
    (D ⋙ (Functor.whiskeringLeft I M N).obj X) i j]
  erw [HasColimit.ι_isoOfNatIso_hom
    (Functor.isoWhiskerLeft X (colimitIsoFlipCompColim D).symm) i]
  dsimp only [Functor.isoWhiskerLeft]
  simp

/-- The inverse comparison respects the same two injections in reverse. -/
@[reassoc (attr := simp↓)] theorem rightExactFubiniIso_ι_ι_inv (j : J) (i : I) :
    (colimit.ι D j).app (X.obj i) ≫
      colimit.ι (X ⋙ colimit D) i ≫ (rightExactFubiniIso D X).inv =
        (D.obj j).map (colimit.ι X i) ≫
          (colimit.ι D j).app (colimit X) := by
  -- Cancel the comparison hom and use the forward double-injection equation directly.
  -- Its statement already has the same colimit legs, so no alias restatement is needed.
  apply (cancel_mono (rightExactFubiniIso D X).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (rightExactFubiniIso_ι_ι_hom D X j i).symm

/-- The Fubini map identifies the actual evaluated colimit cocone. -/
@[reassoc (attr := simp)] theorem rightExactFubiniIso_map_ι_hom (i : I) :
    (colimit D).map (colimit.ι X i) ≫ (rightExactFubiniIso D X).hom =
      colimit.ι (X ⋙ colimit D) i := by
  apply (isColimitOfPreserves ((evaluation M N).obj (X.obj i))
    (colimit.isColimit D)).hom_ext
  intro j
  -- The evaluated colimit cocone has legs (colimit.ι D j).app (X.obj i).
  -- Normalize only this mapCocone projection before using naturality_assoc.
  change (colimit.ι D j).app (X.obj i) ≫ _ ≫ _ =
    (colimit.ι D j).app (X.obj i) ≫ _
  rw [← NatTrans.naturality_assoc]
  exact rightExactFubiniIso_ι_ι_hom D X j i

/-- The inverse Fubini map identifies the input cocone in the opposite direction. -/
@[reassoc (attr := simp)] theorem rightExactFubiniIso_ι_inv (i : I) :
    colimit.ι (X ⋙ colimit D) i ≫ (rightExactFubiniIso D X).inv =
      (colimit D).map (colimit.ι X i) := by
  apply (cancel_mono (rightExactFubiniIso D X).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    rightExactFubiniIso_map_ι_hom]

-- Prefer the double-injection equations before generic naturality and single-injection
-- rules, so all canonical public reductions are effective without redundant shadowing.
attribute [simp 1100] rightExactFubiniIso_ι_ι_hom rightExactFubiniIso_ι_ι_hom_assoc
-- Apply the inverse double-injection rule before simplifying its inner input injection.
attribute [simp↓ 1100] rightExactFubiniIso_ι_ι_inv rightExactFubiniIso_ι_ι_inv_assoc

end RightExact

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  {N : Type*} [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
  {J : Type*} [Category* J] (F : J ⥤ ModuleFunctor R C M N)

/-- The original lineators identify the acted evaluated diagram with evaluation
at the acted source object. -/
def evaluatedDiagramIso (c : C) (x : M) :
    ((F ⋙ forget) ⋙ (evaluation M N).obj x) ⋙ actionLeft N c ≅
      (F ⋙ forget) ⋙ (evaluation M N).obj (c ⊙ₗ x) :=
  NatIso.ofComponents (fun j ↦ μₗIso (F.obj j).toFunctor c x) fun f ↦ by
    exact (μₗ_comp_app (F.map f).val c x).symm

/-- The forward component is the original module lineator. -/
private theorem evaluatedDiagramIso_hom_app_aux (c : C) (x : M) (j : J) :
    (evaluatedDiagramIso F c x).hom.app j = μₗ (F.obj j).toFunctor c x := rfl

/-- The forward evaluation component is the original module lineator. -/
@[simp] theorem evaluatedDiagramIso_hom_app (c : C) (x : M) (j : J) :
    (evaluatedDiagramIso F c x).hom.app j = μₗ (F.obj j).toFunctor c x :=
  evaluatedDiagramIso_hom_app_aux F c x j

/-- The inverse component is the original inverse module lineator. -/
private theorem evaluatedDiagramIso_inv_app_aux (c : C) (x : M) (j : J) :
    (evaluatedDiagramIso F c x).inv.app j =
      Functor.OplaxLeftLinear.δₗ (F.obj j).toFunctor c x := rfl

/-- The inverse evaluation component is the original inverse module lineator. -/
@[simp] theorem evaluatedDiagramIso_inv_app (c : C) (x : M) (j : J) :
    (evaluatedDiagramIso F c x).inv.app j =
      Functor.OplaxLeftLinear.δₗ (F.obj j).toFunctor c x :=
  evaluatedDiagramIso_inv_app_aux F c x j

section Limit

variable [∀ x : M, HasLimit ((F ⋙ forget).flip.obj x)]
  [∀ (c : C) (x : M), PreservesLimit ((F ⋙ forget) ⋙ (evaluation M N).obj x) (actionLeft N c)]
  {s : Cone (F ⋙ forget)} (hs : IsLimit s)

/-- The lineator is the isomorphism of points of the preserved limiting cones. -/
noncomputable def limitLineatorIso (c : C) (x : M) :
    c ⊙ₗ s.pt.obj x ≅ s.pt.obj (c ⊙ₗ x) :=
  (isLimitOfPreserves (actionLeft N c)
    (isLimitOfPreserves ((evaluation M N).obj x) hs)).conePointsIsoOfNatIso
      (isLimitOfPreserves ((evaluation M N).obj (c ⊙ₗ x)) hs) (evaluatedDiagramIso F c x)

/-- The forward lineator commutes with each projection. -/
@[simp]
theorem limitLineatorIso_hom_π (c : C) (x : M) (j : J) :
    (limitLineatorIso F hs c x).hom ≫ (s.π.app j).app (c ⊙ₗ x) =
      c ⊴ₗ (s.π.app j).app x ≫ μₗ (F.obj j).toFunctor c x :=
  IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ _

/-- Postcomposition of the forward projection in the bundled functor's target. -/
@[simp] theorem limitLineatorIso_hom_π_assoc (c : C) (x : M) (j : J) {Q : N}
    (u : (F.obj j).toFunctor.obj (c ⊙ₗ x) ⟶ Q) :
    (limitLineatorIso F hs c x).hom ≫ (s.π.app j).app (c ⊙ₗ x) ≫ u =
      c ⊴ₗ (s.π.app j).app x ≫ μₗ (F.obj j).toFunctor c x ≫ u := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f ↦ f ≫ u) (limitLineatorIso_hom_π F hs c x j)).trans
      (Category.assoc _ _ _))

/-- The inverse lineator commutes with the acted projections. -/
@[simp]
theorem limitLineatorIso_inv_π (c : C) (x : M) (j : J) :
    (limitLineatorIso F hs c x).inv ≫ c ⊴ₗ (s.π.app j).app x =
      (s.π.app j).app (c ⊙ₗ x) ≫ (μₗIso (F.obj j).toFunctor c x).inv := by
  -- This typed leg identifies the evaluated forgotten object with the bundled functor.
  let π : s.pt ⟶ (F.obj j).toFunctor := s.π.app j
  apply (cancel_epi (limitLineatorIso F hs c x).hom).1
  erw [Iso.hom_inv_id_assoc, ← Category.assoc, limitLineatorIso_hom_π, Category.assoc]
  exact ((congrArg (fun f ↦ c ⊴ₗ π.app x ≫ f)
    (μₗIso (F.obj j).toFunctor c x).hom_inv_id).trans (Category.comp_id _)).symm

/-- Postcomposition of the inverse lineator projection in the bundled functor's target. -/
@[simp] theorem limitLineatorIso_inv_π_assoc (c : C) (x : M) (j : J) {Q : N}
    (u : c ⊙ₗ (F.obj j).toFunctor.obj x ⟶ Q) :
    (limitLineatorIso F hs c x).inv ≫ c ⊴ₗ (s.π.app j).app x ≫ u =
      (s.π.app j).app (c ⊙ₗ x) ≫
        Functor.OplaxLeftLinear.δₗ (F.obj j).toFunctor c x ≫ u := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f ↦ f ≫ u) (limitLineatorIso_inv_π F hs c x j)).trans
      (Category.assoc _ _ _))

/-- The limit lineator respects the action associator, checked on projections. -/
theorem limitLineatorIso_associativity (c d : C) (x : M) :
    (limitLineatorIso F hs (c ⊗ d) x).hom ≫ s.pt.map (αₗ c d x).hom =
      (αₗ c d (s.pt.obj x)).hom ≫ c ⊴ₗ (limitLineatorIso F hs d x).hom ≫
        (limitLineatorIso F hs c (d ⊙ₗ x)).hom :=
  (isLimitOfPreserves ((evaluation M N).obj _) hs).hom_ext fun j ↦ by
    let π : s.pt ⟶ (F.obj j).toFunctor := s.π.app j
    dsimp
    simp only [Category.assoc, NatTrans.naturality, limitLineatorIso_hom_π]
    conv_lhs => erw [← Category.assoc, limitLineatorIso_hom_π]
    -- Evaluation and the typed leg π identify the diagram component at c ⊙ₗ d ⊙ₗ x.
    -- Expose these components so the original functor associativity law can match.
    change ((c ⊗ d) ⊴ₗ π.app x ≫ μₗ (F.obj j).toFunctor (c ⊗ d) x) ≫
        (F.obj j).toFunctor.map (αₗ c d x).hom =
      (αₗ c d (s.pt.obj x)).hom ≫ c ⊴ₗ (limitLineatorIso F hs d x).hom ≫
        c ⊴ₗ π.app (d ⊙ₗ x) ≫ μₗ (F.obj j).toFunctor c (d ⊙ₗ x)
    rw [← actionHomRight_comp_assoc]
    -- The acted composite is actionLeft N c applied to the same evaluated leg.
    -- Write it as one action on a composite before applying the projection equation.
    change _ = (αₗ c d (s.pt.obj x)).hom ≫
      c ⊴ₗ ((limitLineatorIso F hs d x).hom ≫ (s.π.app j).app (d ⊙ₗ x)) ≫ _
    rw [limitLineatorIso_hom_π]
    simp only [Category.assoc, μₗ_associativity,
      tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc]
    -- After the projection equations, only the component of π and its lineators remain.
    -- Identify these components explicitly to use actionHomRight_comp.
    change (αₗ c d (s.pt.obj x)).hom ≫ c ⊴ₗ d ⊴ₗ π.app x ≫
        c ⊴ₗ μₗ (F.obj j).toFunctor d x ≫ μₗ (F.obj j).toFunctor c (d ⊙ₗ x) =
      (αₗ c d (s.pt.obj x)).hom ≫
        c ⊴ₗ (d ⊴ₗ π.app x ≫ μₗ (F.obj j).toFunctor d x) ≫
        μₗ (F.obj j).toFunctor c (d ⊙ₗ x)
    simp only [actionHomRight_comp, Category.assoc]

/-- Pointwise limit lineators satisfy both naturalities and the action coherence laws. -/
@[expose, instance_reducible] noncomputable def limitLaxLeftLinear : s.pt.LaxLeftLinear C where
  μₗ := fun c x ↦ (limitLineatorIso F hs c x).hom
  μₗ_naturality_left {c c'} f x :=
    (isLimitOfPreserves ((evaluation M N).obj _) hs).hom_ext fun j ↦ by
      let π : s.pt ⟶ (F.obj j).toFunctor := s.π.app j
      dsimp
      simp only [Category.assoc, limitLineatorIso_hom_π,
        NatTrans.naturality]
      conv_rhs => erw [← Category.assoc, limitLineatorIso_hom_π]
      -- The limiting hom_ext test evaluates the cone leg at c′ ⊙ₗ x.
      -- Identify that component and the chosen lineator before action_exchange.
      change f ⊵ₗ s.pt.obj x ≫ c' ⊴ₗ π.app x ≫ μₗ (F.obj j).toFunctor c' x =
        (c ⊴ₗ π.app x ≫ μₗ (F.obj j).toFunctor c x) ≫ (F.obj j).toFunctor.map (f ⊵ₗ x)
      simp only [Category.assoc, ← action_exchange_assoc, μₗ_naturality_left]
  μₗ_naturality_right c {x y} f :=
    (isLimitOfPreserves ((evaluation M N).obj _) hs).hom_ext fun j ↦ by
      let π : s.pt ⟶ (F.obj j).toFunctor := s.π.app j
      dsimp
      simp only [Category.assoc, limitLineatorIso_hom_π,
        NatTrans.naturality]
      conv_rhs => erw [← Category.assoc, limitLineatorIso_hom_π]
      -- The limiting hom_ext test evaluates the cone leg at c ⊙ₗ y.
      -- Expose π.app y so naturality of π can rewrite the mapped morphism.
      change c ⊴ₗ s.pt.map f ≫ c ⊴ₗ π.app y ≫ μₗ (F.obj j).toFunctor c y =
        (c ⊴ₗ π.app x ≫ μₗ (F.obj j).toFunctor c x) ≫ (F.obj j).toFunctor.map (c ⊴ₗ f)
      rw [← actionHomRight_comp_assoc, π.naturality]
      simp only [actionHomRight_comp, Category.assoc, μₗ_naturality_right]
  μₗ_associativity c d x := limitLineatorIso_associativity F hs c d x
  μₗ_unitality x :=
    (isLimitOfPreserves ((evaluation M N).obj _) hs).hom_ext fun j ↦ by
      let π : s.pt ⟶ (F.obj j).toFunctor := s.π.app j
      dsimp
      simp only [Category.assoc, NatTrans.naturality]
      conv_rhs => erw [← Category.assoc, limitLineatorIso_hom_π]
      -- Evaluation of the limiting cone at x gives the component π.app x.
      -- The chosen μₗ is the limit lineator hom; expose it for μₗ_unitality.
      change (λₗ (s.pt.obj x)).hom ≫ π.app x =
        (𝟙_ C ⊴ₗ π.app x ≫ μₗ (F.obj j).toFunctor (𝟙_ C) x) ≫
          (F.obj j).toFunctor.map (λₗ x).hom
      simp only [Category.assoc, μₗ_unitality, actionUnitIso_hom_naturality]





/-- The point of an ordinary pointwise limiting cone, with its strong module structure. -/
@[expose] noncomputable def limitObj : ModuleFunctor R C M N := by
  let _ : ∀ j : J, ((F ⋙ forget).obj j).Additive := fun j ↦ (F.obj j).isAdditive
  let _ : ∀ j : J, ((F ⋙ forget).obj j).Linear R := fun j ↦ (F.obj j).isLinear
  let _ := limitLaxLeftLinear F hs
  let _ : ∀ (c : C) (x : M), IsIso (μₗ s.pt c x) := fun c x ↦ by
    -- The local limitLaxLeftLinear instance defines μₗ as the chosen iso hom.
    -- Reduce this instance field so the canonical IsIso instance applies.
    change IsIso ((limitLineatorIso F hs c x).hom)
    infer_instance
  exact
    { toFunctor := s.pt
      isAdditive := limit_additive (F ⋙ forget) hs
      isLinear := limit_linear (F ⋙ forget) hs
      leftLinear := Functor.LeftLinear.ofLaxLeftLinear s.pt }

/-- The chosen forward lineator of the lifted limit. -/
@[simp↓] theorem limitObj_μₗ (c : C) (x : M) :
    μₗ (limitObj F hs).toFunctor c x = (limitLineatorIso F hs c x).hom := by
  let _ := limitLaxLeftLinear F hs
  let _ : ∀ (c : C) (x : M), IsIso (μₗ s.pt c x) := fun c x ↦ by
    -- The same local limitLaxLeftLinear field is the chosen iso hom.
    -- Reduce it when rebuilding the instances used by ofLaxLeftLinear_μₗ.
    change IsIso ((limitLineatorIso F hs c x).hom)
    infer_instance
  exact Functor.LeftLinear.ofLaxLeftLinear_μₗ s.pt c x

/-- The inverse lineator of the lifted limit is the inverse of the chosen isomorphism. -/
@[simp↓] theorem limitObj_δₗ (c : C) (x : M) :
    Functor.OplaxLeftLinear.δₗ (limitObj F hs).toFunctor c x =
      (limitLineatorIso F hs c x).inv := by
  -- Equality of the chosen forward iso determines its inverse without changing endpoints.
  have h : μₗIso (limitObj F hs).toFunctor c x = limitLineatorIso F hs c x :=
    Iso.ext (limitObj_μₗ F hs c x)
  exact congrArg Iso.inv h

/-- The underlying functor is the point of the original cone. -/
@[simp] theorem limitObj_toFunctor : (limitObj F hs).toFunctor = s.pt := rfl

/-- The lifted limiting cone has the original underlying functor and projections. -/
@[expose] noncomputable def limitCone : Cone F where
  pt := limitObj F hs
  π :=
    { app j := by
        refine ⟨s.π.app j, ⟨?_⟩⟩
        intro c x
        -- The new equivariant leg has value s.π.app j and source limitObj F hs.
        -- Expose its μₗ component before using the public limitObj_μₗ projection.
        change μₗ (limitObj F hs).toFunctor c x ≫ _ = _
        rw [limitObj_μₗ]
        exact limitLineatorIso_hom_π F hs c x j
      naturality _ _ f := by
        -- Faithful forgetting identifies these values with the original π legs.
        -- Their naturality is the original cone/cocone equality, as in EquivariantObject.Limits.
        exact hom_ext (s.π.naturality f) }

/-- The lifted cone has the chosen lifted point. -/
@[simp] theorem limitCone_pt : (limitCone F hs).pt = limitObj F hs := rfl

/-- The lifted leg has the original underlying natural transformation. -/
@[simp] theorem limitCone_π_app_val (j : J) :
    ((limitCone F hs).π.app j).val = s.π.app j := rfl

/-- Its universal lift is equivariant; uniqueness is detected by faithful forgetting. -/
noncomputable def isLimitLimitCone : IsLimit (limitCone F hs) :=
  IsLimit.ofFaithful forget
    (hs.ofIsoLimit (Cone.ext (Iso.refl _) fun _ ↦ (Category.id_comp _).symm))
    (fun t ↦ ⟨hs.lift (forget.mapCone t),
      { μₗ_comp_app := fun c x ↦ by
          -- The universal lift has value hs.lift (forget.mapCone t).
          -- Expose the target limitObj lineator before its public μₗ projection is rewritten.
          change μₗ t.pt.toFunctor c x ≫ _ =
            c ⊴ₗ _ ≫ μₗ (limitObj F hs).toFunctor c x
          rw [limitObj_μₗ]
          apply (isLimitOfPreserves ((evaluation M N).obj _) hs).hom_ext
          intro j
          let l : t.pt.toFunctor ⟶ s.pt := hs.lift (forget.mapCone t)
          let π : s.pt ⟶ (F.obj j).toFunctor := s.π.app j
          let τ : t.pt.toFunctor ⟶ (F.obj j).toFunctor := (t.π.app j).val
          have hl (y : M) : l.app y ≫ π.app y = τ.app y :=
            congrArg (fun τ ↦ τ.app y) (hs.fac (forget.mapCone t) j)
          have hπ : (limitLineatorIso F hs c x).hom ≫ π.app (c ⊙ₗ x) =
              c ⊴ₗ π.app x ≫ μₗ (F.obj j).toFunctor c x :=
            limitLineatorIso_hom_π F hs c x j
          -- The evaluated hom_ext test uses π at c ⊙ₗ x; its universal map is l.
          -- Identify these components to apply hl and the public lineator projection hπ.
          change (μₗ t.pt.toFunctor c x ≫ l.app (c ⊙ₗ x)) ≫ π.app (c ⊙ₗ x) =
            (c ⊴ₗ l.app x ≫ (limitLineatorIso F hs c x).hom) ≫ π.app (c ⊙ₗ x)
          rw [Category.assoc, hl, Category.assoc, hπ, ← actionHomRight_comp_assoc, hl]
          exact μₗ_comp_app τ c x }⟩)
    (fun _ ↦ (Category.comp_id _).symm)

/-- The underlying universal lift is the original universal map after forgetting. -/
private theorem isLimitLimitCone_lift_val_aux (t : Cone F) :
    ((isLimitLimitCone F hs).lift t).val = hs.lift (forget.mapCone t) := rfl

/-- The underlying universal lift is the original lift after forgetting. -/
@[simp] theorem isLimitLimitCone_lift_val (t : Cone F) :
    ((isLimitLimitCone F hs).lift t).val = hs.lift (forget.mapCone t) :=
  isLimitLimitCone_lift_val_aux F hs t

/-- Forgetting creates this diagram's pointwise limit, with only individual-diagram hypotheses. -/
noncomputable instance forgetCreatesLimit : CreatesLimit F forget :=
  createsLimitOfReflectsIso fun _ hs ↦
    { liftedCone := limitCone F hs
      validLift := Cone.ext (Iso.refl _) fun _ ↦ (Category.id_comp _).symm
      makesLimit := isLimitLimitCone F hs }

end Limit

section Colimit

variable [∀ x : M, HasColimit ((F ⋙ forget).flip.obj x)]
  [∀ (c : C) (x : M),
    PreservesColimit ((F ⋙ forget) ⋙ (evaluation M N).obj x) (actionLeft N c)]
  {s : Cocone (F ⋙ forget)} (hs : IsColimit s)

/-- The canonical isomorphism from the acted colimit point to the colimit point
at the acted source object. -/
noncomputable def colimitLineatorIso (c : C) (x : M) :
    c ⊙ₗ s.pt.obj x ≅ s.pt.obj (c ⊙ₗ x) :=
  (isColimitOfPreserves (actionLeft N c)
    (isColimitOfPreserves ((evaluation M N).obj x) hs)).coconePointsIsoOfNatIso
      (isColimitOfPreserves ((evaluation M N).obj (c ⊙ₗ x)) hs) (evaluatedDiagramIso F c x)

/-- The forward colimit lineator commutes with every injection. -/
@[simp]
theorem ι_colimitLineatorIso_hom (c : C) (x : M) (j : J) :
    c ⊴ₗ (s.ι.app j).app x ≫ (colimitLineatorIso F hs c x).hom =
      μₗ (F.obj j).toFunctor c x ≫ (s.ι.app j).app (c ⊙ₗ x) :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom
    (isColimitOfPreserves (actionLeft N c)
      (isColimitOfPreserves ((evaluation M N).obj x) hs))
    (isColimitOfPreserves ((evaluation M N).obj (c ⊙ₗ x)) hs) (evaluatedDiagramIso F c x) j

/-- Postcomposition of the forward colimit injection, with both sides right-associated. -/
@[simp] theorem ι_colimitLineatorIso_hom_assoc (c : C) (x : M) (j : J) {Q : N}
    (u : s.pt.obj (c ⊙ₗ x) ⟶ Q) :
    c ⊴ₗ (s.ι.app j).app x ≫ (colimitLineatorIso F hs c x).hom ≫ u =
      μₗ (F.obj j).toFunctor c x ≫ (s.ι.app j).app (c ⊙ₗ x) ≫ u := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f ↦ f ≫ u) (ι_colimitLineatorIso_hom F hs c x j)).trans
      (Category.assoc _ _ _))

/-- The inverse lineator commutes with the injections at the acted source. -/
@[simp]
theorem ι_colimitLineatorIso_inv (c : C) (x : M) (j : J) :
    (s.ι.app j).app (c ⊙ₗ x) ≫ (colimitLineatorIso F hs c x).inv =
      (μₗIso (F.obj j).toFunctor c x).inv ≫ c ⊴ₗ (s.ι.app j).app x := by
  -- This typed leg identifies the evaluated forgotten source with the bundled functor.
  let ι : (F.obj j).toFunctor ⟶ s.pt := s.ι.app j
  apply (cancel_mono (colimitLineatorIso F hs c x).hom).1
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [Category.assoc, ι_colimitLineatorIso_hom, ← Category.assoc]
  exact ((congrArg (fun f ↦ f ≫ ι.app (c ⊙ₗ x))
    (μₗIso (F.obj j).toFunctor c x).inv_hom_id).trans (Category.id_comp _)).symm

/-- Postcomposition of the inverse colimit lineator, with both sides right-associated. -/
@[simp] theorem ι_colimitLineatorIso_inv_assoc (c : C) (x : M) (j : J) {Q : N}
    (u : c ⊙ₗ s.pt.obj x ⟶ Q) :
    (s.ι.app j).app (c ⊙ₗ x) ≫ (colimitLineatorIso F hs c x).inv ≫ u =
      Functor.OplaxLeftLinear.δₗ (F.obj j).toFunctor c x ≫
        c ⊴ₗ (s.ι.app j).app x ≫ u := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f ↦ f ≫ u) (ι_colimitLineatorIso_inv F hs c x j)).trans
      (Category.assoc _ _ _))

/-- The colimit lineator respects the action associator, checked on acted injections. -/
theorem colimitLineatorIso_associativity (c d : C) (x : M) :
    (colimitLineatorIso F hs (c ⊗ d) x).hom ≫ s.pt.map (αₗ c d x).hom =
      (αₗ c d (s.pt.obj x)).hom ≫ c ⊴ₗ (colimitLineatorIso F hs d x).hom ≫
        (colimitLineatorIso F hs c (d ⊙ₗ x)).hom :=
  (isColimitOfPreserves (actionLeft N (c ⊗ d))
    (isColimitOfPreserves ((evaluation M N).obj x) hs)).hom_ext fun j ↦ by
      let ι : (F.obj j).toFunctor ⟶ s.pt := s.ι.app j
      have hι (e : C) (y : M) :
          e ⊴ₗ ι.app y ≫ (colimitLineatorIso F hs e y).hom =
            μₗ (F.obj j).toFunctor e y ≫ ι.app (e ⊙ₗ y) :=
        ι_colimitLineatorIso_hom F hs e y j
      -- The preserved evaluated cocone has leg (c ⊗ d) ⊴ₗ ι.app x.
      -- Identify this mapCocone projection before using the action associator laws.
      change (c ⊗ d) ⊴ₗ ι.app x ≫
          ((colimitLineatorIso F hs (c ⊗ d) x).hom ≫ s.pt.map (αₗ c d x).hom) =
        (c ⊗ d) ⊴ₗ ι.app x ≫ (αₗ c d (s.pt.obj x)).hom ≫
          c ⊴ₗ (colimitLineatorIso F hs d x).hom ≫
            (colimitLineatorIso F hs c (d ⊙ₗ x)).hom
      conv_lhs => rw [← Category.assoc, hι, Category.assoc, ← ι.naturality]
      conv_rhs =>
        rw [tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc]
        rw [← actionHomRight_comp_assoc, hι, actionHomRight_comp_assoc, hι]
      simp only [μₗ_associativity_assoc]

/-- Colimit lineators satisfy coherence, detected on the images of the injections. -/
@[expose, instance_reducible] noncomputable def colimitLaxLeftLinear : s.pt.LaxLeftLinear C where
  μₗ := fun c x ↦ (colimitLineatorIso F hs c x).hom
  μₗ_naturality_left {c c'} f x :=
    (isColimitOfPreserves (actionLeft N c)
      (isColimitOfPreserves ((evaluation M N).obj x) hs)).hom_ext fun j ↦ by
        let ι : (F.obj j).toFunctor ⟶ s.pt := s.ι.app j
        have hι (d : C) : d ⊴ₗ ι.app x ≫ (colimitLineatorIso F hs d x).hom =
            μₗ (F.obj j).toFunctor d x ≫ ι.app (d ⊙ₗ x) :=
          ι_colimitLineatorIso_hom F hs d x j
        -- The preserved evaluated cocone has leg c ⊴ₗ ι.app x.
        -- Expose this leg and the chosen lineator hom before action_exchange and hι.
        change c ⊴ₗ ι.app x ≫ (f ⊵ₗ s.pt.obj x ≫ (colimitLineatorIso F hs c' x).hom) =
          c ⊴ₗ ι.app x ≫ ((colimitLineatorIso F hs c x).hom ≫ s.pt.map (f ⊵ₗ x))
        rw [action_exchange_assoc, hι]
        conv_rhs => rw [← Category.assoc, hι]
        simp only [Category.assoc, μₗ_naturality_left_assoc, ι.naturality]
  μₗ_naturality_right c {x y} f :=
    (isColimitOfPreserves (actionLeft N c)
      (isColimitOfPreserves ((evaluation M N).obj x) hs)).hom_ext fun j ↦ by
        let ι : (F.obj j).toFunctor ⟶ s.pt := s.ι.app j
        have hι (z : M) : c ⊴ₗ ι.app z ≫ (colimitLineatorIso F hs c z).hom =
            μₗ (F.obj j).toFunctor c z ≫ ι.app (c ⊙ₗ z) :=
          ι_colimitLineatorIso_hom F hs c z j
        -- The preserved evaluated cocone has leg c ⊴ₗ ι.app x.
        -- Expose the component s.pt.map f before combining actions and naturality of ι.
        change c ⊴ₗ ι.app x ≫ (c ⊴ₗ s.pt.map f ≫ (colimitLineatorIso F hs c y).hom) =
          c ⊴ₗ ι.app x ≫ ((colimitLineatorIso F hs c x).hom ≫ s.pt.map (c ⊴ₗ f))
        rw [← actionHomRight_comp_assoc, ← ι.naturality, actionHomRight_comp_assoc]
        rw [hι]
        conv_rhs => rw [← Category.assoc, hι]
        simp only [Category.assoc, μₗ_naturality_right_assoc, ι.naturality]
  μₗ_associativity c d x := colimitLineatorIso_associativity F hs c d x
  μₗ_unitality x :=
    (isColimitOfPreserves (actionLeft N (𝟙_ C))
      (isColimitOfPreserves ((evaluation M N).obj x) hs)).hom_ext fun j ↦ by
        let ι : (F.obj j).toFunctor ⟶ s.pt := s.ι.app j
        have hι : 𝟙_ C ⊴ₗ ι.app x ≫ (colimitLineatorIso F hs (𝟙_ C) x).hom =
            μₗ (F.obj j).toFunctor (𝟙_ C) x ≫ ι.app (𝟙_ C ⊙ₗ x) :=
          ι_colimitLineatorIso_hom F hs (𝟙_ C) x j
        -- The unit-acted evaluated cocone has leg 𝟙_ C ⊴ₗ ι.app x.
        -- Identify this projection to compare the original unit law with the chosen lineator.
        change 𝟙_ C ⊴ₗ ι.app x ≫ (λₗ (s.pt.obj x)).hom =
          𝟙_ C ⊴ₗ ι.app x ≫ ((colimitLineatorIso F hs (𝟙_ C) x).hom ≫
            s.pt.map (λₗ x).hom)
        conv_rhs => rw [← Category.assoc, hι, Category.assoc, ← ι.naturality]
        simp only [Category.assoc, ← actionUnitIso_hom_naturality, μₗ_unitality]





/-- The pointwise colimit with its chosen strong module lineators. -/
@[expose] noncomputable def colimitObj : ModuleFunctor R C M N := by
  let _ : ∀ j : J, ((F ⋙ forget).obj j).Additive := fun j ↦ (F.obj j).isAdditive
  let _ : ∀ j : J, ((F ⋙ forget).obj j).Linear R := fun j ↦ (F.obj j).isLinear
  let _ := colimitLaxLeftLinear F hs
  let _ : ∀ (c : C) (x : M), IsIso (μₗ s.pt c x) := fun c x ↦ by
    -- The local colimitLaxLeftLinear instance defines μₗ as the chosen iso hom.
    -- Reduce this instance field so the canonical IsIso instance applies.
    change IsIso ((colimitLineatorIso F hs c x).hom)
    infer_instance
  exact
    { toFunctor := s.pt
      isAdditive := colimit_additive (F ⋙ forget) hs
      isLinear := colimit_linear (F ⋙ forget) hs
      leftLinear := Functor.LeftLinear.ofLaxLeftLinear s.pt }

/-- The forward lineator of the lifted colimit. -/
@[simp↓] theorem colimitObj_μₗ (c : C) (x : M) :
    μₗ (colimitObj F hs).toFunctor c x = (colimitLineatorIso F hs c x).hom := by
  let _ := colimitLaxLeftLinear F hs
  let _ : ∀ (c : C) (x : M), IsIso (μₗ s.pt c x) := fun c x ↦ by
    -- The same local colimitLaxLeftLinear field is the chosen iso hom.
    -- Reduce it when rebuilding the instances used by ofLaxLeftLinear_μₗ.
    change IsIso ((colimitLineatorIso F hs c x).hom)
    infer_instance
  exact Functor.LeftLinear.ofLaxLeftLinear_μₗ s.pt c x

/-- The inverse lineator of the lifted colimit is the inverse of the chosen isomorphism. -/
@[simp↓] theorem colimitObj_δₗ (c : C) (x : M) :
    Functor.OplaxLeftLinear.δₗ (colimitObj F hs).toFunctor c x =
      (colimitLineatorIso F hs c x).inv := by
  -- Equality of the chosen forward iso determines its inverse without changing endpoints.
  have h : μₗIso (colimitObj F hs).toFunctor c x = colimitLineatorIso F hs c x :=
    Iso.ext (colimitObj_μₗ F hs c x)
  exact congrArg Iso.inv h

/-- The underlying functor is the point of the original cocone. -/
@[simp] theorem colimitObj_toFunctor : (colimitObj F hs).toFunctor = s.pt := rfl

/-- The lifted cocone has the original injections. -/
@[expose] noncomputable def colimitCocone : Cocone F where
  pt := colimitObj F hs
  ι :=
    { app j := by
        refine ⟨s.ι.app j, ⟨?_⟩⟩
        intro c x
        -- The new equivariant leg has value s.ι.app j and target colimitObj F hs.
        -- Expose its μₗ component before using the public colimitObj_μₗ projection.
        change μₗ (F.obj j).toFunctor c x ≫ _ =
          c ⊴ₗ (s.ι.app j).app x ≫ μₗ (colimitObj F hs).toFunctor c x
        rw [colimitObj_μₗ]
        exact (ι_colimitLineatorIso_hom F hs c x j).symm
      naturality _ _ f := by
        -- Faithful forgetting identifies these values with the original ι legs.
        -- Their naturality is the original cone/cocone equality, as in EquivariantObject.Limits.
        exact hom_ext (s.ι.naturality f) }

/-- The lifted cocone has the chosen lifted point. -/
@[simp] theorem colimitCocone_pt : (colimitCocone F hs).pt = colimitObj F hs := rfl

/-- The lifted leg has the original underlying natural transformation. -/
@[simp] theorem colimitCocone_ι_app_val (j : J) :
    ((colimitCocone F hs).ι.app j).val = s.ι.app j := rfl

/-- The universal descent is equivariant and forgetting detects its uniqueness. -/
noncomputable def isColimitColimitCocone : IsColimit (colimitCocone F hs) :=
  IsColimit.ofFaithful forget
    (hs.ofIsoColimit (Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _))
    (fun t ↦ ⟨hs.desc (forget.mapCocone t),
      { μₗ_comp_app := fun c x ↦ by
          -- The universal descent has value hs.desc (forget.mapCocone t).
          -- Expose the source colimitObj lineator before its public μₗ projection is rewritten.
          change μₗ (colimitObj F hs).toFunctor c x ≫ _ = c ⊴ₗ _ ≫ μₗ t.pt.toFunctor c x
          rw [colimitObj_μₗ]
          apply (isColimitOfPreserves (actionLeft N c)
            (isColimitOfPreserves ((evaluation M N).obj x) hs)).hom_ext
          intro j
          let d : s.pt ⟶ t.pt.toFunctor := hs.desc (forget.mapCocone t)
          let ι : (F.obj j).toFunctor ⟶ s.pt := s.ι.app j
          let τ : (F.obj j).toFunctor ⟶ t.pt.toFunctor := (t.ι.app j).val
          have hd (y : M) : ι.app y ≫ d.app y = τ.app y :=
            congrArg (fun τ ↦ τ.app y) (hs.fac (forget.mapCocone t) j)
          have hι : c ⊴ₗ ι.app x ≫ (colimitLineatorIso F hs c x).hom =
              μₗ (F.obj j).toFunctor c x ≫ ι.app (c ⊙ₗ x) :=
            ι_colimitLineatorIso_hom F hs c x j
          -- The preserved evaluated cocone has leg c ⊴ₗ ι.app x and descent d.
          -- Identify those components before applying hι and the original factorization hd.
          change c ⊴ₗ ι.app x ≫ ((colimitLineatorIso F hs c x).hom ≫ d.app (c ⊙ₗ x)) =
            c ⊴ₗ ι.app x ≫ (c ⊴ₗ d.app x ≫ μₗ t.pt.toFunctor c x)
          rw [← Category.assoc, hι, Category.assoc, hd,
            ← actionHomRight_comp_assoc, hd]
          exact μₗ_comp_app τ c x }⟩)
    (fun _ ↦ (Category.id_comp _).symm)

/-- The underlying universal desc is the original universal map after forgetting. -/
private theorem isColimitColimitCocone_desc_val_aux (t : Cocone F) :
    ((isColimitColimitCocone F hs).desc t).val = hs.desc (forget.mapCocone t) := rfl

/-- The underlying universal descent is the original descent after forgetting. -/
@[simp] theorem isColimitColimitCocone_desc_val (t : Cocone F) :
    ((isColimitColimitCocone F hs).desc t).val = hs.desc (forget.mapCocone t) :=
  isColimitColimitCocone_desc_val_aux F hs t

/-- Forgetting creates the colimit using only evaluated existence and actor preservation. -/
noncomputable instance forgetCreatesColimit : CreatesColimit F forget :=
  createsColimitOfReflectsIso fun _ hs ↦
    { liftedCocone := colimitCocone F hs
      validLift := Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _
      makesColimit := isColimitColimitCocone F hs }

end Colimit

section Shape

/-- Forgetting creates every shape whose evaluated limits are preserved by target actors. -/
noncomputable instance forgetCreatesLimitsOfShape [HasLimitsOfShape J N]
    [∀ c : C, PreservesLimitsOfShape J (actionLeft N c)] :
    CreatesLimitsOfShape J (forget (R := R) (C := C) (M := M) (N := N)) where
  CreatesLimit := inferInstance

/-- Module functors inherit these limits from the ordinary functor category. -/
noncomputable instance hasLimitsOfShape [HasLimitsOfShape J N]
    [∀ c : C, PreservesLimitsOfShape J (actionLeft N c)] :
    HasLimitsOfShape J (ModuleFunctor R C M N) :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape forget

/-- Forgetting creates every shape whose evaluated colimits are preserved by target actors. -/
noncomputable instance forgetCreatesColimitsOfShape [HasColimitsOfShape J N]
    [∀ c : C, PreservesColimitsOfShape J (actionLeft N c)] :
    CreatesColimitsOfShape J (forget (R := R) (C := C) (M := M) (N := N)) where
  CreatesColimit := inferInstance

/-- Module functors inherit these colimits from the ordinary functor category. -/
noncomputable instance hasColimitsOfShape [HasColimitsOfShape J N]
    [∀ c : C, PreservesColimitsOfShape J (actionLeft N c)] :
    HasColimitsOfShape J (ModuleFunctor R C M N) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape forget

end Shape

/-- Target finite limits preserved by actors give finite limits of module functors. -/
noncomputable instance hasFiniteLimits [HasFiniteLimits N]
    [∀ c : C, PreservesFiniteLimits (actionLeft N c)] :
    HasFiniteLimits (ModuleFunctor R C M N) := ⟨fun _ _ _ ↦ inferInstance⟩

/-- Target finite colimits preserved by actors give finite colimits of module functors. -/
noncomputable instance hasFiniteColimits [HasFiniteColimits N]
    [∀ c : C, PreservesFiniteColimits (actionLeft N c)] :
    HasFiniteColimits (ModuleFunctor R C M N) := ⟨fun _ _ _ ↦ inferInstance⟩

/-- Forgetting module functors preserves the finite limits it creates. -/
noncomputable instance forgetPreservesFiniteLimits [HasFiniteLimits N]
    [∀ c : C, PreservesFiniteLimits (actionLeft N c)] :
    PreservesFiniteLimits (forget (R := R) (C := C) (M := M) (N := N)) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- Forgetting module functors preserves the finite colimits it creates. -/
noncomputable instance forgetPreservesFiniteColimits [HasFiniteColimits N]
    [∀ c : C, PreservesFiniteColimits (actionLeft N c)] :
    PreservesFiniteColimits (forget (R := R) (C := C) (M := M) (N := N)) :=
  ⟨fun _ _ _ ↦ inferInstance⟩



section FiniteRightExact

/-- Right-exact scalar-linear strong module functors form the inverse-image full subcategory
of ordinary functors preserving finite colimits. -/
def rightExactProperty : ObjectProperty (ModuleFunctor R C M N) :=
  ObjectProperty.preservesFiniteColimits.inverseImage forget

/-- Membership means that the underlying functor preserves finite colimits. -/
@[simp] theorem rightExactProperty_iff (G : ModuleFunctor R C M N) :
    rightExactProperty G ↔ PreservesFiniteColimits G.toFunctor := Iff.rfl

/-- Right-exact module functors are closed under any available pointwise colimit shape. -/
noncomputable instance rightExactPropertyClosedUnderColimitsOfShape
    [HasColimitsOfShape J N]
    [∀ c : C, PreservesColimitsOfShape J (actionLeft N c)] :
    (rightExactProperty (R := R) (C := C) (M := M) (N := N)).IsClosedUnderColimitsOfShape J := by
  let _ : (ObjectProperty.preservesFiniteColimits :
      ObjectProperty (M ⥤ N)).IsClosedUnderColimitsOfShape J := by
    rw [ObjectProperty.preservesFiniteColimits_eq_iInf]
    infer_instance
  -- Membership is this inverse image; make the ordinary property type explicit
  -- so instance synthesis has no unresolved functor-category universe arguments.
  change ((ObjectProperty.preservesFiniteColimits : ObjectProperty (M ⥤ N)).inverseImage
    (forget (R := R) (C := C) (M := M) (N := N))).IsClosedUnderColimitsOfShape J
  infer_instance

/-- Right-exact module functors inherit finite pointwise colimits from the shape instances. -/
noncomputable instance rightExactPropertyClosedUnderFiniteColimits [HasFiniteColimits N]
    [∀ c : C, PreservesFiniteColimits (actionLeft N c)] :
    (rightExactProperty (R := R) (C := C) (M := M) (N := N)).IsClosedUnderFiniteColimits where
  isClosedUnderColimitsOfShape _ _ _ := inferInstance

end FiniteRightExact

section ZeroMorphisms

variable [∀ c : C, (actionLeft N c).PreservesZeroMorphisms]

/-- Pointwise zero natural transformations are equivariant when actors preserve zero. -/
instance hasZeroMorphisms : HasZeroMorphisms (ModuleFunctor R C M N) where
  zero F G := ⟨0, ⟨fun c x ↦ by
    -- The action on a component is the map of the actor functor.
    change _ ≫ 0 = (actionLeft N c).map 0 ≫ _
    rw [(actionLeft N c).map_zero]
    exact CategoryTheory.Limits.comp_zero.trans CategoryTheory.Limits.zero_comp.symm⟩⟩
  comp_zero _ _ := hom_ext (CategoryTheory.Limits.comp_zero)
  zero_comp := by
    intros
    exact hom_ext (CategoryTheory.Limits.zero_comp)

/-- The value of a zero equivariant transformation is the zero natural transformation. -/
@[simp] theorem zero_val (F G : ModuleFunctor R C M N) :
    (0 : F ⟶ G).val = 0 := rfl

/-- Forgetting preserves pointwise zero transformations. -/
instance forgetPreservesZeroMorphisms :
    (forget (R := R) (C := C) (M := M) (N := N)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

end ZeroMorphisms

section Zero

open scoped ZeroObject

variable [HasZeroObject N] [∀ c : C, (actionLeft N c).PreservesZeroMorphisms]

omit [∀ c : C, (actionLeft N c).PreservesZeroMorphisms] in
/-- The constant zero functor has its unique forward lax lineators. -/
@[expose, instance_reducible] noncomputable def zeroLaxLeftLinear :
    ((Functor.const M).obj (0 : N)).LaxLeftLinear C where
  μₗ _ _ := 0
  μₗ_naturality_left _ _ := (isZero_zero N).eq_of_tgt _ _
  μₗ_naturality_right _ {_ _} _ := (isZero_zero N).eq_of_tgt _ _
  μₗ_associativity _ _ _ := (isZero_zero N).eq_of_tgt _ _
  μₗ_unitality _ := (isZero_zero N).eq_of_tgt _ _

/-- The constant categorical zero module functor; actors preserve the target zero. -/
@[expose] noncomputable def zeroFunctor : ModuleFunctor R C M N := by
  let Z := (Functor.const M).obj (0 : N)
  letI : Z.LaxLeftLinear C := zeroLaxLeftLinear
  letI (c : C) (x : M) : IsIso (μₗ Z c x) :=
    ((actionLeft N c).map_isZero (isZero_zero N)).isIso (isZero_zero N) _
  exact { toFunctor := Z
          isAdditive := { map_add := by simp [Z, Functor.const_obj_map, id_zero] }
          isLinear := { map_smul := by simp [Z, Functor.const_obj_map, id_zero] }
          leftLinear := Functor.LeftLinear.ofLaxLeftLinear Z }

/-- The underlying functor of the zero module functor is the constant zero functor. -/
@[simp] theorem zeroFunctor_toFunctor :
    (zeroFunctor (R := R) (C := C) (M := M) (N := N)).toFunctor =
      (Functor.const M).obj (0 : N) := rfl

/-- The constant zero module functor is the actual categorical zero. -/
theorem isZero_zeroFunctor : IsZero (zeroFunctor (R := R) (C := C) (M := M) (N := N)) where
  unique_to F := ⟨⟨⟨0⟩, fun τ ↦ by
    apply hom_ext
    ext x
    exact (isZero_zero N).eq_of_src _ _⟩⟩
  unique_from F := ⟨⟨⟨0⟩, fun τ ↦ by
    apply hom_ext
    ext x
    exact (isZero_zero N).eq_of_tgt _ _⟩⟩

/-- Target zero preserved by actors supplies a categorical zero module functor. -/
noncomputable instance hasZeroObject : HasZeroObject (ModuleFunctor R C M N) :=
  isZero_zeroFunctor.hasZeroObject

end Zero

end TauCeti.ModuleFunctor
