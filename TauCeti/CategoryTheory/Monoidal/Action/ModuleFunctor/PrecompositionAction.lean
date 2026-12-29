/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic

/-!
# The reversed dual action by precomposition

The monoidal opposite of the category of scalar-linear module endofunctors acts on module
functors by precomposition. Postcomposition is a strong equivariant functor for this action,
and module natural transformations induce equivariant transformations between the resulting
postcomposition functors. Identity and composition comparisons supply the corresponding
coherence data.
-/

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction MonoidalRightAction

namespace TauCeti.ModuleFunctor

public section

noncomputable section

variable {R C M N : Type*} [Semiring R] [Category* C] [MonoidalCategory C]
  [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]

local notation "D" => ModuleFunctor R C M M
local notation "HOM" => ModuleFunctor R C M N

/-- The reversed monoidal category of module endofunctors acts by precomposition. -/
@[expose, instance_reducible] def dualPrecompositionAction : MonoidalLeftAction Dᴹᵒᵖ HOM where
  actionObj F H := (precompose F.unmop).obj H
  actionHomLeft τ H := compWhiskerRight H τ.unmop
  actionHomRight F {_ _} σ := (precompose F.unmop).map σ
  actionAssocIso F G H := compAssoc F.unmop G.unmop H
  actionUnitIso H := idComp H
  actionHom_def _ _ := rfl
  actionHomRight_id F H := (precompose F.unmop).map_id H
  id_actionHomLeft F H := compWhiskerRight_id H
  actionHom_comp τ υ σ ζ := by
    ext x
    simp [NatTrans.naturality_assoc, Category.assoc]
  actionAssocIso_hom_naturality τ υ σ := by
    apply hom_ext
    ext x
    simp only [unmop_tensorObj, Functor.comp_obj, unmop_tensorHom, Category.assoc, comp_val,
      compWhiskerRight_val, tensorHom_val, compWhiskerLeft_val, compAssoc_hom_val,
      NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.hcomp_app, Functor.map_comp,
      Functor.whiskerLeft_app, Functor.associator_hom_app, NatTrans.naturality_assoc,
      compWhiskerLeft_comp, Functor.whiskerLeft_twice, Functor.comp_map,
      Functor.associator_inv_app, Category.comp_id, Category.id_comp,
      NatTrans.naturality, NatTrans.naturality_map]
    -- The identity components come from the composite module functor and are matched only up
    -- to unfolding `comp`, hence `erw`.
    erw [Category.comp_id, Category.id_comp]
    rfl
  actionUnitIso_hom_naturality σ := (idComp_hom_naturality _ σ).symm
  whiskerLeft_actionHomLeft F {_ _} τ H := by
    apply hom_ext
    ext x
    simp only [unmop_tensorObj, Functor.comp_obj, unmop_whiskerLeft, compWhiskerRight_val,
      whiskerRight_val, Functor.whiskerRight_app, Functor.whiskerLeft_app, comp_val,
      compAssoc_hom_val, compWhiskerLeft_val, compAssoc_inv_val, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.comp_id]
    -- The identity components come from the composite module functor and are matched only up
    -- to unfolding `comp`, hence `erw`.
    erw [Category.id_comp]
  whiskerRight_actionHomLeft {_ _} G τ H := by
    apply hom_ext
    ext x
    simp [whiskerLeft_eq_compWhiskerRight]
  associator_actionHom F G H K := by
    apply hom_ext
    ext x
    simp only [unmop_tensorObj, Functor.comp_obj, unmop_hom_associator, comp_val,
      compWhiskerRight_val, associator_inv_val, compAssoc_hom_val, compWhiskerLeft_val,
      NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.whiskerLeft_app]
    rw [K.toFunctor.map_id (H.unmop.toFunctor.obj (G.unmop.toFunctor.obj
      (F.unmop.toFunctor.obj x)))]
    -- The remaining components are identities of the underlying functors; `change` states them
    -- as composites in the target category, where `Category.comp_id`/`id_comp` apply.
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp only [Category.comp_id]
  leftUnitor_actionHom F H := by
    apply hom_ext
    ext x
    simp only [unmop_tensorObj, unmop_tensorUnit, Functor.comp_obj, unmop_hom_leftUnitor,
      compWhiskerRight_val, rightUnitor_hom_val, Functor.whiskerRight_app,
      Functor.leftUnitor_hom_app, comp_val, compAssoc_hom_val, idComp_hom_val,
      NatTrans.comp_app, Functor.associator_hom_app]
    rw [H.toFunctor.map_id (F.unmop.toFunctor.obj x)]
    -- The remaining components are identities of the underlying functors; `change` states them
    -- as composites in the target category, where `Category.comp_id`/`id_comp` apply.
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp]
  rightUnitor_actionHom F H := by
    apply hom_ext
    ext x
    simp only [unmop_tensorObj, unmop_tensorUnit, Functor.comp_obj, unmop_hom_rightUnitor,
      compWhiskerRight_val, leftUnitor_hom_val, Functor.whiskerRight_app,
      Functor.rightUnitor_hom_app, comp_val, compAssoc_hom_val, compWhiskerLeft_val,
      idComp_hom_val, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Functor.leftUnitor_hom_app]
    rw [H.toFunctor.map_id (F.unmop.toFunctor.obj x)]
    -- The remaining components are identities of the underlying functors; `change` states them
    -- as composites in the target category, where `Category.comp_id`/`id_comp` apply.
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp]

section Components

attribute [local instance] dualPrecompositionAction

theorem dualPrecomposition_action_obj (F : D) (H : HOM) :
    mop F ⊙ₗ H = comp F H := rfl

theorem dualPrecomposition_action_hom_app {F F' : D} {H H' : HOM}
    (τ : F ⟶ F') (σ : H ⟶ H') (m : M) :
    ((τ.mop ⊙ₗₘ σ).val.app m) =
      H.toFunctor.map (τ.val.app m) ≫ σ.val.app (F'.toFunctor.obj m) := rfl

theorem dualPrecomposition_action_hom_app_alt {F F' : D} {H H' : HOM}
    (τ : F ⟶ F') (σ : H ⟶ H') (m : M) :
    ((τ.mop ⊙ₗₘ σ).val.app m) =
      σ.val.app (F.toFunctor.obj m) ≫ H'.toFunctor.map (τ.val.app m) :=
  NatTrans.naturality σ.val (τ.val.app m)

theorem dualPrecomposition_action_assoc (F G : D) (H : HOM) :
    αₗ (mop F) (mop G) H = compAssoc F G H := rfl

theorem dualPrecomposition_action_unit (H : HOM) :
    λₗ[Dᴹᵒᵖ] H = idComp H := rfl

end Components


end
end
end TauCeti.ModuleFunctor

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction

namespace TauCeti.ModuleFunctor

public section

noncomputable section

variable {R C M N P : Type*} [Semiring R] [Category* C] [MonoidalCategory C]
  [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
  [Category* P] [Preadditive P] [Linear R P] [MonoidalLeftAction C P]

local notation "D" => ModuleFunctor R C M M
local notation "MN" => ModuleFunctor R C M N
local notation "MP" => ModuleFunctor R C M P

attribute [local instance] dualPrecompositionAction


@[local simp] private theorem dualPrecompose_actor_map {F G : Dᴹᵒᵖ} {B : Type*} [Category* B]
    [Preadditive B] [Linear R B] [MonoidalLeftAction C B]
    (τ : F ⟶ G) (H : ModuleFunctor R C M B) :
    τ ⊵ₗ H = compWhiskerRight H τ.unmop := rfl

@[local simp] private theorem dualPrecompose_module_map (F : Dᴹᵒᵖ) {B : Type*} [Category* B]
    [Preadditive B] [Linear R B] [MonoidalLeftAction C B]
    {H H' : ModuleFunctor R C M B} (σ : H ⟶ H') :
    F ⊴ₗ σ = compWhiskerLeft F.unmop σ := rfl

@[local simp] private theorem dualPrecompose_assoc (F G : Dᴹᵒᵖ) {B : Type*} [Category* B]
    [Preadditive B] [Linear R B] [MonoidalLeftAction C B] (H : ModuleFunctor R C M B) :
    αₗ F G H = compAssoc F.unmop G.unmop H := rfl

@[local simp] private theorem dualPrecompose_unit {B : Type*} [Category* B]
    [Preadditive B] [Linear R B] [MonoidalLeftAction C B] (H : ModuleFunctor R C M B) :
    λₗ[Dᴹᵒᵖ] H = idComp H := rfl

/-- Postcomposition by a scalar-linear equivariant functor, on the chosen module lineators. -/
abbrev dualPostcompose (K : ModuleFunctor R C N P) : MN ⥤ MP where
  obj H := comp H K
  map τ := compWhiskerRight K τ
  map_id _ := compWhiskerRight_id K
  map_comp τ σ := compWhiskerRight_comp K τ σ

/-- The lax left-linear structure of postcomposition by `K`, whose lineators are the inverse
associators of module-functor composition. -/
@[instance_reducible] def dualPostcomposeLax (K : ModuleFunctor R C N P) :
    (dualPostcompose (M := M) K).LaxLeftLinear Dᴹᵒᵖ where
  μₗ F H := (compAssoc F.unmop H K).inv
  μₗ_naturality_left τ H := by
    ext x
    simp only [Functor.comp_obj, dualPrecompose_actor_map, comp_val, compWhiskerRight_val,
      compAssoc_inv_val, NatTrans.comp_app, Functor.whiskerRight_app, Functor.comp_map,
      Functor.associator_inv_app, Functor.whiskerRight_twice, Iso.inv_hom_id_assoc,
      Category.comp_id]
    exact Category.comp_id _
  μₗ_naturality_right F {_ _} σ := by
    ext x
    simp only [Functor.comp_obj, dualPrecompose_module_map, comp_val, compWhiskerLeft_val,
      compWhiskerRight_val, compAssoc_inv_val, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_inv_app]
    -- The identity components come from the composite module functor and are matched only up
    -- to unfolding `comp`, hence `erw`.
    erw [Category.comp_id, Category.id_comp]
  μₗ_associativity F G H := by
    ext x
    simp only [Functor.comp_obj, unmop_tensorObj, dualPrecompose_assoc, comp_val,
      compAssoc_inv_val, compWhiskerRight_val, compAssoc_hom_val, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      dualPrecompose_module_map, compWhiskerLeft_val, Functor.whiskerLeft_app]
    rw [K.toFunctor.map_id (H.toFunctor.obj (G.unmop.toFunctor.obj
      (F.unmop.toFunctor.obj x)))]
    -- The remaining components are identities of the underlying functors; `change` states them
    -- as composites in the target category, where `Category.comp_id`/`id_comp` apply.
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.comp_id]
  μₗ_unitality H := by
    ext x
    simp only [Functor.comp_obj, dualPrecompose_unit, idComp_hom_val,
      Functor.leftUnitor_hom_app, unmop_tensorUnit, comp_val, compAssoc_inv_val,
      compWhiskerRight_val, NatTrans.comp_app, Functor.associator_inv_app,
      Functor.whiskerRight_app]
    rw [K.toFunctor.map_id (H.toFunctor.obj x)]
    -- The remaining components are identities of the underlying functors; `change` states them
    -- as composites in the target category, where `Category.comp_id`/`id_comp` apply.
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp]

/-- Postcomposition by `K` is left linear for the precomposition action: its lax lineators are
isomorphisms. -/
@[instance_reducible] def dualPostcomposeLeftLinear (K : ModuleFunctor R C N P) :
    (dualPostcompose (M := M) K).LeftLinear Dᴹᵒᵖ := by
  letI := dualPostcomposeLax (M := M) K
  letI (F : Dᴹᵒᵖ) (H : MN) : IsIso (Functor.LaxLeftLinear.μₗ (dualPostcompose K) F H) :=
    (compAssoc F.unmop H K).isIso_inv
  exact Functor.LeftLinear.ofLaxLeftLinear (dualPostcompose K)


theorem dualPostcompose_μₗ (K : ModuleFunctor R C N P) (F : Dᴹᵒᵖ) (H : MN) :
    letI := dualPostcomposeLeftLinear (M := M) K
    Functor.LaxLeftLinear.μₗ (dualPostcompose K) F H = (compAssoc F.unmop H K).inv := by
  let _ := dualPostcomposeLax (M := M) K
  let _ (F : Dᴹᵒᵖ) (H : MN) : IsIso (Functor.LaxLeftLinear.μₗ (dualPostcompose K) F H) :=
    (compAssoc F.unmop H K).isIso_inv
  exact Functor.LeftLinear.ofLaxLeftLinear_μₗ (dualPostcompose K) F H

theorem dualPostcompose_δₗ (K : ModuleFunctor R C N P) (F : Dᴹᵒᵖ) (H : MN) :
    letI := dualPostcomposeLeftLinear (M := M) K
    Functor.OplaxLeftLinear.δₗ (dualPostcompose K) F H = (compAssoc F.unmop H K).hom := by
  let _ := dualPostcomposeLax (M := M) K
  let _ (F : Dᴹᵒᵖ) (H : MN) : IsIso (Functor.LaxLeftLinear.μₗ (dualPostcompose K) F H) :=
    (compAssoc F.unmop H K).isIso_inv
  exact (Functor.LeftLinear.ofLaxLeftLinear_δₗ (dualPostcompose K) F H).trans
    (IsIso.inv_eq_of_hom_inv_id (compAssoc F.unmop H K).inv_hom_id)

/-- A module natural transformation induces a transformation between postcomposition functors. -/
@[expose] def dualPostcomposeMap {K K' : ModuleFunctor R C N P} (κ : K ⟶ K') :
    dualPostcompose (M := M) K ⟶ dualPostcompose (M := M) K' where
  app H := compWhiskerLeft H κ
  naturality {_ _} σ := compWhiskerLeft_comp_compWhiskerRight σ κ |>.symm

theorem dualPostcomposeMap_leftLinear {K K' : ModuleFunctor R C N P} (κ : K ⟶ K') :
    letI := dualPostcomposeLeftLinear (M := M) K
    letI := dualPostcomposeLeftLinear (M := M) K'
    NatTrans.IsLeftLinear (dualPostcomposeMap (M := M) κ) Dᴹᵒᵖ := by
  let _ := dualPostcomposeLeftLinear (M := M) K
  let _ := dualPostcomposeLeftLinear (M := M) K'
  constructor
  intro F H
  rw [dualPostcompose_μₗ, dualPostcompose_μₗ]
  -- Unfold the action of `F` on `dualPostcomposeMap κ` to the whiskered transformation.
  change (compAssoc F.unmop H K).inv ≫ compWhiskerLeft (comp F.unmop H) κ =
    compWhiskerLeft F.unmop (compWhiskerLeft H κ) ≫ (compAssoc F.unmop H K').inv
  let a := compAssoc F.unmop H K
  let b := compAssoc F.unmop H K'
  have h : compWhiskerLeft (comp F.unmop H) κ ≫ b.hom =
      a.hom ≫ compWhiskerLeft F.unmop (compWhiskerLeft H κ) :=
    compAssoc_hom_naturality_right _ _ _ κ
  have h' := congrArg (fun p => a.inv ≫ p ≫ b.inv) h
  simpa only [Category.assoc, b.hom_inv_id, Category.comp_id, a.inv_hom_id_assoc] using h'


section Coherence

variable {Q S : Type*}
  [Category* Q] [Preadditive Q] [Linear R Q] [MonoidalLeftAction C Q]
  [Category* S] [Preadditive S] [Linear R S] [MonoidalLeftAction C S]

/-- Postcomposition by the identity module functor is isomorphic to the identity. -/
@[expose] def dualPostcomposeId :
    dualPostcompose (M := M) (id : ModuleFunctor R C N N) ≅ 𝟭 MN :=
  NatIso.ofComponents compId (fun σ => compId_hom_naturality _ σ)

/-- Iterated postcomposition compares with postcomposition by the composite module functor. -/
@[expose] def dualPostcomposeComp
    (K : ModuleFunctor R C N P) (L : ModuleFunctor R C P Q) :
    dualPostcompose (M := M) K ⋙ dualPostcompose (M := M) L ≅
      dualPostcompose (M := M) (comp K L) :=
  NatIso.ofComponents (fun H => compAssoc H K L) (fun σ => compAssoc_hom_naturality_left _ _ _ σ)

theorem dualPostcomposeId_hom_app (H : MN) :
    (dualPostcomposeId (R := R) (C := C) (M := M) (N := N)).hom.app H = (compId H).hom := rfl

theorem dualPostcomposeId_inv_app (H : MN) :
    (dualPostcomposeId (R := R) (C := C) (M := M) (N := N)).inv.app H = (compId H).inv := rfl

theorem dualPostcomposeComp_hom_app (K : ModuleFunctor R C N P)
    (L : ModuleFunctor R C P Q) (H : MN) :
    (dualPostcomposeComp (M := M) K L).hom.app H = (compAssoc H K L).hom := rfl

theorem dualPostcomposeComp_inv_app (K : ModuleFunctor R C N P)
    (L : ModuleFunctor R C P Q) (H : MN) :
    (dualPostcomposeComp (M := M) K L).inv.app H = (compAssoc H K L).inv := rfl

theorem dualPostcomposeId_hom_leftLinear :
    letI := dualPostcomposeLeftLinear (M := M) (id : ModuleFunctor R C N N)
    NatTrans.IsLeftLinear (dualPostcomposeId (R := R) (C := C) (M := M) (N := N)).hom Dᴹᵒᵖ := by
  let _ := dualPostcomposeLeftLinear (M := M) (id : ModuleFunctor R C N N)
  constructor
  intro F H
  rw [dualPostcompose_μₗ]
  ext x
  simp [dualPostcomposeId_hom_app]

theorem dualPostcomposeComp_hom_leftLinear (K : ModuleFunctor R C N P)
    (L : ModuleFunctor R C P Q) :
    letI := dualPostcomposeLeftLinear (M := M) K
    letI := dualPostcomposeLeftLinear (M := M) L
    letI := dualPostcomposeLeftLinear (M := M) (comp K L)
    NatTrans.IsLeftLinear (dualPostcomposeComp (M := M) K L).hom Dᴹᵒᵖ := by
  let _ := dualPostcomposeLeftLinear (M := M) K
  let _ := dualPostcomposeLeftLinear (M := M) L
  let _ := dualPostcomposeLeftLinear (M := M) (comp K L)
  constructor
  intro F H
  rw [Functor.LaxLeftLinear.comp_μₗ, dualPostcompose_μₗ, dualPostcompose_μₗ,
    dualPostcompose_μₗ]
  ext x
  simp only [dualPostcomposeComp_hom_app, Functor.comp_obj, Category.assoc, comp_val,
    compAssoc_inv_val, compAssoc_hom_val,
    compWhiskerRight_val, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Functor.whiskerRight_app, dualPrecompose_module_map,
    compWhiskerLeft_val, Functor.whiskerLeft_app]
  rw [L.toFunctor.map_id (K.toFunctor.obj (H.toFunctor.obj (F.unmop.toFunctor.obj x)))]
  simp only [Category.comp_id]

theorem dualPostcomposeId_inv_leftLinear :
    letI := dualPostcomposeLeftLinear (M := M) (id : ModuleFunctor R C N N)
    NatTrans.IsLeftLinear (dualPostcomposeId (R := R) (C := C) (M := M) (N := N)).inv Dᴹᵒᵖ := by
  let _ := dualPostcomposeLeftLinear (M := M) (id : ModuleFunctor R C N N)
  let _ := dualPostcomposeId_hom_leftLinear (R := R) (C := C) (M := M) (N := N)
  infer_instance

theorem dualPostcomposeComp_inv_leftLinear (K : ModuleFunctor R C N P)
    (L : ModuleFunctor R C P Q) :
    letI := dualPostcomposeLeftLinear (M := M) K
    letI := dualPostcomposeLeftLinear (M := M) L
    letI := dualPostcomposeLeftLinear (M := M) (comp K L)
    NatTrans.IsLeftLinear (dualPostcomposeComp (M := M) K L).inv Dᴹᵒᵖ := by
  let _ := dualPostcomposeLeftLinear (M := M) K
  let _ := dualPostcomposeLeftLinear (M := M) L
  let _ := dualPostcomposeLeftLinear (M := M) (comp K L)
  let _ := dualPostcomposeComp_hom_leftLinear (M := M) K L
  infer_instance


theorem dualPostcomposeComp_naturality_left {K K' : ModuleFunctor R C N P}
    (κ : K ⟶ K') (L : ModuleFunctor R C P Q) (H : MN) :
    (dualPostcompose (M := M) L).map ((dualPostcomposeMap (M := M) κ).app H) ≫
      (dualPostcomposeComp (M := M) K' L).hom.app H =
    (dualPostcomposeComp (M := M) K L).hom.app H ≫
      (dualPostcomposeMap (M := M) (compWhiskerRight L κ)).app H :=
  compAssoc_hom_naturality_middle H K L κ

theorem dualPostcomposeComp_naturality_right (K : ModuleFunctor R C N P)
    {L L' : ModuleFunctor R C P Q} (υ : L ⟶ L') (H : MN) :
    (dualPostcomposeMap (M := M) υ).app ((dualPostcompose (M := M) K).obj H) ≫
      (dualPostcomposeComp (M := M) K L').hom.app H =
    (dualPostcomposeComp (M := M) K L).hom.app H ≫
      (dualPostcomposeMap (M := M) (compWhiskerLeft K υ)).app H :=
  compAssoc_hom_naturality_right H K L υ

theorem dualPostcompose_left_unit (K : ModuleFunctor R C N P) (H : MN) :
    (dualPostcomposeComp (M := M) (id : ModuleFunctor R C N N) K).hom.app H ≫
      (dualPostcomposeMap (M := M) (idComp K).hom).app H =
    (dualPostcompose (M := M) K).map
      ((dualPostcomposeId (R := R) (C := C) (M := M) (N := N)).hom.app H) :=
  compAssoc_triangle H K

theorem dualPostcompose_right_unit (K : ModuleFunctor R C N P) (H : MN) :
    (dualPostcomposeComp (M := M) K (id : ModuleFunctor R C P P)).hom.app H ≫
      (dualPostcomposeMap (M := M) (compId K).hom).app H =
    (dualPostcomposeId (R := R) (C := C) (M := M) (N := P)).hom.app
      ((dualPostcompose K).obj H) := by
  ext x
  simp [dualPostcomposeComp_hom_app, dualPostcomposeId_hom_app, dualPostcomposeMap, dualPostcompose]

theorem dualPostcompose_associativity (K : ModuleFunctor R C N P)
    (L : ModuleFunctor R C P Q) (J : ModuleFunctor R C Q S) (H : MN) :
    (dualPostcompose (M := M) J).map ((dualPostcomposeComp (M := M) K L).hom.app H) ≫
      (dualPostcomposeComp (M := M) (comp K L) J).hom.app H ≫
      (dualPostcomposeMap (M := M) (compAssoc K L J).hom).app H =
    (dualPostcomposeComp (M := M) L J).hom.app ((dualPostcompose K).obj H) ≫
      (dualPostcomposeComp (M := M) K (comp L J)).hom.app H :=
  compAssoc_pentagon H K L J



theorem dualPostcomposeMap_id (K : ModuleFunctor R C N P) :
    dualPostcomposeMap (M := M) (𝟙 K) = 𝟙 (dualPostcompose (M := M) K) := by
  apply NatTrans.ext
  funext H
  exact compWhiskerLeft_id H

theorem dualPostcomposeMap_comp {K K' K'' : ModuleFunctor R C N P}
    (κ : K ⟶ K') (υ : K' ⟶ K'') :
    dualPostcomposeMap (M := M) (κ ≫ υ) =
      dualPostcomposeMap (M := M) κ ≫ dualPostcomposeMap (M := M) υ := by
  apply NatTrans.ext
  funext H
  exact compWhiskerLeft_comp H κ υ

theorem dualPostcompose_μₗ_val_app
    (K : ModuleFunctor R C N P) (F : Dᴹᵒᵖ) (H : MN) (x : M) :
    letI := dualPostcomposeLeftLinear (M := M) K
    (Functor.LaxLeftLinear.μₗ (dualPostcompose K) F H).val.app x =
      𝟙 (K.toFunctor.obj (H.toFunctor.obj (F.unmop.toFunctor.obj x))) := by
  rw [dualPostcompose_μₗ]
  rfl

theorem dualPostcompose_δₗ_val_app
    (K : ModuleFunctor R C N P) (F : Dᴹᵒᵖ) (H : MN) (x : M) :
    letI := dualPostcomposeLeftLinear (M := M) K
    (Functor.OplaxLeftLinear.δₗ (dualPostcompose K) F H).val.app x =
      𝟙 (K.toFunctor.obj (H.toFunctor.obj (F.unmop.toFunctor.obj x))) := by
  dsimp only
  rw [dualPostcompose_δₗ]
  rfl


end Coherence



end
end
end TauCeti.ModuleFunctor

