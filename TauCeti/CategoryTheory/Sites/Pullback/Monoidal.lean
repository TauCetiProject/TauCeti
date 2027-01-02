/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Pullback
public import TauCeti.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.Monoidal
public import TauCeti.CategoryTheory.Sites.Pullback

/-!
# Monoidal structure of sheaf pushforward and pullback

Let `A` be a monoidal category and `u : (C, J) ⥤ (D, K)` a continuous functor between sites.
Equip `Sheaf J A` and `Sheaf K A` with the tensor product obtained by sheafifying the sectionwise
tensor product (`CategoryTheory.Sheaf.monoidalCategory`). The pushforward
`u_* = u.sheafPushforwardContinuous A J K` is the sheafification of the restriction of underlying
presheaves along `u`, so it is lax monoidal: its tensor map `u_* F ⊗ u_* G ⟶ u_* (F ⊗ G)` is
induced by `Sheaf.toTensorObj F G` restricted along `u`, and its unit map by `Sheaf.toTensorUnit`.
When `u_*` has a left adjoint, the pullback `u^* = u.sheafPullback A J K`, Mathlib's
`Adjunction.leftAdjointOplaxMonoidal` makes `u^*` oplax monoidal, with tensor comparison
`u^* (F ⊗ G) ⟶ u^* F ⊗ u^* G` adjoint to the units of `u^* ⊣ u_*` followed by the tensor map of
`u_*`.

## Main declarations

* `CategoryTheory.Functor.sheafPushforwardContinuousLaxMonoidal`: the lax monoidal structure on
  `u.sheafPushforwardContinuous A J K`, whose tensor and unit maps are characterised by
  `CategoryTheory.Functor.toTensorObj_comp_sheafPushforwardContinuous_μ_hom` and
  `CategoryTheory.Functor.toTensorUnit_comp_sheafPushforwardContinuous_ε_hom`.
* `CategoryTheory.Functor.sheafPullbackOplaxMonoidal`: the oplax monoidal structure on
  `u.sheafPullback A J K`, the left adjoint of the lax monoidal pushforward.
* `CategoryTheory.Functor.toTensorObj_app_comp_unit_app_comp_sheafPullback_δ_app`: on sections,
  the tensor comparison of `u^*` sends the image of `F.obj ⊗ G.obj` under the unit of
  `u^* ⊣ u_*` to the tensor product of the units.
* `CategoryTheory.Functor.toTensorUnit_app_comp_unit_app_comp_sheafPullback_η_app`: the same
  sections formula for the unit comparison of `u^*`.
* `CategoryTheory.Functor.sheafPullback_η_comp_tensorUnitIsoConstantSheaf_hom`: the unit
  comparison of `u^*` is the comparison of constant sheaves.
* `CategoryTheory.Functor.isMonoidal_sheafPushforwardContinuousComp'_hom`: the composition
  isomorphism `v_* ⋙ u_* ≅ (u ⋙ v)_*` is monoidal.
* `CategoryTheory.Functor.sheafPullbackComp'_inv_app_tensorUnit_comp_η`,
  `CategoryTheory.Functor.sheafPullbackComp'_inv_app_tensor_comp_δ`: the composition isomorphism
  `u^* ⋙ v^* ≅ (u ⋙ v)^*` is compatible with the unit and tensor comparisons.
-/

public section

open CategoryTheory Opposite MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Functor

attribute [local instance] Sheaf.monoidalCategory

variable {C D : Type*} [Category* C] [Category* D] (u : C ⥤ D) (A : Type*) [Category* A]
  [MonoidalCategory A] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [HasWeakSheafify J A] [HasWeakSheafify K A] [(J.W (A := A)).IsMonoidal]
  [(K.W (A := A)).IsMonoidal] [u.IsContinuous J K]

/-- The lax monoidal structure on the restriction along `u` of underlying presheaves of sheaves,
transported from the composite of the lax monoidal `sheafToPresheaf K A` with the strict monoidal
restriction along `u.op`. It is the auxiliary structure from which
`sheafPushforwardContinuousLaxMonoidal` is obtained by sheafifying. -/
@[instance_reducible]
noncomputable def sheafPushforwardContinuousCompSheafToPresheafLaxMonoidal :
    letI := (sheafificationAdjunction K A).rightAdjointLaxMonoidal
    (u.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A).LaxMonoidal :=
  letI := (sheafificationAdjunction K A).rightAdjointLaxMonoidal
  Functor.LaxMonoidal.transport (u.sheafPushforwardContinuousCompSheafToPresheafIso A J K).symm

/-- The pushforward of sheaves along `u` is lax monoidal. On underlying presheaves it is the
restriction along `u`, which is strict monoidal, and `sheafToPresheaf J A` is lax monoidal as the
right adjoint of the monoidal sheafification; sheafifying again recovers `u_*` through
`sheafificationIso`. Its tensor and unit maps are characterised by
`toTensorObj_comp_sheafPushforwardContinuous_μ_hom` and
`toTensorUnit_comp_sheafPushforwardContinuous_ε_hom`. -/
noncomputable instance sheafPushforwardContinuousLaxMonoidal :
    (u.sheafPushforwardContinuous A J K).LaxMonoidal :=
  letI := sheafPushforwardContinuousCompSheafToPresheafLaxMonoidal u A J K
  Functor.LaxMonoidal.transport (F := (u.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A) ⋙
      presheafToSheaf J A) (associator _ _ _ ≪≫
    isoWhiskerLeft _ (sheafificationNatIso J A).symm ≪≫ rightUnitor _)

/-- The tensor map of the pushforward of sheaves along `u` restricts along `Sheaf.toTensorObj` to
the restriction of `Sheaf.toTensorObj` along `u`; by `Sheaf.tensorObj_hom_ext` this characterises
it. -/
@[reassoc]
lemma toTensorObj_comp_sheafPushforwardContinuous_μ_hom (F G : Sheaf K A) :
    Sheaf.toTensorObj ((u.sheafPushforwardContinuous A J K).obj F)
        ((u.sheafPushforwardContinuous A J K).obj G) ≫
      (μ (u.sheafPushforwardContinuous A J K) F G).hom =
    Functor.whiskerLeft u.op (Sheaf.toTensorObj F G) := by
  let := (sheafificationAdjunction K A).rightAdjointLaxMonoidal
  let := sheafPushforwardContinuousCompSheafToPresheafLaxMonoidal u A J K
  rw [sheafPushforwardContinuousLaxMonoidal, LaxMonoidal.transport_μ, comp_μ,
    sheafPushforwardContinuousCompSheafToPresheafLaxMonoidal, LaxMonoidal.transport_μ, comp_μ,
    sheafToPresheaf_μ_eq_toTensorObj]
  simp only [Iso.trans_inv, Iso.trans_hom, NatTrans.comp_app, associator_inv_app,
    associator_hom_app, isoWhiskerLeft_inv, isoWhiskerLeft_hom, whiskerLeft_app,
    rightUnitor_inv_app, rightUnitor_hom_app, Iso.symm_inv, Iso.symm_hom, sheafificationNatIso,
    NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, Category.id_comp, Category.comp_id]
  rw [Sheaf.toTensorObj_def, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom]
  -- Restriction along `u.op` is strict monoidal: its tensor map is the identity by definition.
  have hW : μ ((whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj u.op) F.obj G.obj = 𝟙 _ := (rfl)
  simp only [Monoidal.μIso_inv, comp_obj, ObjectProperty.ι_obj, whiskeringLeft_obj_obj,
    whiskeringLeft_obj_map, Category.assoc, map_comp, id_obj, Category.comp_id,
    tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, tensorHom_id, id_whiskerRight,
    Category.id_comp, Monoidal.δ_μ_assoc, ObjectProperty.FullSubcategory.comp_hom,
    sheafificationIso_inv_hom, isoSheafify_inv, sheafifyMap_sheafifyLift, toSheafify_sheafifyLift,
    sheafPushforwardContinuousCompSheafToPresheafIso, Iso.refl_hom, Iso.refl_inv]
  -- The identities are typed through `(u.sheafPushforwardContinuous A J K).obj F).obj`, which is
  -- `u.op ⋙ F.obj` only after unfolding `Functor.sheafPushforwardContinuous`.
  erw [id_tensorHom_id, Category.id_comp, hW, Category.id_comp, Category.comp_id]

/-- The unit map of the pushforward of sheaves along `u` restricts along `Sheaf.toTensorUnit` to
the restriction of `Sheaf.toTensorUnit` along `u`; by `Sheaf.tensorUnit_hom_ext` this
characterises it. -/
@[reassoc]
lemma toTensorUnit_comp_sheafPushforwardContinuous_ε_hom :
    Sheaf.toTensorUnit J A ≫ (ε (u.sheafPushforwardContinuous A J K)).hom =
      Functor.whiskerLeft u.op (Sheaf.toTensorUnit K A) := by
  let := (sheafificationAdjunction K A).rightAdjointLaxMonoidal
  let := sheafPushforwardContinuousCompSheafToPresheafLaxMonoidal u A J K
  rw [sheafPushforwardContinuousLaxMonoidal, LaxMonoidal.transport_ε, comp_ε,
    sheafPushforwardContinuousCompSheafToPresheafLaxMonoidal, LaxMonoidal.transport_ε, comp_ε,
    sheafToPresheaf_ε_eq_toTensorUnit]
  simp only [Iso.trans_hom, NatTrans.comp_app, associator_hom_app, isoWhiskerLeft_hom,
    whiskerLeft_app, rightUnitor_hom_app, Iso.symm_hom, sheafificationNatIso,
    NatIso.ofComponents_inv_app, Category.id_comp]
  rw [Sheaf.toTensorUnit_def, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom]
  -- Restriction along `u.op` is strict monoidal: its unit map is the identity by definition.
  have hW : ε ((whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj u.op) = 𝟙 _ := (rfl)
  simp only [Monoidal.εIso_inv, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    sheafificationIso_inv_hom, isoSheafify_inv, hW, Category.id_comp, whiskeringLeft_obj_map,
    sheafPushforwardContinuousCompSheafToPresheafIso, Iso.refl_inv]
  rw [← Category.assoc (η (presheafToSheaf J A)).hom, ← ObjectProperty.FullSubcategory.comp_hom,
    Monoidal.η_ε]
  have hU := (sheafificationAdjunction J A).unit.naturality
    (u.op.whiskerLeft (Sheaf.toTensorUnit K A))
  simp only [id_obj, comp_obj, sheafificationAdjunction_unit_app, comp_map, id_map] at hU
  simp only [NatTrans.id_app, ObjectProperty.FullSubcategory.id_hom, Category.id_comp]
  -- The identities are typed through `(u.sheafPushforwardContinuous A J K).obj _`, and `hU`
  -- through `presheafToSheaf J A` composed with `sheafToPresheaf J A`: these agree with the goal
  -- only after unfolding `Functor.sheafPushforwardContinuous` and `sheafToPresheaf`.
  erw [Category.comp_id, Category.comp_id, ← reassoc_of% hU, toSheafify_sheafifyLift,
    Category.comp_id]

variable [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]

/-- The pullback of sheaves along `u` is oplax monoidal, as the left adjoint of the lax monoidal
pushforward (`Adjunction.leftAdjointOplaxMonoidal`). -/
noncomputable instance sheafPullbackOplaxMonoidal : (u.sheafPullback A J K).OplaxMonoidal :=
  (u.sheafAdjunctionContinuous A J K).leftAdjointOplaxMonoidal

/-- The adjunction `u^* ⊣ u_*` is compatible with the oplax monoidal structure of the pullback and
the lax monoidal structure of the pushforward. -/
instance isMonoidal_sheafAdjunctionContinuous : (u.sheafAdjunctionContinuous A J K).IsMonoidal :=
  inferInstanceAs (letI := (u.sheafAdjunctionContinuous A J K).leftAdjointOplaxMonoidal
    (u.sheafAdjunctionContinuous A J K).IsMonoidal)

/-- Over `X : C`, the comparison `Sheaf.toTensorObj F G` followed by the unit of `u^* ⊣ u_*` at
`F ⊗ G` and the tensor comparison of `u^*` is the tensor product of the units at `F` and `G`
followed by `Sheaf.toTensorObj` over `u X`. -/
@[reassoc]
lemma toTensorObj_app_comp_unit_app_comp_sheafPullback_δ_app (F G : Sheaf J A) (X : C) :
    (Sheaf.toTensorObj F G).app (op X) ≫
        ((u.sheafAdjunctionContinuous A J K).unit.app (F ⊗ G)).hom.app (op X) ≫
          (δ (u.sheafPullback A J K) F G).hom.app (op (u.obj X)) =
      (((u.sheafAdjunctionContinuous A J K).unit.app F).hom.app (op X) ⊗ₘ
          ((u.sheafAdjunctionContinuous A J K).unit.app G).hom.app (op X)) ≫
        (Sheaf.toTensorObj _ _).app (op (u.obj X)) := by
  have h := congrArg (Sheaf.toTensorObj F G ≫ ·.hom)
    ((u.sheafAdjunctionContinuous A J K).unit_app_tensor_comp_map_δ F G)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ← Sheaf.toTensorObj_naturality_assoc] at h
  dsimp only [Functor.comp_obj] at h
  rw [toTensorObj_comp_sheafPushforwardContinuous_μ_hom] at h
  have h' := congr_app h (op X)
  simp only [NatTrans.comp_app] at h'
  -- `h'` is the goal up to definitional unfolding: the sections of `u_* (u^* F ⊗ u^* G)` over `X`
  -- are those of `u^* F ⊗ u^* G` over `u X` (`Functor.sheafPushforwardContinuous`), and tensor
  -- products and whiskerings of natural transformations are computed objectwise.
  exact h'

/-- Over `X : C`, the comparison `Sheaf.toTensorUnit J A` followed by the unit of `u^* ⊣ u_*` at
`𝟙_ (Sheaf J A)` and the unit comparison of `u^*` is `Sheaf.toTensorUnit K A` over `u X`. -/
@[reassoc]
lemma toTensorUnit_app_comp_unit_app_comp_sheafPullback_η_app (X : C) :
    (Sheaf.toTensorUnit J A).app (op X) ≫
        ((u.sheafAdjunctionContinuous A J K).unit.app (𝟙_ (Sheaf J A))).hom.app (op X) ≫
          (η (u.sheafPullback A J K)).hom.app (op (u.obj X)) =
      (Sheaf.toTensorUnit K A).app (op (u.obj X)) := by
  have h := congrArg (Sheaf.toTensorUnit J A ≫ ·.hom)
    (u.sheafAdjunctionContinuous A J K).unit_app_unit_comp_map_η
  rw [ObjectProperty.FullSubcategory.comp_hom,
    toTensorUnit_comp_sheafPushforwardContinuous_ε_hom] at h
  -- As for `δ`, `h` is the goal up to definitional unfolding of the sections of `u_*`.
  exact congr_app h (op X)

/-- The unit comparison `u^* 𝟙_ ⟶ 𝟙_` is the comparison `u^* (𝟙_ A)_J ⟶ (𝟙_ A)_K` of constant
sheaves (`sheafPullbackConstantSheafHom`), through the identification of the units with constant
sheaves (`Sheaf.tensorUnitIsoConstantSheaf`). -/
@[reassoc]
lemma sheafPullback_η_comp_tensorUnitIsoConstantSheaf_hom :
    η (u.sheafPullback A J K) ≫ (Sheaf.tensorUnitIsoConstantSheaf K A).hom =
      (u.sheafPullback A J K).map (Sheaf.tensorUnitIsoConstantSheaf J A).hom ≫
        u.sheafPullbackConstantSheafHom A J K (𝟙_ A) := by
  let adj := u.sheafAdjunctionContinuous A J K
  -- The transpose of the comparison of constant sheaves, read on the constant presheaf `𝟙_ A`.
  have hc : toSheafify J ((const Cᵒᵖ).obj (𝟙_ A)) ≫
      (adj.homEquiv _ _ (u.sheafPullbackConstantSheafHom A J K (𝟙_ A))).hom =
      u.op.whiskerLeft (toSheafify K ((const Dᵒᵖ).obj (𝟙_ A))) := by
    rw [← u.homEquiv_sheafPullbackConstantSheafHom A J K (𝟙_ A), Adjunction.comp_homEquiv,
      Equiv.trans_apply, (sheafificationAdjunction J A).homEquiv_unit,
      sheafificationAdjunction_unit_app, ObjectProperty.ι_map]
  refine (adj.homEquiv _ _).injective (Sheaf.tensorUnit_hom_ext ?_)
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left, adj.homEquiv_unit,
    adj.unit_app_unit_comp_map_η, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom,
    toTensorUnit_comp_sheafPushforwardContinuous_ε_hom_assoc,
    Sheaf.toTensorUnit_comp_tensorUnitIsoConstantSheaf_hom_hom_assoc]
  -- On underlying presheaves `u_*` is the restriction along `u`, by the definition of
  -- `Functor.sheafPushforwardContinuous`, so both sides are the restriction of `toSheafify K _`.
  exact ((whiskerLeft_comp u.op _ _).symm.trans (congrArg _
    (Sheaf.toTensorUnit_comp_tensorUnitIsoConstantSheaf_hom_hom K A))).trans hc.symm

section Comp

variable {E : Type*} [Category* E] {u} {v : D ⥤ E} {uv : C ⥤ E} (e : u ⋙ v ≅ uv)
  (L : GrothendieckTopology E) [HasWeakSheafify L A] [(L.W (A := A)).IsMonoidal]
  [v.IsContinuous K L] [uv.IsContinuous J L]

omit [(u.sheafPushforwardContinuous A J K).IsRightAdjoint] in
/-- For `e : u ⋙ v ≅ uv`, the isomorphism `v_* ⋙ u_* ≅ uv_*` of pushforwards of sheaves, given by
restriction along `e`, is monoidal. -/
instance isMonoidal_sheafPushforwardContinuousComp'_hom :
    NatTrans.IsMonoidal (sheafPushforwardContinuousComp' e A J K L).hom where
  unit := by
    refine Sheaf.tensorUnit_hom_ext ?_
    rw [comp_ε, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom]
    ext X
    have hu := congr_app (toTensorUnit_comp_sheafPushforwardContinuous_ε_hom u A J K) X
    have hv := congr_app (toTensorUnit_comp_sheafPushforwardContinuous_ε_hom v A K L)
      (op (u.obj X.unop))
    have huv := congr_app (toTensorUnit_comp_sheafPushforwardContinuous_ε_hom uv A J L) X
    have he := (Sheaf.toTensorUnit L A).naturality (e.inv.app X.unop).op
    simp only [Monoidal.tensorUnit_obj, NatTrans.comp_app, whiskerLeft_app, op_obj, comp_obj,
      Monoidal.tensorUnit_map, Category.id_comp, Category.assoc,
      sheafPushforwardContinuous_map_hom_app, sheafPushforwardContinuousComp'_hom_app_hom_app]
      at hu hv huv he ⊢
    rw [reassoc_of% hu, huv]
    -- The sections of `u_* F` over `X` are those of `F` over `u X`, by definition.
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hv)).trans he.symm
  tensor F G := by
    refine Sheaf.tensorObj_hom_ext ?_
    rw [comp_μ, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.comp_hom]
    ext X
    have hu := congr_app (toTensorObj_comp_sheafPushforwardContinuous_μ_hom u A J K
      ((v.sheafPushforwardContinuous A K L).obj F) ((v.sheafPushforwardContinuous A K L).obj G)) X
    have hv := congr_app (toTensorObj_comp_sheafPushforwardContinuous_μ_hom v A K L F G)
      (op (u.obj X.unop))
    have huv := congr_app (toTensorObj_comp_sheafPushforwardContinuous_μ_hom uv A J L F G) X
    have he := (Sheaf.toTensorObj F G).naturality (e.inv.app X.unop).op
    have hn := congr_app (Sheaf.toTensorObj_naturality
      ((sheafPushforwardContinuousComp' e A J K L).hom.app F)
      ((sheafPushforwardContinuousComp' e A J K L).hom.app G)) X
    simp only [CategoryTheory.Monoidal.tensorObj_obj, NatTrans.comp_app, whiskerLeft_app, op_obj,
      comp_obj, CategoryTheory.Monoidal.tensorObj_map, Monoidal.tensorHom_app, Category.assoc,
      sheafPushforwardContinuous_map_hom_app, sheafPushforwardContinuousComp'_hom_app_hom_app]
      at hu hv huv he hn ⊢
    rw [reassoc_of% hu, ← reassoc_of% hn, huv]
    -- The sections of `u_* F` over `X` are those of `F` over `u X`, by definition.
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hv)).trans he.symm

variable [(v.sheafPushforwardContinuous A K L).IsRightAdjoint]
  [(uv.sheafPushforwardContinuous A J L).IsRightAdjoint]

/-- The composition isomorphism `uv^* ≅ u^* ⋙ v^*` is compatible with the unit comparisons. -/
@[reassoc]
lemma sheafPullbackComp'_inv_app_tensorUnit_comp_η :
    (sheafPullbackComp' e A J K L).inv.app (𝟙_ _) ≫
        η (u.sheafPullback A J K ⋙ v.sheafPullback A K L) = η (uv.sheafPullback A J L) :=
  Adjunction.app_tensorUnit_comp_η_of_conjugateEquiv _ _
    (conjugateEquiv_sheafPullbackComp'_inv e A J K L) NatTrans.IsMonoidal.unit

/-- The composition isomorphism `uv^* ≅ u^* ⋙ v^*` is compatible with the tensor comparisons. -/
@[reassoc]
lemma sheafPullbackComp'_inv_app_tensor_comp_δ (F G : Sheaf J A) :
    (sheafPullbackComp' e A J K L).inv.app (F ⊗ G) ≫
        δ (u.sheafPullback A J K ⋙ v.sheafPullback A K L) F G =
      δ (uv.sheafPullback A J L) F G ≫
        ((sheafPullbackComp' e A J K L).inv.app F ⊗ₘ (sheafPullbackComp' e A J K L).inv.app G) :=
  Adjunction.app_tensor_comp_δ_of_conjugateEquiv _ _
    (conjugateEquiv_sheafPullbackComp'_inv e A J K L) F G (NatTrans.IsMonoidal.tensor _ _)

end Comp

end CategoryTheory.Functor
