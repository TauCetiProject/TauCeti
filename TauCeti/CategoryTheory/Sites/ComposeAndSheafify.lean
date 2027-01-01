/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Pullback
import TauCeti.CategoryTheory.Sites.PushforwardSheafCompose

/-!
# Sheafified postcomposition commutes with sheaf pullback

Let `G : A ⥤ B` be a left adjoint, with right adjoint `R`, and let `Φ : C ⥤ D` be a continuous
functor from a site `(C, J)` to a site `(D, K)` whose sheaf pushforwards `Φ_*` admit left adjoints
`Φ^*` for both coefficient categories. The sheafified composite with `G`,
`Sheaf.composeAndSheafify J G`, commutes with the sheaf pullback `Φ^*`
(`CategoryTheory.Functor.composeAndSheafifyCompSheafPullbackIso`). Both composites are left
adjoint to the composite of `Φ_*` and `sheafCompose R`, which act by composition of presheaves on
different sides and so commute on the nose; the isomorphism is the uniqueness of left adjoints.
It is characterized by its compatibility with the units of the two adjunctions
(`CategoryTheory.Functor.unit_composeAndSheafifyCompSheafPullbackIso_hom_app`).

When `G` maps sheaves to sheaves (`J.HasSheafCompose G`), the sheafified composite with `G`
agrees with `sheafCompose J G` (`CategoryTheory.Sheaf.composeAndSheafifyIsoSheafCompose`).
If the unit of `G ⊣ R` is invertible on the values of a sheaf `F`, then so is the unit of the
sheafified adjunction at `F` (`CategoryTheory.Sheaf.isIso_adjunction_unit_app_of_isIso`).
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} (Φ : C ⥤ D) [Φ.IsContinuous J K] {A B : Type*} [Category* A]
  [Category* B] {G : A ⥤ B} {R : B ⥤ A} (adj : G ⊣ R) [HasWeakSheafify J B]
  [HasWeakSheafify K B] [J.HasSheafCompose R] [K.HasSheafCompose R]
  [(Φ.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [(Φ.sheafPushforwardContinuous B J K).IsRightAdjoint]

/-- The sheafified composite with a left adjoint `G` commutes with the sheaf pullback along a
continuous functor `Φ`. Both composites are left adjoint to the composite of `sheafCompose R` and
the sheaf pushforward `Φ_*`, which act by composition of presheaves and so commute. -/
noncomputable def composeAndSheafifyCompSheafPullbackIso :
    Sheaf.composeAndSheafify J G ⋙ Φ.sheafPullback B J K ≅
      Φ.sheafPullback A J K ⋙ Sheaf.composeAndSheafify K G :=
  ((Sheaf.adjunction J adj).comp (Φ.sheafAdjunctionContinuous B J K)).leftAdjointUniq
    (((Φ.sheafAdjunctionContinuous A J K).comp (Sheaf.adjunction K adj)).ofNatIsoRight
      (Φ.sheafComposeCompSheafPushforwardContinuousIso R J K))

/-- `composeAndSheafifyCompSheafPullbackIso` is compatible with the units of the two adjunctions
`Φ^* ∘ G ⊣ R ∘ Φ_*` and `G ∘ Φ^* ⊣ Φ_* ∘ R`, whose right adjoints agree. -/
@[reassoc]
lemma unit_composeAndSheafifyCompSheafPullbackIso_hom_app (F : Sheaf J A) :
    ((Sheaf.adjunction J adj).comp (Φ.sheafAdjunctionContinuous B J K)).unit.app F ≫
        (Φ.sheafPushforwardContinuous B J K ⋙ sheafCompose J R).map
          ((Φ.composeAndSheafifyCompSheafPullbackIso adj).hom.app F) =
      ((Φ.sheafAdjunctionContinuous A J K).comp (Sheaf.adjunction K adj)).unit.app F := by
  rw [composeAndSheafifyCompSheafPullbackIso, Adjunction.unit_leftAdjointUniq_hom_app,
    Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
    sheafComposeCompSheafPushforwardContinuousIso_hom_app]
  exact Category.comp_id _

end CategoryTheory.Functor

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) {A B : Type*} [Category* A]
  [Category* B] (G : A ⥤ B) [HasWeakSheafify J B] [J.HasSheafCompose G]

/-- When the sectionwise composite with `G` of a sheaf is already a sheaf, the sheafified
composite `Sheaf.composeAndSheafify J G` agrees with `sheafCompose J G`, through the counit of
the sheafification adjunction, which is an isomorphism on sheaves. This uses that
`(composeAndSheafify J G).obj F` is by definition the sheafification of the presheaf underlying
`(sheafCompose J G).obj F`. -/
noncomputable def composeAndSheafifyIsoSheafCompose : composeAndSheafify J G ≅ sheafCompose J G :=
  NatIso.ofComponents
    (fun F ↦ asIso ((sheafificationAdjunction J B).counit.app ((sheafCompose J G).obj F)))
    fun f ↦ (sheafificationAdjunction J B).counit.naturality ((sheafCompose J G).map f)

/-- The component of `composeAndSheafifyIsoSheafCompose` at `F` is the counit of the
sheafification adjunction at `(sheafCompose J G).obj F`. -/
@[simp]
lemma composeAndSheafifyIsoSheafCompose_hom_app (F : Sheaf J A) :
    (composeAndSheafifyIsoSheafCompose J G).hom.app F =
      (sheafificationAdjunction J B).counit.app ((sheafCompose J G).obj F) :=
  (rfl)

section Unit

open Limits

universe v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {A B : Type*} [Category* A]
  [Category* B] {G : A ⥤ B} {R : B ⥤ A} (adj : G ⊣ R) [HasWeakSheafify J B]
  [J.HasSheafCompose R]

/-- **A sheaf on which the unit is invertible is unchanged by `G` and `R`.** If the unit of
`G ⊣ R` is an isomorphism at every section of a sheaf `F`, and `R` reflects limits, then the unit
`F ⟶ R ∘ sheafify (F ⋙ G)` of the induced adjunction on sheaves is an isomorphism: the presheaf
`F ⋙ G` is already a sheaf, as its composite with `R` is isomorphic to `F`. -/
theorem isIso_adjunction_unit_app_of_isIso [ReflectsLimitsOfSize.{v, max v u} R]
    (F : Sheaf J A) (hF : ∀ U, IsIso (adj.unit.app (F.obj.obj U))) :
    IsIso ((Sheaf.adjunction J adj).unit.app F) := by
  have : IsIso ((adj.whiskerRight Cᵒᵖ).unit.app F.obj) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro U
    simpa using hF U
  have hFG : Presheaf.IsSheaf J (F.obj ⋙ G) := Presheaf.isSheaf_of_isSheaf_comp J _ R
    ((Presheaf.isSheaf_of_iso_iff (asIso ((adj.whiskerRight Cᵒᵖ).unit.app F.obj))).mp F.property)
  have := isIso_toSheafify J hFG
  have : IsIso ((sheafToPresheaf J A).map ((Sheaf.adjunction J adj).unit.app F)) := by
    rw [ObjectProperty.ι_map, Sheaf.adjunction_unit_app_hom]
    infer_instance
  exact isIso_of_reflects_iso _ (sheafToPresheaf J A)

end Unit

end CategoryTheory.Sheaf
