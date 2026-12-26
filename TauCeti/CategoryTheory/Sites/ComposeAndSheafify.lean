/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Pullback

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

For any `G` that maps sheaves to sheaves on both sites, not necessarily a left adjoint, `Φ_*`
commutes with composition with `G` (`CategoryTheory.Functor.sheafPushforwardCompSheafComposeIso`).
The mate of this isomorphism is a comparison between `Φ^*` of the composite with `G` and the
composite of `Φ^*` with `G` (`CategoryTheory.Functor.sheafComposeCompSheafPullback`). It is the
morphism adjoint to the image under `G` of `F ⟶ Φ_* Φ^* F`
(`CategoryTheory.Functor.unit_app_comp_sheafComposeCompSheafPullback_app`), and need not be an
isomorphism.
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
      (Iso.refl _))

/-- `composeAndSheafifyCompSheafPullbackIso` is compatible with the units of the two adjunctions
`Φ^* ∘ G ⊣ R ∘ Φ_*` and `G ∘ Φ^* ⊣ Φ_* ∘ R`, whose right adjoints agree. -/
@[reassoc]
lemma unit_composeAndSheafifyCompSheafPullbackIso_hom_app (F : Sheaf J A) :
    ((Sheaf.adjunction J adj).comp (Φ.sheafAdjunctionContinuous B J K)).unit.app F ≫
        (Φ.sheafPushforwardContinuous B J K ⋙ sheafCompose J R).map
          ((Φ.composeAndSheafifyCompSheafPullbackIso adj).hom.app F) =
      ((Φ.sheafAdjunctionContinuous A J K).comp (Sheaf.adjunction K adj)).unit.app F := by
  rw [composeAndSheafifyCompSheafPullbackIso, Adjunction.unit_leftAdjointUniq_hom_app]
  -- The unit of `ofNatIsoRight` along `Iso.refl _` is the original unit followed by an identity.
  exact (NatTrans.congr_app (Adjunction.ofNatIsoRight_unit _ _) F).trans (Category.comp_id _)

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

end CategoryTheory.Sheaf

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} (Φ : C ⥤ D) [Φ.IsContinuous J K] {A B : Type*} [Category* A]
  [Category* B] (G : A ⥤ B) [J.HasSheafCompose G] [K.HasSheafCompose G]

/-- The sheaf pushforward along a continuous functor `Φ` commutes with sectionwise composition with
`G`. On sections this is the identity. -/
def sheafPushforwardCompSheafComposeIso :
    Φ.sheafPushforwardContinuous A J K ⋙ sheafCompose J G ≅
      sheafCompose K G ⋙ Φ.sheafPushforwardContinuous B J K :=
  NatIso.ofComponents (fun F ↦ (fullyFaithfulSheafToPresheaf J _).preimageIso
    (associator Φ.op F.obj G)) fun _ ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦
      -- Both components of the isomorphism are identities by definition.
      (Category.comp_id _).trans (Category.id_comp _).symm

/-- On sections, `CategoryTheory.Functor.sheafPushforwardCompSheafComposeIso` is the identity. -/
@[simp]
lemma sheafPushforwardCompSheafComposeIso_hom_app_hom_app (F : Sheaf K A) (X : Cᵒᵖ) :
    ((Φ.sheafPushforwardCompSheafComposeIso (J := J) (K := K) G).hom.app F).hom.app X =
      𝟙 (G.obj (F.obj.obj (Φ.op.obj X))) :=
  (rfl)

/-- On sections, the inverse of `CategoryTheory.Functor.sheafPushforwardCompSheafComposeIso` is the
identity. -/
@[simp]
lemma sheafPushforwardCompSheafComposeIso_inv_app_hom_app (F : Sheaf K A) (X : Cᵒᵖ) :
    ((Φ.sheafPushforwardCompSheafComposeIso (J := J) (K := K) G).inv.app F).hom.app X =
      𝟙 (G.obj (F.obj.obj (Φ.op.obj X))) :=
  (rfl)

variable [(Φ.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [(Φ.sheafPushforwardContinuous B J K).IsRightAdjoint]

variable (J K) in
/-- The canonical morphism from the sheaf pullback of the sectionwise composite of a sheaf `F` with
`G` to the sectionwise composite of the sheaf pullback of `F` with `G`, as a natural transformation.
It is adjoint to the image under `G` of the unit `F ⟶ Φ_* Φ^* F`. -/
noncomputable def sheafComposeCompSheafPullback :
    sheafCompose J G ⋙ Φ.sheafPullback B J K ⟶ Φ.sheafPullback A J K ⋙ sheafCompose K G :=
  (mateEquiv (Φ.sheafAdjunctionContinuous A J K) (Φ.sheafAdjunctionContinuous B J K)).symm
    (Φ.sheafPushforwardCompSheafComposeIso G).hom

/-- The characterization of `CategoryTheory.Functor.sheafComposeCompSheafPullback` by the units of
the adjunctions between sheaf pullback and pushforward. -/
@[reassoc]
lemma unit_app_comp_sheafComposeCompSheafPullback_app (F : Sheaf J A) :
    (Φ.sheafAdjunctionContinuous B J K).unit.app ((sheafCompose J G).obj F) ≫
        (Φ.sheafPushforwardContinuous B J K).map
          ((Φ.sheafComposeCompSheafPullback J K G).app F) =
      (sheafCompose J G).map ((Φ.sheafAdjunctionContinuous A J K).unit.app F) ≫
        (Φ.sheafPushforwardCompSheafComposeIso G).hom.app _ :=
  (unit_mateEquiv_symm (Φ.sheafAdjunctionContinuous A J K) (Φ.sheafAdjunctionContinuous B J K)
    (Φ.sheafPushforwardCompSheafComposeIso G).hom F).symm

end CategoryTheory.Functor
