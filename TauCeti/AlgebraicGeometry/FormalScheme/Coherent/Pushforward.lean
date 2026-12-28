/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Coherent.GrothendieckGroup
public import TauCeti.AlgebraicGeometry.FormalScheme.Morphisms.ClosedImmersion
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.ClosedEmbedding

/-!
# Direct images of coherent modules along closed immersions

The direct image of a coherent module along a closed immersion `i : X ⟶ Y` of formal schemes is
coherent (`TauCeti.FormalScheme.IsClosedImmersion.isFinitePresentation_pushforward`), so direct
image restricts to a functor `TauCeti.FormalScheme.Coh.pushforward i : X.Coh ⥤ Y.Coh`. It is exact
and fully faithful, and a coherent module on `Y` is a direct image from `X` exactly when the ideal
sheaf of `X` kills it. On a locally noetherian formal scheme it induces a homomorphism
`i_* : K′₀(X) →+ K′₀(Y)`, compatible with identities and composition.

## Main definitions

* `TauCeti.FormalScheme.Coh.pushforward i`: the direct image of coherent modules.
* `TauCeti.FormalScheme.Coh.pullbackPushforwardAdjunction i`: it is right adjoint to inverse image.
* `TauCeti.FormalScheme.Coh.pushforwardId`, `TauCeti.FormalScheme.Coh.pushforwardComp`: its
  compatibility with the identity and with composition.
* `TauCeti.FormalScheme.cohK0Pushforward i`: the homomorphism `i_* : K′₀(X) →+ K′₀(Y)`.

## Main results

* `TauCeti.FormalScheme.Modules.essImage_pushforward_iff`: the modules on `Y` killed by the ideal
  sheaf of a closed immersion are the direct images.
* `TauCeti.FormalScheme.Coh.essImage_pushforward_iff`: the same for coherent modules.
* `TauCeti.FormalScheme.cohK0Pushforward_id`, `TauCeti.FormalScheme.cohK0Pushforward_comp`:
  functoriality of `i_*` on `K′₀`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, 5.3.
-/

public section

universe w w' w'' u

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.FormalScheme

variable {X Y Z : FormalScheme.{u}}

namespace Modules

variable (i : X ⟶ Y) [IsClosedImmersion i]

/-- Direct image of modules along a closed immersion is exact. It preserves all limits, as a right
adjoint. -/
instance preservesFiniteColimits_pushforward : PreservesFiniteColimits (pushforward i) :=
  TauCeti.SheafOfModules.preservesFiniteColimits_pushforward_of_isClosedEmbedding (𝒪X := Y.sheaf)
    (𝒪Y := X.sheaf) (toRingCatSheafHom i) (IsClosedImmersion.isClosedEmbedding i)

/-- Direct image of modules along a closed immersion is fully faithful. -/
noncomputable def fullyFaithfulPushforward : (pushforward i).FullyFaithful :=
  TauCeti.SheafOfModules.fullyFaithfulPushforward (𝒪X := Y.sheaf) (𝒪Y := X.sheaf)
    (toRingCatSheafHom i) (IsClosedImmersion.isClosedEmbedding i).isInducing
    (IsClosedImmersion.ringStalkMap_surjective i)

instance full_pushforward : (pushforward i).Full := (fullyFaithfulPushforward i).full

instance faithful_pushforward : (pushforward i).Faithful := (fullyFaithfulPushforward i).faithful

/-- **Modules on a closed formal subscheme.** An `𝒪_Y`-module is a direct image along the closed
immersion `i : X ⟶ Y` exactly when the ideal sheaf of `X` kills it. -/
theorem essImage_pushforward_iff {F : Y.Modules} : (pushforward i).essImage F ↔
    IdealSheafData.ker i ≤ SheafOfModules.annihilator (R := Y.sheaf) F :=
  TauCeti.SheafOfModules.essImage_pushforward_iff (𝒪X := Y.sheaf) (𝒪Y := X.sheaf)
    (φ := toRingCatSheafHom i) (fun _ _ ↦ IdealSheafData.mem_ker_sections_iff i)
    (IsClosedImmersion.isClosedEmbedding i) (IsClosedImmersion.ringStalkMap_surjective i)

/-- For a closed immersion `i : X ⟶ Y`, the unit `F ⟶ i_* i^* F` is an epimorphism. -/
instance epi_pullbackPushforwardAdjunction_unit_app (F : Y.Modules) :
    Epi ((pullbackPushforwardAdjunction i).unit.app F) := by
  rw [pullbackPushforwardAdjunction_eq]
  exact TauCeti.SheafOfModules.epi_pullbackPushforwardAdjunction_unit_app (𝒪X := Y.sheaf)
    (𝒪Y := X.sheaf) (φ := toRingCatSheafHom i) (IsClosedImmersion.isClosedEmbedding i)
    (IsClosedImmersion.ringStalkMap_surjective i) F

/-- For a closed immersion `i : X ⟶ Y` with ideal sheaf `𝒥`, if `𝒦 * 𝒥` kills `F`, then `𝒦` kills
the kernel `𝒥 F` of the unit `F ⟶ i_* i^* F`. -/
theorem le_annihilator_kernel_unit_app {F : Y.Modules} {𝒦 : Y.IdealSheafData}
    (h : 𝒦 * IdealSheafData.ker i ≤ SheafOfModules.annihilator (R := Y.sheaf) F) :
    𝒦 ≤ SheafOfModules.annihilator (R := Y.sheaf)
      (kernel ((pullbackPushforwardAdjunction i).unit.app F)) := by
  rw [pullbackPushforwardAdjunction_eq]
  exact TauCeti.SheafOfModules.le_annihilator_kernel_unit_app (𝒪X := Y.sheaf) (𝒪Y := X.sheaf)
    (φ := toRingCatSheafHom i) (fun _ _ ↦ IdealSheafData.mem_ker_sections_iff i)
    (IsClosedImmersion.isClosedEmbedding i) (IsClosedImmersion.ringStalkMap_surjective i) h

end Modules

namespace Coh

section

variable (i : X ⟶ Y) [IsClosedImmersion i]

/-- The direct image `i_*` of coherent modules along a closed immersion `i : X ⟶ Y`. -/
-- The body is exposed so that `pushforward_map_hom` typechecks.
@[expose] noncomputable def pushforward : X.Coh ⥤ Y.Coh :=
  ObjectProperty.lift _ (Coh.ι X ⋙ Modules.pushforward i) fun F ↦
    IsClosedImmersion.isFinitePresentation_pushforward i F.obj

@[simp]
theorem pushforward_obj_obj (F : X.Coh) :
    ((pushforward i).obj F).obj = (Modules.pushforward i).obj F.obj :=
  (rfl)

@[simp]
theorem pushforward_map_hom {F G : X.Coh} (φ : F ⟶ G) :
    ((pushforward i).map φ).hom = (Modules.pushforward i).map φ.hom :=
  (rfl)

/-- The direct image of coherent modules is that of `𝒪_X`-modules. -/
theorem pushforward_comp_ι : pushforward i ⋙ Coh.ι Y = Coh.ι X ⋙ Modules.pushforward i :=
  (rfl)

instance additive_pushforward : (pushforward i).Additive := by
  dsimp only [pushforward]
  infer_instance

/-- Direct image of coherent modules along a closed immersion is fully faithful. -/
instance full_pushforward : (pushforward i).Full := by
  dsimp only [pushforward]
  infer_instance

instance faithful_pushforward : (pushforward i).Faithful := by
  dsimp only [pushforward]
  infer_instance

/-- Direct image of coherent modules along a closed immersion preserves cokernels. -/
instance preservesFiniteColimits_pushforward : PreservesFiniteColimits (pushforward i) :=
  have : PreservesFiniteColimits (pushforward i ⋙ Coh.ι Y) := by
    rw [pushforward_comp_ι]
    exact comp_preservesFiniteColimits _ _
  preservesFiniteColimits_of_reflects_of_preserves (pushforward i) (Coh.ι Y)

/-- For a closed immersion `i`, inverse image of coherent modules is left adjoint to direct
image. -/
noncomputable def pullbackPushforwardAdjunction : pullback i ⊣ pushforward i :=
  (Modules.pullbackPushforwardAdjunction i).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (eqToIso (pullback_comp_ι i).symm) (eqToIso (pushforward_comp_ι i).symm)

/-- The unit of `pullbackPushforwardAdjunction` is that of `𝒪_Y`-modules. -/
@[simp]
theorem pullbackPushforwardAdjunction_unit_app_hom (F : Y.Coh) :
    ((pullbackPushforwardAdjunction i).unit.app F).hom =
      (Modules.pullbackPushforwardAdjunction i).unit.app F.obj := by
  refine ((Modules.pullbackPushforwardAdjunction i).map_restrictFullyFaithful_unit_app
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _) _ _ F).trans ?_
  -- the remaining `eqToHom` is between two objects that are equal by definition
  simp only [Functor.id_obj, ObjectProperty.ι_obj, Functor.comp_obj, eqToIso.hom, eqToHom_app,
    eqToHom_map, eqToHom_trans]
  exact Category.comp_id _

/-- The counit of `pullbackPushforwardAdjunction` is that of `𝒪_X`-modules. -/
@[simp]
theorem pullbackPushforwardAdjunction_counit_app_hom (F : X.Coh) :
    ((pullbackPushforwardAdjunction i).counit.app F).hom =
      (Modules.pullbackPushforwardAdjunction i).counit.app F.obj := by
  refine ((Modules.pullbackPushforwardAdjunction i).map_restrictFullyFaithful_counit_app
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _) _ _ F).trans ?_
  -- the remaining `eqToHom` is between two objects that are equal by definition
  simp only [Functor.comp_obj, ObjectProperty.ι_obj, Functor.id_obj, eqToIso.inv, eqToHom_app,
    eqToHom_map, eqToHom_trans_assoc]
  exact Category.id_comp _

/-- Direct image of coherent modules along a closed immersion preserves limits, as a right adjoint.
With `preservesFiniteColimits_pushforward` it is exact. -/
instance isRightAdjoint_pushforward : (pushforward i).IsRightAdjoint :=
  (pullbackPushforwardAdjunction i).isRightAdjoint

/-- **Coherent modules on a closed formal subscheme.** A coherent `𝒪_Y`-module is the direct image
of a coherent module along the closed immersion `i : X ⟶ Y` exactly when the ideal sheaf of `X`
kills it. -/
theorem essImage_pushforward_iff {F : Y.Coh} : (pushforward i).essImage F ↔
    IdealSheafData.ker i ≤ SheafOfModules.annihilator (R := Y.sheaf) F.obj := by
  rw [← Modules.essImage_pushforward_iff i]
  refine ⟨fun ⟨G, ⟨e⟩⟩ ↦ ⟨G.obj, ⟨(Coh.ι Y).mapIso e⟩⟩, fun h ↦ ?_⟩
  have := ((Modules.pullbackPushforwardAdjunction i).isIso_unit_app_iff_mem_essImage).mpr h
  exact ⟨(pullback i).obj F, ⟨ObjectProperty.isoMk _
    (asIso ((Modules.pullbackPushforwardAdjunction i).unit.app F.obj)).symm⟩⟩

end

variable (X) in
/-- The direct image of coherent modules along the identity is the identity functor. -/
noncomputable def pushforwardId : pushforward (𝟙 X) ≅ 𝟭 X.Coh :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ ((Modules.pushforwardId X).app F.obj)) fun φ ↦
    ObjectProperty.hom_ext _ ((Modules.pushforwardId X).hom.naturality φ.hom)

/-- The direct image of coherent modules along a composite of closed immersions is the composite of
the direct images. -/
noncomputable def pushforwardComp (i : X ⟶ Y) (j : Y ⟶ Z) [IsClosedImmersion i]
    [IsClosedImmersion j] :
    pushforward i ⋙ pushforward j ≅ pushforward (i ≫ j) :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ ((Modules.pushforwardComp i j).app F.obj))
    fun φ ↦ ObjectProperty.hom_ext _ ((Modules.pushforwardComp i j).hom.naturality φ.hom)

/-- The isomorphism `pushforwardId` is that of `𝒪_X`-modules. -/
@[simp]
theorem pushforwardId_hom_app_hom (F : X.Coh) :
    ((pushforwardId X).hom.app F).hom = (Modules.pushforwardId X).hom.app F.obj :=
  (rfl)

@[simp]
theorem pushforwardId_inv_app_hom (F : X.Coh) :
    ((pushforwardId X).inv.app F).hom = (Modules.pushforwardId X).inv.app F.obj :=
  (rfl)

section

variable (i : X ⟶ Y) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
  (F : X.Coh)

/-- The isomorphism `pushforwardComp` is that of `𝒪_X`-modules. -/
@[simp]
theorem pushforwardComp_hom_app_hom :
    ((pushforwardComp i j).hom.app F).hom = (Modules.pushforwardComp i j).hom.app F.obj :=
  (rfl)

@[simp]
theorem pushforwardComp_inv_app_hom :
    ((pushforwardComp i j).inv.app F).hom = (Modules.pushforwardComp i j).inv.app F.obj :=
  (rfl)

end

end Coh

/-! ### Grothendieck groups -/

section CohK0

variable [X.IsLocallyNoetherian] [Y.IsLocallyNoetherian] [Z.IsLocallyNoetherian]
  [EssentiallySmall.{w} X.Coh] [EssentiallySmall.{w'} Y.Coh] [EssentiallySmall.{w''} Z.Coh]

/-- The homomorphism `i_* : K′₀(X) →+ K′₀(Y)`, `[F] ↦ [i_* F]`, of a closed immersion
`i : X ⟶ Y`. -/
noncomputable def cohK0Pushforward (i : X ⟶ Y) [IsClosedImmersion i] : CohK0 X →+ CohK0 Y :=
  AbelianK0.map (Coh.pushforward i)

@[simp]
theorem cohK0Pushforward_of (i : X ⟶ Y) [IsClosedImmersion i] (F : X.Coh) :
    cohK0Pushforward i (.of F) = .of ((Coh.pushforward i).obj F) :=
  AbelianK0.map_of _ F

/-- Direct image along the identity is the identity of `K′₀(X)`. -/
@[simp]
theorem cohK0Pushforward_id : cohK0Pushforward (𝟙 X) = AddMonoidHom.id (CohK0 X) :=
  (AbelianK0.map_congr _ (Coh.pushforwardId X)).trans (AbelianK0.map_id _)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits in
/-- Direct image along a composite of closed immersions is the composite of the direct images. -/
theorem cohK0Pushforward_comp (i : X ⟶ Y) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j] :
    (cohK0Pushforward (i ≫ j) : CohK0 X →+ CohK0 Z) =
      (cohK0Pushforward j : CohK0 Y →+ CohK0 Z).comp (cohK0Pushforward i) :=
  (AbelianK0.map_congr _ (Coh.pushforwardComp i j).symm).trans (AbelianK0.map_comp _ _)

@[simp]
theorem cohK0Pushforward_cohK0Pushforward (i : X ⟶ Y) (j : Y ⟶ Z) [IsClosedImmersion i]
    [IsClosedImmersion j] (x : CohK0 X) :
    cohK0Pushforward j (cohK0Pushforward i x : CohK0 Y) = cohK0Pushforward (i ≫ j) x :=
  (DFunLike.congr_fun (cohK0Pushforward_comp i j) x).symm

end CohK0

end TauCeti.FormalScheme
