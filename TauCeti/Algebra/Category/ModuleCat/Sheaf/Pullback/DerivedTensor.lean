/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Cover
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Free
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Stalk
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Map
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Zero
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Limits

/-!
# Exact pullback commutes with derived tensor products and `Tor`

Let `(f, φ) : (Y, 𝒪_Y) → (X, 𝒪_X)` be a morphism of ringed spaces whose pullback functor `f^*` on
sheaves of modules is exact, for instance a flat morphism or an open immersion. Then `f^*` induces a
functor on unbounded derived categories, and it commutes with derived tensor products and with
`Tor`. The reason is that `f^*` sends the free sheaves on representables, which are flat, to free
sheaves on representables. It thus sends the K-flat resolutions built from them to K-flat complexes.

## Main declarations

* `TauCeti.SheafOfModules.isIso_mapDerivedTensorComparison_pullback`: the canonical comparison
  `f^* M ⊗ᴸ f^* N ⟶ f^* (M ⊗ᴸ N)` is an isomorphism.
* `TauCeti.SheafOfModules.pullbackDerivedTorIso`: the isomorphism
  `Tor_n(f^* F, f^* G) ≅ f^* Tor_n(F, G)`, natural in `F` and `G`.

## References

* [Stacks Project, Lemma 20.27.3](https://stacks.math.columbia.edu/tag/079U)
-/

public section

noncomputable section

universe u w₁ w₂

open CategoryTheory MonoidalCategory TopologicalSpace
open CategoryTheory.Limits hiding pullback
open SheafOfModules (pullback freeYonedaCover freeYonedaCoverπ pullbackFreeYonedaIso)

namespace TauCeti

/-- Sheaves of modules have flat resolutions. -/
instance hasFlatResolutions_sheafOfModules {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}} :
    HasFlatResolutions (SheafOfModules.{u} (SheafOfModules.ringCatSheaf R)) where
  exists_quasiIso X := by
    obtain ⟨P, π, h₁, h₂, h₃, h₄⟩ :=
      CochainComplex.exists_quasiIso_isKFlat_sheafOfModules_of_isStrictlyLE
        ((HomologicalComplex.single _ (.up ℤ) 0).obj X) 0
    exact ⟨P, π, h₁, h₃, h₄, h₂⟩

namespace SheafOfModules

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))

/-- The pullback of the free cover of a sheaf of modules is flat. -/
instance preservesFiniteLimits_tensorLeft_pullback_freeYonedaCover
    (M : SheafOfModules.{u} (ringCatSheaf 𝒪X)) :
    PreservesFiniteLimits (tensorLeft ((pullback φ).obj M.freeYonedaCover)) :=
  (isColimitOfPreserves (pullback φ) (coproductIsCoproduct _)).preservesFiniteLimits_tensorLeft
    fun s ↦ preservesFiniteLimits_of_natIso ((curriedTensor _).mapIso
      (pullbackFreeYonedaIso φ s.as.1).symm)

variable [PreservesFiniteLimits (pullback φ)]
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} (ringCatSheaf 𝒪X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (ringCatSheaf 𝒪Y))]

/-- For an exact pullback functor `f^*`, the canonical comparison
`f^* M ⊗ᴸ f^* N ⟶ f^* (M ⊗ᴸ N)` is an isomorphism. -/
instance isIso_mapDerivedTensorComparison_pullback :
    IsIso ((pullback φ).mapDerivedTensorComparison (pullback φ).mapCochainTensorCurriedIso.hom) :=
  (pullback φ).isIso_mapDerivedTensorComparison_of_exists_quasiIso_isKFlat_map _ fun K ↦
    ⟨_, CochainComplex.kFlatResolution.π _ freeYonedaCoverπ K, inferInstance,
      (pullback φ).isKFlat_map_kFlatResolution _ _ K, fun _ _ ↦ inferInstance⟩

/-- **Exact pullback commutes with `Tor`**: the isomorphism `Tor_n(f^* F, f^* G) ≅ f^* Tor_n(F, G)`,
natural in the sheaves of modules `F` and `G`. -/
def pullbackDerivedTorIso (n : ℕ) :
    (((Functor.whiskeringLeft₂ _).obj (pullback φ)).obj (pullback φ)).obj (derivedTor _ n) ≅
      derivedTor _ n ⋙ (Functor.whiskeringRight _ _ _).obj (pullback φ) :=
  (pullback φ).mapDerivedTorIso (asIso ((pullback φ).mapDerivedTensorComparison
    (pullback φ).mapCochainTensorCurriedIso.hom)) n

/-- The isomorphism `Tor_n(f^* F, f^* G) ≅ f^* Tor_n(F, G)` is the one of an exact functor, for the
canonical comparison of derived tensor products. Its components are given by
`CategoryTheory.Functor.mapDerivedTorIso_hom_app_app`. -/
lemma pullbackDerivedTorIso_eq (n : ℕ) :
    pullbackDerivedTorIso φ n = (pullback φ).mapDerivedTorIso
      (asIso ((pullback φ).mapDerivedTensorComparison
        (pullback φ).mapCochainTensorCurriedIso.hom)) n :=
  (rfl)

end SheafOfModules

end TauCeti
