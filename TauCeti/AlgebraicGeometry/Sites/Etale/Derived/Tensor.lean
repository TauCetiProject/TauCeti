/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.AlgebraicGeometry.Sites.Etale.Monoidal.Pullback
public import TauCeti.CategoryTheory.Sites.Monoidal.KFlat
public import TauCeti.CategoryTheory.Sites.Point.ComposeAndSheafify
public import TauCeti.CategoryTheory.Sites.Point.DerivedTensor

/-!
# The derived tensor product of étale sheaves and its inverse images

Let `Λ` be a commutative ring and `X` a scheme. K-flat complexes of sheaves of `Λ`-modules on the
small étale site of `X` form a left derivability structure, so the derived tensor product
`TauCeti.derivedTensor (Sheaf (smallEtaleTopology X) (ModuleCat Λ))` is defined on the unbounded
derived category `D(X, Λ)`. No condition is imposed on `X` or `Λ`, and neither factor needs to be
bounded.

For a morphism of schemes `f : X ⟶ Y`, the exact inverse image `f^* : D(Y, Λ) ⥤ D(X, Λ)` commutes
with derived tensor products: there is an isomorphism `f^* M ⊗ᴸ f^* N ≅ f^* (M ⊗ᴸ N)`, natural in
`M` and `N`, compatible with the unitors through `f^* Λ = Λ`. The stalk `D(X, Λ) ⥤ D(Λ)` at a
geometric point `s` also commutes with derived tensor products: this holds at every point of a
site, and the isomorphism `M_s ⊗ᴸ N_s ≅ (M ⊗ᴸ N)_s` is
`CategoryTheory.GrothendieckTopology.Point.derivedSheafFiberTensorIso` for the point
`AlgebraicGeometry.Scheme.pointSmallEtale s`.

Flatness of an étale sheaf of `Λ`-modules is a condition on geometric stalks
(`TauCeti.AlgebraicGeometry.Scheme.preservesFiniteLimits_tensorLeft_iff_forall_flat_etaleStalk`).
This is how the free covers `Λ[F]`, whose stalks are free modules, are seen to have flat inverse
images.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.derivedPullbackTensorIso`: `f^* M ⊗ᴸ f^* N ≅ f^* (M ⊗ᴸ N)`.
* `AlgebraicGeometry.Scheme.Hom.derivedPullbackTensorIso_left_unitality`,
  `AlgebraicGeometry.Scheme.Hom.derivedPullbackTensorIso_right_unitality`: the unit laws.

## References

* The Stacks Project, Cohomology on Sites, Tag 0G7E (Lemma 21.18.1) and Tag 07A4 (Lemma 21.18.4).
-/

public section

noncomputable section

universe w₁ w₂ u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]

variable [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]

/-- The inverse images of the free covers `Λ[F]` are flat: their stalks are free. -/
instance preservesFiniteLimits_tensorLeft_smallEtalePullback_freeCover_obj
    (F : Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)) :
    PreservesFiniteLimits (tensorLeft ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj
      ((Sheaf.freeCover (smallEtaleTopology Y) Λ).obj F))) := by
  refine (preservesFiniteLimits_tensorLeft_iff_forall_flat_etaleStalk _).2 fun Ω _ _ s ↦ ?_
  have : PreservesColimitsOfSize.{u, u} (ModuleCat.free Λ) :=
    (ModuleCat.adj Λ).leftAdjoint_preservesColimits
  let e := (f.smallEtalePullbackCompEtaleStalkIso Λ s).app
    ((Sheaf.freeCover (smallEtaleTopology Y) Λ).obj F) ≪≫
      ((pointSmallEtale (s ≫ f)).composeAndSheafifyCompSheafFiberIso (ModuleCat.free Λ)).app
        ((sheafCompose _ (CategoryTheory.forget (ModuleCat.{u} Λ))).obj F)
  exact Module.Flat.of_linearEquiv (M := (ModuleCat.free Λ).obj _) e.toLinearEquiv

/-- The canonical comparison `f^* M ⊗ᴸ f^* N ⟶ f^* (M ⊗ᴸ N)` is invertible. -/
instance isIso_mapDerivedTensorComparison_smallEtalePullback :
    IsIso ((f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedTensorComparison
      (f.smallEtalePullback (ModuleCat.{u} Λ)).mapCochainTensorCurriedIso.hom) :=
  Sheaf.isIso_mapDerivedTensorComparison_of_flat_map_freeCover _ Λ _ inferInstance

/-- **Inverse image commutes with derived tensor products.** For a morphism of schemes
`f : X ⟶ Y`, the isomorphism `f^* M ⊗ᴸ f^* N ≅ f^* (M ⊗ᴸ N)`, natural in the objects `M` and `N` of
the unbounded derived category `D(Y, Λ)`. -/
def derivedPullbackTensorIso :
    (f.smallEtalePullback (ModuleCat.{u} Λ)).derivedTensorOfMap ≅
      (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedTensor :=
  asIso ((f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedTensorComparison
    (f.smallEtalePullback (ModuleCat.{u} Λ)).mapCochainTensorCurriedIso.hom)

/-- The isomorphism `f^* M ⊗ᴸ f^* N ≅ f^* (M ⊗ᴸ N)` is the canonical derived tensor comparison. -/
@[simp]
lemma derivedPullbackTensorIso_hom :
    (f.derivedPullbackTensorIso Λ).hom =
      (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedTensorComparison
        (f.smallEtalePullback (ModuleCat.{u} Λ)).mapCochainTensorCurriedIso.hom :=
  (rfl)

/-- The isomorphism `f^* Λ ⊗ᴸ f^* M ≅ f^* (Λ ⊗ᴸ M)` is compatible with the left unitors, through the
identification of `f^* Λ` with `Λ`. -/
@[reassoc]
theorem derivedPullbackTensorIso_left_unitality
    (M : DerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))) :
    ((TauCeti.derivedTensor _).map
        (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedUnitIso.hom).app _ ≫
      ((f.derivedPullbackTensorIso Λ).hom.app _).app M ≫
      (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.map
        ((TauCeti.derivedTensorLeftUnitor _).hom.app M) =
    (TauCeti.derivedTensorLeftUnitor _).hom.app
      ((f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) :=
  (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedTensorComparison_left_unitality M

/-- The isomorphism `f^* M ⊗ᴸ f^* Λ ≅ f^* (M ⊗ᴸ Λ)` is compatible with the right unitors, through
the identification of `f^* Λ` with `Λ`. -/
@[reassoc]
theorem derivedPullbackTensorIso_right_unitality
    (M : DerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))) :
    ((TauCeti.derivedTensor _).obj _).map
        (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedUnitIso.hom ≫
      ((f.derivedPullbackTensorIso Λ).hom.app M).app _ ≫
      (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.map
        ((TauCeti.derivedTensorRightUnitor _).hom.app M) =
    (TauCeti.derivedTensorRightUnitor _).hom.app
      ((f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj M) :=
  (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedTensorComparison_right_unitality M

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]

/-- K-flat complexes of étale sheaves of `Λ`-modules form a left derivability structure, so the
derived tensor product exists on `D(X, Λ)`. -/
instance isLeftDerivabilityStructure_kFlat_localizerMorphism_smallEtale :
    (CochainComplex.KFlat.localizerMorphism
      (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))).IsLeftDerivabilityStructure :=
  Sheaf.isLeftDerivabilityStructure_kFlat_localizerMorphism _ Λ

end TauCeti.AlgebraicGeometry.Scheme
