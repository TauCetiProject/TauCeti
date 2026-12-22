/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.ConstantRing
public import TauCeti.AlgebraicGeometry.Sites.Etale.Monoidal.Pullback
public import TauCeti.CategoryTheory.Abelian.Exact
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Point.ComposeAndSheafify
public import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf

/-!
# The derived tensor product of étale sheaves and its inverse images

Let `Λ` be a commutative ring and `X` a scheme. K-flat complexes of sheaves of `Λ`-modules on the
small étale site of `X` form a left derivability structure, so the derived tensor product
`TauCeti.derivedTensor (Sheaf (smallEtaleTopology X) (ModuleCat Λ))` is defined on the unbounded
derived category `D(X, Λ)`. No condition is imposed on `X` or `Λ`, and neither factor needs to be
bounded.

For a morphism of schemes `f : X ⟶ Y`, the exact inverse image `f^* : D(Y, Λ) ⥤ D(X, Λ)` commutes
with derived tensor products: there is an isomorphism `f^* M ⊗ᴸ f^* N ≅ f^* (M ⊗ᴸ N)`, natural in
`M` and `N`, compatible with the unitors through `f^* Λ = Λ`. In the same way the stalk
`D(X, Λ) ⥤ D(Λ)` at a geometric point commutes with derived tensor products.

Flatness of an étale sheaf of `Λ`-modules is a condition on geometric stalks. This is how the free
covers `Λ[F]`, whose stalks are free modules, are seen to have flat inverse images.

## Main declarations

* `AlgebraicGeometry.Scheme.preservesFiniteLimits_tensorLeft_iff_forall_flat_etaleStalk`: an
  étale sheaf of `Λ`-modules is flat if and only if its geometric stalks are flat.
* `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackMonoidal`: the inverse image of étale sheaves of
  `Λ`-modules is a monoidal functor.
* `AlgebraicGeometry.Scheme.Hom.derivedPullbackTensorIso`: `f^* M ⊗ᴸ f^* N ≅ f^* (M ⊗ᴸ N)`.
* `AlgebraicGeometry.Scheme.Hom.derivedPullbackTensorIso_left_unitality`,
  `AlgebraicGeometry.Scheme.Hom.derivedPullbackTensorIso_right_unitality`: the unit laws.
* `TauCeti.AlgebraicGeometry.Scheme.derivedStalkTensorIso`: `M_s ⊗ᴸ N_s ≅ (M ⊗ᴸ N)_s`.

## References

* The Stacks Project, Cohomology on Sites, Tag 0G7E (Lemma 21.18.1) and Tag 07A4 (Lemma 21.18.4).
-/

public section

noncomputable section

universe w₁ w₂ u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

/-- Étale sheaves of `Λ`-modules have underlying étale sheaves of sets. -/
instance hasSheafCompose_forget_moduleCat_smallEtaleTopology :
    (smallEtaleTopology X).HasSheafCompose (CategoryTheory.forget (ModuleCat.{u} Λ)) :=
  have : PreservesLimitsOfSize.{u + 1, u + 1} (CategoryTheory.forget (ModuleCat.{u} Λ)) :=
    (ModuleCat.adj.{u} Λ).rightAdjoint_preservesLimits
  hasSheafCompose_of_preservesMulticospan _ _

/-- K-flat complexes of étale sheaves of `Λ`-modules form a left derivability structure, so the
derived tensor product exists on `D(X, Λ)`. -/
instance isLeftDerivabilityStructure_kFlat_localizerMorphism_smallEtale :
    (CochainComplex.KFlat.localizerMorphism
      (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))).IsLeftDerivabilityStructure :=
  Sheaf.isLeftDerivabilityStructure_kFlat_localizerMorphism _ Λ

/-- On stalks, tensoring with an étale sheaf whose stalk is flat preserves monomorphisms. -/
private lemma mono_etaleStalk_map_tensorLeft {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) {F G H : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)}
    (h : Module.Flat Λ ((etaleStalk Λ s).obj F)) (g : G ⟶ H) [Mono g] :
    Mono ((etaleStalk Λ s).map ((tensorLeft F).map g)) := by
  have := (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).mp h
  exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff (((Functor.mapArrowFunctor _ _).mapIso
    (Functor.Monoidal.commTensorLeft (etaleStalk Λ s) F)).app (Arrow.mk g))).1
      (inferInstanceAs (Mono ((tensorLeft ((etaleStalk Λ s).obj F)).map ((etaleStalk Λ s).map g))))

/-- **Flatness is tested on geometric stalks.** Tensoring with an étale sheaf of `Λ`-modules is
exact if and only if its stalks at all geometric points are flat `Λ`-modules. -/
theorem preservesFiniteLimits_tensorLeft_iff_forall_flat_etaleStalk
    (F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) :
    PreservesFiniteLimits (tensorLeft F) ↔
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
        Module.Flat Λ ((etaleStalk Λ s).obj F) := by
  refine ⟨fun _ Ω _ _ s ↦ ?_, fun h ↦ ?_⟩
  · -- Tensoring a module `M` with the stalk is the stalk of `F ⊗ M`, for the constant sheaf `M`.
    refine (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).mpr ?_
    have : PreservesFiniteLimits (constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ) ⋙
        tensorLeft F ⋙ etaleStalk Λ s) := inferInstance
    exact preservesFiniteLimits_of_natIso <|
      Functor.isoWhiskerLeft (constantSheaf (smallEtaleTopology X) _)
        (Functor.Monoidal.commTensorLeft (etaleStalk Λ s) F).symm ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft (Functor.const _)
        ((pointSmallEtale s).presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)) ≪≫
          (pointSmallEtale s).presheafFiberConstNatIso (ModuleCat.{u} Λ))
        (tensorLeft ((etaleStalk Λ s).obj F)) ≪≫ Functor.leftUnitor _
  · have : (tensorLeft F).PreservesMonomorphisms := ⟨fun {G H} g _ ↦ by
      refine (((isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectMonomorphisms
        (ModuleCat.{u} Λ)).mono_iff _).2 fun Φ ↦ ?_
      obtain ⟨_, ⟨x⟩⟩ := Φ
      exact mono_etaleStalk_map_tensorLeft _ (h _ _) g⟩
    exact Functor.preservesFiniteLimits_of_preservesMonomorphisms _

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]

/-- The inverse image of étale sheaves of `Λ`-modules is a monoidal functor. Its inverse comparison
maps are those of `CategoryTheory.Functor.sheafPullbackOplaxMonoidal`. -/
instance smallEtalePullbackMonoidal : (f.smallEtalePullback (ModuleCat.{u} Λ)).Monoidal :=
  Functor.Monoidal.ofOplaxMonoidal _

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
  have : Module.Flat Λ ((ModuleCat.free Λ).obj ((pointSmallEtale (s ≫ f)).sheafFiber.obj
      ((sheafCompose _ (CategoryTheory.forget (ModuleCat.{u} Λ))).obj F))) :=
    inferInstanceAs (Module.Flat Λ (_ →₀ Λ))
  exact @Module.Flat.of_linearEquiv _ _ _ _ _ _ _ _ this e.toLinearEquiv

/-- The canonical comparison `f^* M ⊗ᴸ f^* N ⟶ f^* (M ⊗ᴸ N)` is invertible. -/
instance isIso_mapDerivedTensorComparison_smallEtalePullback :
    IsIso ((f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedTensorComparison
      (f.smallEtalePullback (ModuleCat.{u} Λ)).mapCochainTensorCurriedIso.hom) :=
  Sheaf.isIso_mapDerivedTensorComparison_of_flat_freeCover _ Λ _ inferInstance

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
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

/-- The stalk of étale sheaves of `Λ`-modules at a geometric point is an additive functor. -/
instance additive_etaleStalk : (etaleStalk Λ s).Additive := by
  have h : PreservesFiniteLimits (etaleStalk Λ s) := inferInstance
  have : HasBinaryBiproducts (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) :=
    Abelian.hasBinaryBiproducts
  have := h.preservesFiniteLimits (Discrete WalkingPair)
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (etaleStalk Λ s)
  exact (etaleStalk Λ s).additive_of_preservesBinaryBiproducts

/-- The stalks of the free covers `Λ[F]` are flat. -/
instance preservesFiniteLimits_tensorLeft_etaleStalk_freeCover_obj
    (F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) :
    PreservesFiniteLimits (tensorLeft ((etaleStalk Λ s).obj
      ((Sheaf.freeCover (smallEtaleTopology X) Λ).obj F))) :=
  (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).mp
    ((preservesFiniteLimits_tensorLeft_iff_forall_flat_etaleStalk _).1 inferInstance Ω s)

variable [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} Λ)]

/-- The canonical comparison `M_s ⊗ᴸ N_s ⟶ (M ⊗ᴸ N)_s` is invertible. -/
instance isIso_mapDerivedTensorComparison_etaleStalk :
    IsIso ((etaleStalk Λ s).mapDerivedTensorComparison
      (etaleStalk Λ s).mapCochainTensorCurriedIso.hom) :=
  Sheaf.isIso_mapDerivedTensorComparison_of_flat_freeCover _ Λ _ inferInstance

/-- **Stalks commute with derived tensor products.** At a geometric point `s` of `X`, the
isomorphism `M_s ⊗ᴸ N_s ≅ (M ⊗ᴸ N)_s`, natural in the objects `M` and `N` of `D(X, Λ)`. -/
def derivedStalkTensorIso :
    (etaleStalk Λ s).derivedTensorOfMap ≅ (etaleStalk Λ s).mapDerivedTensor :=
  asIso ((etaleStalk Λ s).mapDerivedTensorComparison
    (etaleStalk Λ s).mapCochainTensorCurriedIso.hom)

/-- The isomorphism `M_s ⊗ᴸ N_s ≅ (M ⊗ᴸ N)_s` is the canonical derived tensor comparison. -/
@[simp]
lemma derivedStalkTensorIso_hom :
    (derivedStalkTensorIso Λ s).hom = (etaleStalk Λ s).mapDerivedTensorComparison
      (etaleStalk Λ s).mapCochainTensorCurriedIso.hom :=
  (rfl)

end TauCeti.AlgebraicGeometry.Scheme
