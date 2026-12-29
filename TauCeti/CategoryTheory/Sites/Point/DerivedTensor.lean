/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.CategoryTheory.Sites.Monoidal.KFlat
public import TauCeti.CategoryTheory.Sites.Point.Basic
public import TauCeti.CategoryTheory.Sites.Point.Flat

/-!
# Stalks commute with derived tensor products

Let `Λ` be a commutative ring and `(C, J)` a site on which sheafification of presheaves of
`Λ`-modules is compatible with tensor products. The fibre functor of a point `Φ` of the site is
exact and monoidal, so it induces a functor from the unbounded derived category of sheaves of
`Λ`-modules to that of `Λ`-modules, written `M ↦ M_Φ` below. This file shows that this functor
commutes with derived tensor products: there is an isomorphism `M_Φ ⊗ᴸ N_Φ ≅ (M ⊗ᴸ N)_Φ`, natural
in `M` and `N` and compatible with the unitors through `Λ_Φ = Λ`. The reason is that the stalks of
the free covers `Λ[F]`, which are flat sheaves, are flat modules.

For the small étale site of a scheme and the point given by a geometric point `s`, this is the
isomorphism `M_s ⊗ᴸ N_s ≅ (M ⊗ᴸ N)_s`.

## Main declarations

* `CategoryTheory.GrothendieckTopology.Point.derivedSheafFiberTensorIso`:
  `M_Φ ⊗ᴸ N_Φ ≅ (M ⊗ᴸ N)_Φ`.
* `CategoryTheory.GrothendieckTopology.Point.derivedSheafFiberTensorIso_left_unitality`,
  `CategoryTheory.GrothendieckTopology.Point.derivedSheafFiberTensorIso_right_unitality`: the unit
  laws.
* `CategoryTheory.GrothendieckTopology.Point.homologyDerivedTensorSingleSheafFiberIso`: the stalk of
  `Hⁿ(M ⊗ᴸ F)` is `Hⁿ(M_Φ ⊗ᴸ F_Φ)`, for a sheaf `F` placed in degree `0`.

## References

* The Stacks Project, Cohomology on Sites, Section 21.17, Flat resolutions.
-/

public section

noncomputable section

universe w₁ w₂ w v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.GrothendieckTopology.Point

attribute [local instance] Sheaf.monoidalCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [LocallySmall.{w} C]
  (Φ : Point.{w} J) (Λ : Type w) [CommRing Λ] [HasSheafify J (ModuleCat.{w} Λ)]
  [(J.W (A := ModuleCat.{w} Λ)).IsMonoidal]

/-- The stalks of the free covers `Λ[F]` are flat. -/
instance preservesFiniteLimits_tensorLeft_sheafFiber_freeCover_obj (F : Sheaf J (ModuleCat.{w} Λ)) :
    PreservesFiniteLimits (tensorLeft (Φ.sheafFiber.obj ((Sheaf.freeCover J Λ).obj F))) :=
  (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).mp (Φ.flat_sheafFiber_obj _)

variable [HasDerivedCategory.{w₁} (Sheaf J (ModuleCat.{w} Λ))]
  [HasDerivedCategory.{w₂} (ModuleCat.{w} Λ)] [BraidedCategory (Sheaf J (ModuleCat.{w} Λ))]

/-- The canonical comparison `M_Φ ⊗ᴸ N_Φ ⟶ (M ⊗ᴸ N)_Φ` is invertible. -/
instance isIso_mapDerivedTensorComparison_sheafFiber :
    IsIso ((Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapDerivedTensorComparison
      (Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapCochainTensorCurriedIso.hom) :=
  Sheaf.isIso_mapDerivedTensorComparison_of_flat_map_freeCover _ Λ _ inferInstance

/-- **Stalks commute with derived tensor products.** At a point `Φ` of the site, the isomorphism
`M_Φ ⊗ᴸ N_Φ ≅ (M ⊗ᴸ N)_Φ`, natural in the objects `M` and `N` of the unbounded derived category of
sheaves of `Λ`-modules. -/
def derivedSheafFiberTensorIso :
    (Φ.sheafFiber (A := ModuleCat.{w} Λ)).derivedTensorOfMap ≅
      (Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapDerivedTensor :=
  asIso ((Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapDerivedTensorComparison
    (Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapCochainTensorCurriedIso.hom)

/-- The isomorphism `M_Φ ⊗ᴸ N_Φ ≅ (M ⊗ᴸ N)_Φ` is the canonical derived tensor comparison. -/
@[simp]
lemma derivedSheafFiberTensorIso_hom :
    (Φ.derivedSheafFiberTensorIso Λ).hom =
      (Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapDerivedTensorComparison
        (Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapCochainTensorCurriedIso.hom :=
  (rfl)

/-- The isomorphism `Λ_Φ ⊗ᴸ M_Φ ≅ (Λ ⊗ᴸ M)_Φ` is compatible with the left unitors, through the
identification of `Λ_Φ` with `Λ`. -/
@[reassoc]
theorem derivedSheafFiberTensorIso_left_unitality
    (M : DerivedCategory (Sheaf J (ModuleCat.{w} Λ))) :
    ((TauCeti.derivedTensor _).map
        (Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapDerivedUnitIso.hom).app _ ≫
      ((Φ.derivedSheafFiberTensorIso Λ).hom.app _).app M ≫
      (Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapDerivedCategory.map
        ((TauCeti.derivedTensorLeftUnitor _).hom.app M) =
    (TauCeti.derivedTensorLeftUnitor _).hom.app
      ((Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapDerivedCategory.obj M) :=
  (Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapDerivedTensorComparison_left_unitality M

/-- The isomorphism `M_Φ ⊗ᴸ Λ_Φ ≅ (M ⊗ᴸ Λ)_Φ` is compatible with the right unitors, through the
identification of `Λ_Φ` with `Λ`. -/
@[reassoc]
theorem derivedSheafFiberTensorIso_right_unitality
    (M : DerivedCategory (Sheaf J (ModuleCat.{w} Λ))) :
    ((TauCeti.derivedTensor _).obj _).map
        (Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapDerivedUnitIso.hom ≫
      ((Φ.derivedSheafFiberTensorIso Λ).hom.app M).app _ ≫
      (Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapDerivedCategory.map
        ((TauCeti.derivedTensorRightUnitor _).hom.app M) =
    (TauCeti.derivedTensorRightUnitor _).hom.app
      ((Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapDerivedCategory.obj M) :=
  (Φ.sheafFiber (A := ModuleCat.{w} Λ)).mapDerivedTensorComparison_right_unitality M

section Homology

variable {Λ} (K : DerivedCategory (Sheaf J (ModuleCat.{w} Λ))) (F : Sheaf J (ModuleCat.{w} Λ))
  (n : ℤ)

/-- The stalk of `Hⁿ(K ⊗ᴸ F)` at a point `Φ`, for a sheaf `F` placed in degree `0`, is
`Hⁿ(K_Φ ⊗ᴸ F_Φ)`. -/
def homologyDerivedTensorSingleSheafFiberIso :
    Φ.sheafFiber.obj ((DerivedCategory.homologyFunctor _ n).obj
        (((TauCeti.derivedTensor _).obj K).obj ((DerivedCategory.singleFunctor _ 0).obj F))) ≅
      (DerivedCategory.homologyFunctor _ n).obj (((TauCeti.derivedTensor (ModuleCat.{w} Λ)).obj
        (Φ.sheafFiber.mapDerivedCategory.obj K)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (Φ.sheafFiber.obj F))) :=
  ((Φ.sheafFiber.mapDerivedCategoryCompHomologyFunctorIso n).app _).symm ≪≫
    (DerivedCategory.homologyFunctor _ n).mapIso
      ((((Φ.derivedSheafFiberTensorIso Λ).app K).app
          ((DerivedCategory.singleFunctor _ 0).obj F)).symm ≪≫
        ((TauCeti.derivedTensor _).obj _).mapIso
          ((Φ.sheafFiber.mapDerivedCategorySingleFunctor 0).app F))

/-- The inverse of `homologyDerivedTensorSingleSheafFiberIso` is induced by the derived tensor
comparison `K_Φ ⊗ᴸ F_Φ ≅ (K ⊗ᴸ F)_Φ`. -/
@[simp]
lemma homologyDerivedTensorSingleSheafFiberIso_inv :
    (Φ.homologyDerivedTensorSingleSheafFiberIso K F n).inv =
      (DerivedCategory.homologyFunctor _ n).map
          (((TauCeti.derivedTensor _).obj _).map
              ((Φ.sheafFiber.mapDerivedCategorySingleFunctor 0).inv.app F) ≫
            ((Φ.derivedSheafFiberTensorIso Λ).hom.app K).app _) ≫
        (Φ.sheafFiber.mapDerivedCategoryCompHomologyFunctorIso n).hom.app _ :=
  (rfl)

end Homology

end CategoryTheory.GrothendieckTopology.Point
