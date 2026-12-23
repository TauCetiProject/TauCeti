/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.TorAmplitude
public import TauCeti.CategoryTheory.Sites.Point.DerivedTensor
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Tor amplitude is tested on stalks

Let `Λ` be a commutative ring and `(C, J)` a site on which sheafification of presheaves of
`Λ`-modules is compatible with tensor products. An object `K` of the derived category of sheaves of
`Λ`-modules has Tor amplitude in `[a, b]` when `K ⊗ᴸ F` has cohomology in degrees `[a, b]` for every
sheaf of `Λ`-modules `F` (`DerivedCategory.torAmplitude`).

The stalk `K_Φ` at a point `Φ` of the site then has Tor amplitude in `[a, b]` as an object of the
derived category of `Λ`-modules: a `Λ`-module `M` is the stalk of the constant sheaf `M`, so
`K_Φ ⊗ᴸ M` is the stalk of `K ⊗ᴸ M`. Conversely, if this holds at a conservative family of points,
then the cohomology sheaves of `K ⊗ᴸ F` outside `[a, b]` have zero stalks at these points, so they
vanish.

## Main results

* `CategoryTheory.GrothendieckTopology.Point.torAmplitude_mapDerivedCategory_sheafFiber_obj`: Tor
  amplitude passes to stalks.
* `CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints.torAmplitude_iff`: Tor amplitude is
  tested on the stalks at a conservative family of points.

## References

* The Stacks Project, Cohomology on Sites, Tag 0DJJ.
-/

public section

universe w₁ w₂ w v u

open CategoryTheory Limits DerivedCategory

namespace CategoryTheory

attribute [local instance] Sheaf.monoidalCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [LocallySmall.{w} C]
  {Λ : Type w} [CommRing Λ] [HasSheafify J (ModuleCat.{w} Λ)]
  [(J.W (A := ModuleCat.{w} Λ)).IsMonoidal]
  [HasDerivedCategory.{w₁} (Sheaf J (ModuleCat.{w} Λ))]
  [HasDerivedCategory.{w₂} (ModuleCat.{w} Λ)] [BraidedCategory (Sheaf J (ModuleCat.{w} Λ))]
  {K : DerivedCategory (Sheaf J (ModuleCat.{w} Λ))} {a b : ℤ}

namespace GrothendieckTopology.Point

variable (Φ : Point.{w} J)

/-- The stalk of `Hⁿ(K ⊗ᴸ F)` at a point `Φ`, for a sheaf `F` placed in degree `0`, is
`Hⁿ(K_Φ ⊗ᴸ F_Φ)`. -/
noncomputable def homologyDerivedTensorSingleSheafFiberIso
    (K : DerivedCategory (Sheaf J (ModuleCat.{w} Λ))) (F : Sheaf J (ModuleCat.{w} Λ)) (n : ℤ) :
    Φ.sheafFiber.obj ((homologyFunctor _ n).obj
        (((TauCeti.derivedTensor _).obj K).obj ((singleFunctor _ 0).obj F))) ≅
      (homologyFunctor _ n).obj (((TauCeti.derivedTensor (ModuleCat.{w} Λ)).obj
        (Φ.sheafFiber.mapDerivedCategory.obj K)).obj
          ((singleFunctor _ 0).obj (Φ.sheafFiber.obj F))) :=
  ((Φ.sheafFiber.mapDerivedCategoryCompHomologyFunctorIso n).app _).symm ≪≫
    (homologyFunctor _ n).mapIso
      ((((Φ.derivedSheafFiberTensorIso Λ).app K).app ((singleFunctor _ 0).obj F)).symm ≪≫
        ((TauCeti.derivedTensor _).obj _).mapIso
          ((Φ.sheafFiber.mapDerivedCategorySingleFunctor 0).app F))

/-- **Tor amplitude passes to stalks.** If an object `K` of the derived category of sheaves of
`Λ`-modules has Tor amplitude in `[a, b]`, then so does its stalk at any point of the site. -/
theorem torAmplitude_mapDerivedCategory_sheafFiber_obj (hK : torAmplitude _ a b K) :
    torAmplitude (ModuleCat.{w} Λ) a b (Φ.sheafFiber.mapDerivedCategory.obj K) :=
  torAmplitude_iff.2 fun M n hn ↦
  (Φ.sheafFiber.map_isZero (torAmplitude_iff.1 hK ((constantSheaf J _).obj M) n hn)).of_iso
    ((homologyFunctor _ n).mapIso (((TauCeti.derivedTensor _).obj _).mapIso
      ((singleFunctor _ 0).mapIso (Φ.sheafFiberConstantSheafIso M).symm)) ≪≫
        (Φ.homologyDerivedTensorSingleSheafFiberIso K _ n).symm)

end GrothendieckTopology.Point

/-- **Tor amplitude is tested on stalks.** For a conservative family of points `P` of the site, an
object of the derived category of sheaves of `Λ`-modules has Tor amplitude in `[a, b]` if and only
if its stalks at the points of `P` have Tor amplitude in `[a, b]`. -/
theorem ObjectProperty.IsConservativeFamilyOfPoints.torAmplitude_iff
    {P : ObjectProperty (GrothendieckTopology.Point.{w} J)} (hP : P.IsConservativeFamilyOfPoints) :
    torAmplitude _ a b K ↔ ∀ Φ : GrothendieckTopology.Point.{w} J, P Φ →
      torAmplitude (ModuleCat.{w} Λ) a b (Φ.sheafFiber.mapDerivedCategory.obj K) :=
  ⟨fun hK Φ _ ↦ Φ.torAmplitude_mapDerivedCategory_sheafFiber_obj hK,
    fun h ↦ DerivedCategory.torAmplitude_iff.2 fun F n hn ↦
      (hP.jointlyReflectIsomorphisms (ModuleCat.{w} Λ)).isZero_iff.2 fun Φ ↦
        (DerivedCategory.torAmplitude_iff.1 (h Φ.obj Φ.property) _ n hn).of_iso
          (Φ.obj.homologyDerivedTensorSingleSheafFiberIso K F n)⟩

end CategoryTheory
