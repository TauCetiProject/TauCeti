/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Homology
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.ShortExact
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative.Sections
import TauCeti.Algebra.Homology.Ext.Corepresentable

/-!
# Relative cohomology as a derived functor

For a morphism `i : U ⟶ V` of a site, let `Γ(V, U; F)` be the group of sections over `V` of an
abelian sheaf `F` whose restriction along `i` vanishes
(`TauCeti.CategoryTheory.sectionsVanishingAlong`). When `V` is a scheme and `U` the complement
of a closed subset, these are the sections supported in that subset. This file derives the functor
`Γ(V, U; -)`.

Let `Φ` be a functor of free abelian sheaves on the site: morphisms `Φ U ⟶ F` are the sections of
`F` over `U` (`TauCeti.CategoryTheory.FreeSheafSections`). If `Φ i` is a monomorphism, the complex
`Γ(V, U; -) ⟶ Γ(V, -) ⟶ Γ(U, -)` is short exact on injective sheaves
(`TauCeti.CategoryTheory.FreeSheafSections.shortExact_sectionsVanishingAlongShortComplex`), so the
triangle of derived functors `CategoryTheory.ShortComplex.rightDerivedFunctorPlusTriangle` is a
distinguished triangle

`RΓ(V, U; F) ⟶ RΓ(V, F) ⟶ RΓ(U, F) ⟶ RΓ(V, U; F)⟦1⟧`.

The cohomology of `RΓ(V, U; F)` for a sheaf `F` is the relative cohomology `Extⁿ(coker (Φ i), F)` of
`TauCeti.RelativeExt`, naturally in `F` and in commutative squares.

## Main declarations

* `TauCeti.CategoryTheory.FreeSheafSections.relativeExtAddEquivRightDerived`: relative cohomology
  is the classical right derived functor of `Γ(V, U; -)`;
* `TauCeti.CategoryTheory.FreeSheafSections.homologyAddEquivRelativeExt`: the cohomology of
  `RΓ(V, U; F)` is relative cohomology.
-/

public section

open CategoryTheory Limits Opposite Abelian

universe w' w₁ w₂ w v u

namespace TauCeti

namespace CategoryTheory

noncomputable section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace FreeSheafSections

variable [HasSheafify J AddCommGrpCat.{w}] {Φ : C ⥤ Sheaf J AddCommGrpCat.{w}}
  [EnoughInjectives (Sheaf J AddCommGrpCat.{w})] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
  (e : FreeSheafSections Φ) {U V : C} (i : U ⟶ V)

/-- **Relative cohomology is a derived functor**: the relative cohomology `Extⁿ(coker (Φ i), F)` is
the `n`-th right derived functor of `Γ(V, U; -)` at `F`. -/
def relativeExtAddEquivRightDerived (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    RelativeExt.{w'} Φ i F n ≃+ ((sectionsVanishingAlong J i).rightDerived n).obj F :=
  (sectionsVanishingAlong J i).extAddEquivRightDerived
    (e.sectionsVanishingAlongCorepresentableBy i) F n

/-- The identification of relative cohomology with a derived functor is natural in the coefficient
sheaf. -/
theorem relativeExtAddEquivRightDerived_comp_mk₀ {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G)
    {n : ℕ} (x : RelativeExt.{w'} Φ i F n) :
    e.relativeExtAddEquivRightDerived i G n (x.comp (Ext.mk₀ f) (add_zero n)) =
      ((sectionsVanishingAlong J i).rightDerived n).map f
        (e.relativeExtAddEquivRightDerived i F n x) :=
  (sectionsVanishingAlong J i).extAddEquivRightDerived_comp_mk₀ _ f x

/-- The identification of relative cohomology with a derived functor carries the map induced by a
commutative square to the one derived from the restriction of sections. -/
theorem relativeExtAddEquivRightDerived_map {U' V' : C} (i' : U' ⟶ V') (a : U' ⟶ U) (b : V' ⟶ V)
    (w : i' ≫ b = a ≫ i) (F : Sheaf J AddCommGrpCat.{w}) {n : ℕ} (x : RelativeExt.{w'} Φ i F n) :
    e.relativeExtAddEquivRightDerived i' F n (RelativeExt.map Φ F i i' a b w n x) =
      (NatTrans.rightDerived (sectionsVanishingAlongMap J i' i a b w) n).app F
        (e.relativeExtAddEquivRightDerived i F n x) := by
  rw [RelativeExt.map_apply]
  exact (sectionsVanishingAlong J i).extAddEquivRightDerived_mk₀_comp _ _ _ _
    (fun {G} g ↦ by
      rw [sectionsVanishingAlongCorepresentableBy_homEquiv_apply,
        sectionsVanishingAlongCorepresentableBy_homEquiv_apply]
      exact Subtype.ext ((e.coe_relativeHomEquiv_map_comp i' i a b w G g).trans
        (coe_sectionsVanishingAlongMap_app_apply J i' i a b w G _).symm)) x

variable [HasDerivedCategory.{w₁} (Sheaf J AddCommGrpCat.{w})]
  [HasDerivedCategory.{w₂} AddCommGrpCat.{w}]

/-- **Relative cohomology is the cohomology of `RΓ(V, U; F)`**, for an abelian sheaf `F` placed in
degree zero. -/
def homologyAddEquivRelativeExt (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{w} n).obj
        ((sectionsVanishingAlong J i).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≃+
      RelativeExt.{w'} Φ i F n :=
  (((sectionsVanishingAlong J i).rightDerivedFunctorPlusHomologyIso n).app
      F).addCommGroupIsoToAddEquiv.trans (e.relativeExtAddEquivRightDerived i F n).symm

/-- `homologyAddEquivRelativeExt` is the identification of the cohomology of `RΓ(V, U; F)` with the
classical right derived functor, followed by the inverse of `relativeExtAddEquivRightDerived`. -/
lemma relativeExtAddEquivRightDerived_homologyAddEquivRelativeExt (F : Sheaf J AddCommGrpCat.{w})
    (n : ℕ) (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{w} n).obj
      ((sectionsVanishingAlong J i).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    e.relativeExtAddEquivRightDerived i F n (e.homologyAddEquivRelativeExt i F n x) =
      ((sectionsVanishingAlong J i).rightDerivedFunctorPlusHomologyIso n).hom.app F x :=
  AddEquiv.apply_symm_apply _ _

/-- The identification of the cohomology of `RΓ(V, U; F)` with relative cohomology is natural in the
coefficient sheaf. -/
theorem homologyAddEquivRelativeExt_naturality {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{w} n).obj
      ((sectionsVanishingAlong J i).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    e.homologyAddEquivRelativeExt i G n
        ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{w} n).map
          ((sectionsVanishingAlong J i).rightDerivedFunctorPlus.map
            ((DerivedCategory.Plus.singleFunctor _ 0).map f)) x) =
      (e.homologyAddEquivRelativeExt i F n x).comp (Ext.mk₀ f) (add_zero n) := by
  apply (e.relativeExtAddEquivRightDerived i G n).injective
  rw [relativeExtAddEquivRightDerived_homologyAddEquivRelativeExt,
    relativeExtAddEquivRightDerived_comp_mk₀,
    relativeExtAddEquivRightDerived_homologyAddEquivRelativeExt]
  exact ConcreteCategory.congr_hom
    (((sectionsVanishingAlong J i).rightDerivedFunctorPlusHomologyIso n).hom.naturality f) x

/-- The identification of the cohomology of `RΓ(V, U; F)` with relative cohomology carries the map
derived from the restriction of sections along a commutative square to the map induced by the square
on relative cohomology. -/
theorem homologyAddEquivRelativeExt_map {U' V' : C} (i' : U' ⟶ V') (a : U' ⟶ U) (b : V' ⟶ V)
    (w : i' ≫ b = a ≫ i) (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{w} n).obj
      ((sectionsVanishingAlong J i).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    e.homologyAddEquivRelativeExt i' F n
        ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{w} n).map
          ((NatTrans.rightDerivedFunctorPlus (sectionsVanishingAlongMap J i' i a b w)).app
            ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) x) =
      RelativeExt.map Φ F i i' a b w n (e.homologyAddEquivRelativeExt i F n x) := by
  apply (e.relativeExtAddEquivRightDerived i' F n).injective
  rw [relativeExtAddEquivRightDerived_homologyAddEquivRelativeExt,
    relativeExtAddEquivRightDerived_map,
    relativeExtAddEquivRightDerived_homologyAddEquivRelativeExt]
  exact ConcreteCategory.congr_hom
    (Functor.rightDerivedFunctorPlusHomologyIso_hom_app_naturality_functor
      (sectionsVanishingAlongMap J i' i a b w) n F) x

end FreeSheafSections

end

end CategoryTheory

end TauCeti
