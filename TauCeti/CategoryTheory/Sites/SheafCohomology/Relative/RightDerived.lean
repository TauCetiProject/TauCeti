/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Corepresentable
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.ShortExact
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative.Sections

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
  is the classical right derived functor of `Γ(V, U; -)`, given in degree zero by
  `TauCeti.CategoryTheory.FreeSheafSections.relativeExtAddEquivRightDerived_zero`;
* `TauCeti.CategoryTheory.FreeSheafSections.homologyAddEquivRelativeExt`: the cohomology of
  `RΓ(V, U; F)` is relative cohomology;
* `TauCeti.CategoryTheory.FreeSheafSections.extAddEquivRightDerived_toExt` and
  `TauCeti.CategoryTheory.FreeSheafSections.homologyAddEquivExt_sectionsVanishingAlongι`: under
  these identifications the map `TauCeti.RelativeExt.toExt` from relative cohomology to the
  cohomology of `V` is derived from the inclusion `Γ(V, U; -) ⟶ Γ(V, -)`.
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

/-- `relativeExtAddEquivRightDerived` is the comparison of `Ext` with the right derived functors of
a corepresentable functor, for the universal property of `coker (Φ i)`. -/
lemma relativeExtAddEquivRightDerived_def (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    e.relativeExtAddEquivRightDerived.{w'} i F n =
      (sectionsVanishingAlong J i).extAddEquivRightDerived
        (e.sectionsVanishingAlongCorepresentableBy i) F n :=
  (rfl)

/-- In degree zero, the identification of relative cohomology with a derived functor is the
identification `relativeExtZeroEquiv` with `Γ(V, U; F)`, followed by the canonical map to the zeroth
right derived functor. -/
theorem relativeExtAddEquivRightDerived_zero (F : Sheaf J AddCommGrpCat.{w})
    (x : RelativeExt.{w'} Φ i F 0) :
    e.relativeExtAddEquivRightDerived i F 0 x =
      (sectionsVanishingAlong J i).toRightDerivedZero.app F (e.relativeExtZeroEquiv F i x) := by
  obtain ⟨s, rfl⟩ := (e.relativeExtZeroEquiv F i).symm.surjective x
  rw [AddEquiv.apply_symm_apply, relativeExtZeroEquiv_symm_apply]
  refine ((sectionsVanishingAlong J i).extAddEquivRightDerived_mk₀ _ _).trans ?_
  rw [sectionsVanishingAlongCorepresentableBy_homEquiv_apply, AddEquiv.apply_symm_apply]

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
    (e.sectionsVanishingAlongCorepresentableBy_homEquiv_map_comp i' i a b w) x

/-- The identifications of the relative cohomology of `i : U ⟶ V` and of the cohomology of `V` with
derived functors carry `TauCeti.RelativeExt.toExt` to the map derived from the inclusion
`Γ(V, U; -) ⟶ Γ(V, -)`. -/
theorem extAddEquivRightDerived_toExt (F : Sheaf J AddCommGrpCat.{w}) {n : ℕ}
    (x : RelativeExt.{w'} Φ i F n) :
    ((sheafSections J AddCommGrpCat.{w}).obj (op V)).extAddEquivRightDerived
        (e.sheafSectionsCorepresentableBy V) F n (RelativeExt.toExt Φ F i n x) =
      (NatTrans.rightDerived (sectionsVanishingAlongι J i) n).app F
        (e.relativeExtAddEquivRightDerived i F n x) := by
  rw [RelativeExt.toExt_apply]
  exact (sectionsVanishingAlong J i).extAddEquivRightDerived_mk₀_comp _ _ _ _
    (e.sheafSectionsCorepresentableBy_homEquiv_cokernel_π_comp i) x

variable [HasDerivedCategory.{w₁} (Sheaf J AddCommGrpCat.{w})]
  [HasDerivedCategory.{w₂} AddCommGrpCat.{w}]

/-- **Relative cohomology is the cohomology of `RΓ(V, U; F)`**, for an abelian sheaf `F` placed in
degree zero. -/
def homologyAddEquivRelativeExt (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{w} n).obj
        ((sectionsVanishingAlong J i).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≃+
      RelativeExt.{w'} Φ i F n :=
  (sectionsVanishingAlong J i).rightDerivedFunctorPlusHomologyAddEquivExt
    (e.sectionsVanishingAlongCorepresentableBy i) F n

/-- `homologyAddEquivRelativeExt` is the comparison of the cohomology of the derived functor of a
corepresentable functor with `Ext`, for the universal property of `coker (Φ i)`. -/
lemma homologyAddEquivRelativeExt_def (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    e.homologyAddEquivRelativeExt.{w', w₁, w₂} i F n =
      (sectionsVanishingAlong J i).rightDerivedFunctorPlusHomologyAddEquivExt
        (e.sectionsVanishingAlongCorepresentableBy i) F n :=
  (rfl)

/-- `homologyAddEquivRelativeExt` is the identification of the cohomology of `RΓ(V, U; F)` with the
classical right derived functor, followed by the inverse of `relativeExtAddEquivRightDerived`. -/
lemma relativeExtAddEquivRightDerived_homologyAddEquivRelativeExt (F : Sheaf J AddCommGrpCat.{w})
    (n : ℕ) (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{w} n).obj
      ((sectionsVanishingAlong J i).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    e.relativeExtAddEquivRightDerived i F n (e.homologyAddEquivRelativeExt i F n x) =
      ((sectionsVanishingAlong J i).rightDerivedFunctorPlusHomologyIso n).hom.app F x :=
  (sectionsVanishingAlong J i).extAddEquivRightDerived_rightDerivedFunctorPlusHomologyAddEquivExt
    _ F n x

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
      (e.homologyAddEquivRelativeExt i F n x).comp (Ext.mk₀ f) (add_zero n) :=
  (sectionsVanishingAlong J i).rightDerivedFunctorPlusHomologyAddEquivExt_naturality _ f n x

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
  rw [RelativeExt.map_apply]
  exact (sectionsVanishingAlong J i).rightDerivedFunctorPlusHomologyAddEquivExt_naturality_functor
    _ _ _ _ (e.sectionsVanishingAlongCorepresentableBy_homEquiv_map_comp i' i a b w) F n x

/-- The identifications of the cohomology of `RΓ(V, U; F)` with relative cohomology and of that of
`RΓ(V, F)` with the cohomology of `V` carry the map derived from the inclusion
`Γ(V, U; -) ⟶ Γ(V, -)` to `TauCeti.RelativeExt.toExt`. -/
theorem homologyAddEquivExt_sectionsVanishingAlongι (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ)
    (x : (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{w} n).obj
      ((sectionsVanishingAlong J i).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :
    ((sheafSections J AddCommGrpCat.{w}).obj (op V)).rightDerivedFunctorPlusHomologyAddEquivExt
        (e.sheafSectionsCorepresentableBy V) F n
        ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{w} n).map
          ((NatTrans.rightDerivedFunctorPlus (sectionsVanishingAlongι J i)).app
            ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) x) =
      RelativeExt.toExt Φ F i n (e.homologyAddEquivRelativeExt i F n x) := by
  rw [RelativeExt.toExt_apply]
  exact (sectionsVanishingAlong J i).rightDerivedFunctorPlusHomologyAddEquivExt_naturality_functor
    _ _ _ _ (e.sheafSectionsCorepresentableBy_homEquiv_cokernel_π_comp i) F n x

end FreeSheafSections

end

end CategoryTheory

end TauCeti
