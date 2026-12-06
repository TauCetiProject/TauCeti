/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import TauCeti.Algebra.Homology.DerivedCategory.Plus.SingleTriangle
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# The long exact sequence of right derived functors

Let `F : C ⥤ D` be an additive functor between abelian categories, where `C` has enough
injectives. Mathlib's classical right derived functors `RⁿF` (`CategoryTheory.Functor.rightDerived`)
are defined by applying `F` to chosen injective resolutions, and they come with no connecting
morphisms. This file constructs, for a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in `C`,
the connecting morphisms `RⁿF(X₃) ⟶ Rⁿ⁺¹F(X₁)` (`CategoryTheory.Functor.rightDerivedδ`), and
shows that they make

`⋯ ⟶ RⁿF(X₁) ⟶ RⁿF(X₂) ⟶ RⁿF(X₃) ⟶ Rⁿ⁺¹F(X₁) ⟶ Rⁿ⁺¹F(X₂) ⟶ ⋯`

a long exact sequence (`CategoryTheory.Functor.rightDerived_exact₁`,
`CategoryTheory.Functor.rightDerived_exact₂` and `CategoryTheory.Functor.rightDerived_exact₃`),
natural in morphisms of short exact sequences
(`CategoryTheory.Functor.rightDerivedδ_naturality`).

The construction goes through Mathlib's bounded below right derived functor
`F.rightDerivedFunctorPlus : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D`, which needs only
enough injectives. Its cohomology on an object placed in degree `0` is the classical right
derived functor, naturally in the object:
`Hⁿ(RF⁺(X[0])) ≅ RⁿF(X)` (`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyIso`). For this,
the injective resolutions of objects, extended by zero to complexes indexed by `ℤ`, form a functor
to the bounded below homotopy category; after localization it is identified with the single
functor through the quasi-isomorphisms `X[0] ⟶ I`, and the comparison map `F(I) ⟶ RF⁺(I)` is an
isomorphism on it because the terms of `I` are injective. A short exact sequence gives a
distinguished triangle of single complexes in `DerivedCategory.Plus C`
(`CategoryTheory.ShortComplex.ShortExact.plusSingleTriangle`), the triangulated functor
`RF⁺` preserves it, and the connecting morphism is that of the long exact cohomology sequence of
the image triangle
(`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyIso_hom_app_comp_rightDerivedδ`).

The analogous comparison for the unbounded right derived functor, which needs K-injective
resolutions of all complexes, is `CategoryTheory.Functor.rightDerivedFunctorHomologyIso`; this file
reuses its natural quasi-isomorphisms `X[0] ⟶ I` into injective resolutions
(`TauCeti.singleToInjectiveResolutions`) and its identification of the cohomology of `F(I)` with
`RⁿF(X)` (`CategoryTheory.Functor.extendInjectiveResolutionsHomologyIso`).

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Section 2.5 (right derived functors form a cohomological δ-functor) and Section 10.5 (total
  derived functors on derived categories).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Functor Pretriangulated

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]

namespace TauCeti

variable (C) in
/-- The injective resolutions of objects, extended by zero to complexes indexed by `ℤ`, as a
functor to the bounded below homotopy category. -/
private def injectiveResolutionsPlus : C ⥤ HomotopyCategory.Plus C :=
  (HomotopyCategory.plus C).lift
    (injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C)
    (fun X ↦ (HomotopyCategory.plus_quotient_obj_iff _).2
      ⟨0, inferInstanceAs ((injectiveResolution X).cochainComplex.IsStrictlyGE 0)⟩)

/-- The functor `TauCeti.injectiveResolutionsPlus C` is induced by the injective resolutions,
extended by zero to complexes indexed by `ℤ`. -/
private def injectiveResolutionsPlusCompιIso :
    injectiveResolutionsPlus C ⋙ HomotopyCategory.Plus.ι C ≅
      injectiveResolutions C ⋙ ComplexShape.embeddingUpNat.extendHomotopyFunctor C :=
  ObjectProperty.liftCompιIso _ _ _

private instance (X : C) (n : ℤ) : Injective (((injectiveResolutionsPlus C).obj X).obj.as.X n) :=
  inferInstanceAs (Injective ((injectiveResolution X).cochainComplex.X n))

variable [HasDerivedCategory.{w} C]

variable (C) in
/-- In the bounded below derived category, an object `X` placed in degree `0` is identified with
its injective resolution, naturally in `X`, through the quasi-isomorphism `X[0] ⟶ I`. -/
private def singleFunctorPlusIsoInjectiveResolutionsPlusCompQh :
    Plus.singleFunctor C 0 ≅ injectiveResolutionsPlus C ⋙ Plus.Qh :=
  ((DerivedCategory.TStructure.t (C := C)).plus.fullyFaithfulι.whiskeringRight C).preimageIso
    (Plus.singleFunctorιIso C 0 ≪≫ singleFunctorIsoCompQ C 0 ≪≫
      isoWhiskerLeft _ (quotientCompQhIso C).symm ≪≫
      asIso (whiskerRight singleToInjectiveResolutions Qh) ≪≫
      isoWhiskerRight (injectiveResolutionsPlusCompιIso (C := C)).symm Qh ≪≫
      isoWhiskerLeft (injectiveResolutionsPlus C) (Plus.QhCompιIsoιCompQh C).symm)

end TauCeti

namespace CategoryTheory.Functor

variable [HasDerivedCategory.{w} C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasDerivedCategory.{w'} D] (F : C ⥤ D) [F.Additive]

private instance : IsIso (whiskerLeft (TauCeti.injectiveResolutionsPlus C)
    F.rightDerivedFunctorPlusUnith) :=
  have (X : C) : IsIso ((whiskerLeft (TauCeti.injectiveResolutionsPlus C)
      F.rightDerivedFunctorPlusUnith).app X) :=
    inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnith.app _))
  NatIso.isIso_of_isIso_app _

/-- The cohomology of the bounded below right derived functor `RF⁺` on an object `X` placed in
degree `0` is the classical right derived functor: `Hⁿ(RF⁺(X[0])) ≅ RⁿF(X)`, naturally in `X`. -/
def rightDerivedFunctorPlusHomologyIso (n : ℕ) :
    Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n ≅
      F.rightDerived n :=
  isoWhiskerRight (TauCeti.singleFunctorPlusIsoInjectiveResolutionsPlusCompQh C)
      (F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n) ≪≫
    isoWhiskerRight (asIso (whiskerLeft (TauCeti.injectiveResolutionsPlus C)
      F.rightDerivedFunctorPlusUnith)).symm (Plus.homologyFunctor D n) ≪≫
    isoWhiskerLeft (TauCeti.injectiveResolutionsPlus C ⋙ F.mapHomotopyCategoryPlus)
      (isoWhiskerRight (Plus.QhCompιIsoιCompQh D) (homologyFunctor D n)) ≪≫
    isoWhiskerLeft (TauCeti.injectiveResolutionsPlus C)
      (isoWhiskerRight F.mapHomotopyCategoryPlusCompι (Qh ⋙ homologyFunctor D n)) ≪≫
    isoWhiskerRight (TauCeti.injectiveResolutionsPlusCompιIso (C := C))
      (F.mapHomotopyCategory _ ⋙ Qh ⋙ homologyFunctor D n) ≪≫
    F.extendInjectiveResolutionsHomologyIso n

variable {S : ShortComplex C} (hS : S.ShortExact)

private lemma mapTriangle_obj_plusSingleTriangle_distinguished :
    F.rightDerivedFunctorPlus.mapTriangle.obj hS.plusSingleTriangle ∈ distTriang _ :=
  F.rightDerivedFunctorPlus.map_distinguished _ hS.plusSingleTriangle_distinguished

/-- The connecting morphism of the long exact cohomology sequence of the image under `RF⁺` of the
triangle of single complexes of a short exact sequence, with source and target written as values
of `Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n`. -/
private def plusHomologyδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n₀).obj S.X₃ ⟶
      (Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n₁).obj
        S.X₁ :=
  (Plus.homologyFunctor D 0).homologySequenceδ
    (F.rightDerivedFunctorPlus.mapTriangle.obj hS.plusSingleTriangle) n₀ n₁ (by lia)

/-- The connecting morphism `RⁿF(X₃) ⟶ Rⁿ⁺¹F(X₁)` of the long exact sequence of right derived
functors attached to a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`. -/
def rightDerivedδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁ := by lia) :
    (F.rightDerived n₀).obj S.X₃ ⟶ (F.rightDerived n₁).obj S.X₁ :=
  (F.rightDerivedFunctorPlusHomologyIso n₀).inv.app S.X₃ ≫ F.plusHomologyδ hS n₀ n₁ h ≫
    (F.rightDerivedFunctorPlusHomologyIso n₁).hom.app S.X₁

/-- Through the identifications `Hⁿ(RF⁺(X[0])) ≅ RⁿF(X)`, the connecting morphism of the long
exact sequence of right derived functors is the connecting morphism of the long exact cohomology
sequence of the distinguished triangle obtained by applying `RF⁺` to the triangle of single
complexes of the short exact sequence. -/
@[reassoc]
lemma rightDerivedFunctorPlusHomologyIso_hom_app_comp_rightDerivedδ (n₀ n₁ : ℕ)
    (h : n₀ + 1 = n₁) :
    (F.rightDerivedFunctorPlusHomologyIso n₀).hom.app S.X₃ ≫ F.rightDerivedδ hS n₀ n₁ h =
      (Plus.homologyFunctor D 0).homologySequenceδ
        (F.rightDerivedFunctorPlus.mapTriangle.obj hS.plusSingleTriangle) n₀ n₁ (by lia) ≫
      (F.rightDerivedFunctorPlusHomologyIso n₁).hom.app S.X₁ := by
  rw [rightDerivedδ, Iso.hom_inv_id_app_assoc]
  -- `plusHomologyδ` is `homologySequenceδ` with its source and target written as values of
  -- `Plus.homologyFunctor D n`, which is by definition the `n`th shift of
  -- `Plus.homologyFunctor D 0`.
  rfl

/-- The composite `RⁿF(X₃) ⟶ Rⁿ⁺¹F(X₁) ⟶ Rⁿ⁺¹F(X₂)` vanishes. -/
@[reassoc (attr := simp)]
lemma rightDerivedδ_comp (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    F.rightDerivedδ hS n₀ n₁ h ≫ (F.rightDerived n₁).map S.f = 0 := by
  have key : F.plusHomologyδ hS n₀ n₁ h ≫ (Plus.homologyFunctor D n₁).map
      (F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map S.f)) = 0 :=
    (Plus.homologyFunctor D 0).homologySequenceδ_comp _
      (F.mapTriangle_obj_plusSingleTriangle_distinguished hS) _ _ _
  rw [rightDerivedδ, Category.assoc, Category.assoc,
    ← (F.rightDerivedFunctorPlusHomologyIso n₁).hom.naturality S.f]
  simp only [Functor.comp_map, reassoc_of% key, Limits.zero_comp,
    Limits.comp_zero]

/-- The composite `RⁿF(X₂) ⟶ RⁿF(X₃) ⟶ Rⁿ⁺¹F(X₁)` vanishes. -/
@[reassoc (attr := simp)]
lemma comp_rightDerivedδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (F.rightDerived n₀).map S.g ≫ F.rightDerivedδ hS n₀ n₁ h = 0 := by
  have key : (Plus.homologyFunctor D n₀).map
      (F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map S.g)) ≫
        F.plusHomologyδ hS n₀ n₁ h = 0 :=
    (Plus.homologyFunctor D 0).comp_homologySequenceδ _
      (F.mapTriangle_obj_plusSingleTriangle_distinguished hS) _ _ _
  rw [← cancel_epi ((F.rightDerivedFunctorPlusHomologyIso n₀).hom.app S.X₂),
    ← (F.rightDerivedFunctorPlusHomologyIso n₀).hom.naturality_assoc S.g, rightDerivedδ,
    Iso.hom_inv_id_app_assoc]
  simp only [Functor.comp_map, reassoc_of% key, Limits.zero_comp,
    Limits.comp_zero]

include hS in
/-- Exactness of `RⁿF(X₁) ⟶ RⁿF(X₂) ⟶ RⁿF(X₃)`. -/
lemma rightDerived_exact₂ (n : ℕ) :
    (ShortComplex.mk ((F.rightDerived n).map S.f) ((F.rightDerived n).map S.g)
      (by rw [← Functor.map_comp, S.zero, Functor.map_zero])).Exact :=
  ShortComplex.exact_of_iso
    (ShortComplex.isoMk ((F.rightDerivedFunctorPlusHomologyIso n).app S.X₁)
      ((F.rightDerivedFunctorPlusHomologyIso n).app S.X₂)
      ((F.rightDerivedFunctorPlusHomologyIso n).app S.X₃)
      ((F.rightDerivedFunctorPlusHomologyIso n).hom.naturality S.f).symm
      ((F.rightDerivedFunctorPlusHomologyIso n).hom.naturality S.g).symm)
    ((Plus.homologyFunctor D 0).homologySequence_exact₂ _
      (F.mapTriangle_obj_plusSingleTriangle_distinguished hS) n)

/-- Exactness of `RⁿF(X₂) ⟶ RⁿF(X₃) ⟶ Rⁿ⁺¹F(X₁)`. -/
lemma rightDerived_exact₃ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (ShortComplex.mk _ _ (F.comp_rightDerivedδ hS n₀ n₁ h)).Exact :=
  ShortComplex.exact_of_iso
    (ShortComplex.isoMk ((F.rightDerivedFunctorPlusHomologyIso n₀).app S.X₂)
      ((F.rightDerivedFunctorPlusHomologyIso n₀).app S.X₃)
      ((F.rightDerivedFunctorPlusHomologyIso n₁).app S.X₁)
      ((F.rightDerivedFunctorPlusHomologyIso n₀).hom.naturality S.g).symm
      (F.rightDerivedFunctorPlusHomologyIso_hom_app_comp_rightDerivedδ hS n₀ n₁ h))
    ((Plus.homologyFunctor D 0).homologySequence_exact₃ _
      (F.mapTriangle_obj_plusSingleTriangle_distinguished hS) n₀ n₁ (by lia))

/-- Exactness of `RⁿF(X₃) ⟶ Rⁿ⁺¹F(X₁) ⟶ Rⁿ⁺¹F(X₂)`. -/
lemma rightDerived_exact₁ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (ShortComplex.mk _ _ (F.rightDerivedδ_comp hS n₀ n₁ h)).Exact :=
  ShortComplex.exact_of_iso
    (ShortComplex.isoMk ((F.rightDerivedFunctorPlusHomologyIso n₀).app S.X₃)
      ((F.rightDerivedFunctorPlusHomologyIso n₁).app S.X₁)
      ((F.rightDerivedFunctorPlusHomologyIso n₁).app S.X₂)
      (F.rightDerivedFunctorPlusHomologyIso_hom_app_comp_rightDerivedδ hS n₀ n₁ h)
      ((F.rightDerivedFunctorPlusHomologyIso n₁).hom.naturality S.f).symm)
    ((Plus.homologyFunctor D 0).homologySequence_exact₁ _
      (F.mapTriangle_obj_plusSingleTriangle_distinguished hS) n₀ n₁ (by lia))

/-- The connecting morphisms of the long exact sequence of right derived functors are natural in
morphisms of short exact sequences. -/
@[reassoc]
lemma rightDerivedδ_naturality {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂) (h₁ : S₁.ShortExact)
    (h₂ : S₂.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (F.rightDerived n₀).map φ.τ₃ ≫ F.rightDerivedδ h₂ n₀ n₁ h =
      F.rightDerivedδ h₁ n₀ n₁ h ≫ (F.rightDerived n₁).map φ.τ₁ := by
  have key : (Plus.homologyFunctor D n₀).map
      (F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map φ.τ₃)) ≫
        F.plusHomologyδ h₂ n₀ n₁ h =
      F.plusHomologyδ h₁ n₀ n₁ h ≫ (Plus.homologyFunctor D n₁).map
        (F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map φ.τ₁)) :=
    (Plus.homologyFunctor D 0).homologySequenceδ_naturality
      (F.rightDerivedFunctorPlus.mapTriangle.map
        (ShortComplex.ShortExact.plusSingleTriangle.map h₁ h₂ φ)) _ _ _
  rw [← cancel_epi ((F.rightDerivedFunctorPlusHomologyIso n₀).hom.app S₁.X₃),
    ← (F.rightDerivedFunctorPlusHomologyIso n₀).hom.naturality_assoc φ.τ₃, rightDerivedδ,
    rightDerivedδ, Iso.hom_inv_id_app_assoc, Category.assoc, Iso.hom_inv_id_app_assoc,
    Category.assoc, ← (F.rightDerivedFunctorPlusHomologyIso n₁).hom.naturality φ.τ₁]
  simp only [Functor.comp_map, reassoc_of% key]

end CategoryTheory.Functor
