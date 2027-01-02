/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Plus.SingleTriangle
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Homology
public import TauCeti.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.TStructure
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Triangulated.MapTriangle

/-!
# The long exact sequence of right derived functors

Let `F : C ⥤ D` be an additive functor between abelian categories, where `C` has enough
injectives. Mathlib's classical right derived functors `RⁿF` (`CategoryTheory.Functor.rightDerived`)
are defined by applying `F` to chosen injective resolutions, and they come with no connecting
morphisms. This file constructs, for a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in `C`,
the connecting morphisms `RⁿF(X₃) ⟶ Rⁿ⁺¹F(X₁)` (`CategoryTheory.Functor.rightDerivedδ`), and
shows that they make

`0 ⟶ R⁰F(X₁) ⟶ ⋯ ⟶ RⁿF(X₁) ⟶ RⁿF(X₂) ⟶ RⁿF(X₃) ⟶ Rⁿ⁺¹F(X₁) ⟶ Rⁿ⁺¹F(X₂) ⟶ ⋯`

a long exact sequence (`CategoryTheory.Functor.rightDerived_exact₁`,
`CategoryTheory.Functor.rightDerived_exact₂` and `CategoryTheory.Functor.rightDerived_exact₃`),
natural in morphisms of short exact sequences
(`CategoryTheory.Functor.rightDerivedδ_naturality`) and in `F`
(`CategoryTheory.Functor.rightDerivedδ_naturality_functor`).
If `RⁿF(X₂)` and `Rⁿ⁺¹F(X₂)` vanish, the
connecting morphism is an isomorphism `RⁿF(X₃) ≅ Rⁿ⁺¹F(X₁)`
(`CategoryTheory.Functor.rightDerivedδIso`). At its left end, `R⁰F` is left exact
(`CategoryTheory.Functor.preservesFiniteLimits_rightDerived_zero`), even when `F` is not: in the
bounded below derived category, `RF⁺(X[0])` has no cohomology in negative degrees
(`CategoryTheory.Functor.isGE_rightDerivedFunctorPlus_obj`). As a consequence of
the long exact sequence, a left exact functor sends a short exact sequence with `R¹F(X₁) = 0` to a
short exact sequence (`CategoryTheory.Functor.shortExact_map_of_isZero_rightDerived_one`).
If instead `R¹F(X₂) = 0`, then `R¹F(X₁)` is the cokernel of `F(X₂) ⟶ F(X₃)`
(`CategoryTheory.Functor.rightDerivedOneIsoCokernelOfIsZero`).

The construction goes through Mathlib's bounded below right derived functor
`F.rightDerivedFunctorPlus : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D`, which needs only
enough injectives, and whose cohomology on an object placed in degree `0` is the classical right
derived functor (`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyIso`). A short exact
sequence gives a distinguished triangle of single complexes in `DerivedCategory.Plus C`
(`CategoryTheory.ShortComplex.ShortExact.plusSingleTriangle`), the triangulated functor `RF⁺`
preserves it, and the connecting morphism is that of the long exact cohomology sequence of the
image triangle
(`CategoryTheory.Functor.rightDerivedFunctorPlusHomologyIso_hom_app_comp_rightDerivedδ`). The
connecting morphisms are defined with Mathlib's standard construction of derived categories
(`HasDerivedCategory.standard`); apart from that comparison lemma, the statements involve no
derived category.

The criteria for the connecting morphism to be a monomorphism, an epimorphism or an isomorphism
(`CategoryTheory.Functor.mono_rightDerivedδ`, `CategoryTheory.Functor.epi_rightDerivedδ`,
`CategoryTheory.Functor.isIso_rightDerivedδ` and `CategoryTheory.Functor.rightDerivedδIso`) are
modelled on Mathlib's API for the homology sequence of a short exact sequence of complexes:
`CategoryTheory.ShortComplex.ShortExact.mono_δ`, `CategoryTheory.ShortComplex.ShortExact.epi_δ`,
`CategoryTheory.ShortComplex.ShortExact.isIso_δ` and
`CategoryTheory.ShortComplex.ShortExact.δIso`. The two lemmas cancelling the connecting morphism
against the inverse of that isomorphism (`CategoryTheory.Functor.rightDerivedδIso_hom_inv_id` and
`CategoryTheory.Functor.rightDerivedδIso_inv_hom_id`) follow Mathlib's
`HomologicalComplex.iCyclesIso_hom_inv_id` and `HomologicalComplex.iCyclesIso_inv_hom_id`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Section 2.5 (right derived functors form a cohomological δ-functor) and Section 10.5 (total
  derived functors on derived categories).
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Functor Pretriangulated

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

namespace CategoryTheory.Functor

section

/- The connecting morphisms are defined with Mathlib's standard construction of derived
categories. Only the comparison lemma
`rightDerivedFunctorPlusHomologyIso_hom_app_comp_rightDerivedδ` mentions derived categories; the
other statements are about the classical right derived functors alone. -/
attribute [local instance] HasDerivedCategory.standard

variable {S : ShortComplex C} (hS : S.ShortExact)

private lemma mapTriangle_obj_plusSingleTriangle_distinguished :
    F.rightDerivedFunctorPlus.mapTriangle.obj hS.plusSingleTriangle ∈ distTriang _ :=
  F.rightDerivedFunctorPlus.map_distinguished _ hS.plusSingleTriangle_distinguished

/-- The connecting morphism of the long exact cohomology sequence of the image under `RF⁺` of the
triangle of single complexes of a short exact sequence, with source and target written as values
of `Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n`.

This typechecks because Mathlib's shift sequence on `Plus.homologyFunctor D 0` is that of
`Plus.ι ⋙ DerivedCategory.homologyFunctor D 0`, whose `n`th shift is by definition
`Plus.ι ⋙ DerivedCategory.homologyFunctor D n`, that is `Plus.homologyFunctor D n`. The lemmas
below use this definitional equality to read the exactness and naturality statements of
`Functor.homologySequenceδ` in terms of `Plus.homologyFunctor D n`. -/
private def plusHomologyδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n₀).obj S.X₃ ⟶
      (Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n₁).obj
        S.X₁ :=
  (Plus.homologyFunctor D 0).homologySequenceδ
    (F.rightDerivedFunctorPlus.mapTriangle.obj hS.plusSingleTriangle) n₀ n₁ (by lia)

/-- The connecting morphism `RⁿF(X₃) ⟶ Rⁿ⁺¹F(X₁)` of the long exact sequence of right derived
functors attached to a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`. It is defined with Mathlib's
standard construction of derived categories (`HasDerivedCategory.standard`). -/
def rightDerivedδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁ := by lia) :
    (F.rightDerived n₀).obj S.X₃ ⟶ (F.rightDerived n₁).obj S.X₁ :=
  (F.rightDerivedFunctorPlusHomologyIso n₀).inv.app S.X₃ ≫ F.plusHomologyδ hS n₀ n₁ h ≫
    (F.rightDerivedFunctorPlusHomologyIso n₁).hom.app S.X₁

/-- Through the identifications `Hⁿ(RF⁺(X[0])) ≅ RⁿF(X)` for Mathlib's standard derived
categories, the connecting morphism of the long exact sequence of right derived functors is the
connecting morphism of the long exact cohomology sequence of the distinguished triangle obtained by
applying `RF⁺` to the triangle of single complexes of the short exact sequence. -/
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
  simp [rightDerivedδ, ← NatTrans.naturality, reassoc_of% key]

/-- The composite `RⁿF(X₂) ⟶ RⁿF(X₃) ⟶ Rⁿ⁺¹F(X₁)` vanishes. -/
@[reassoc (attr := simp)]
lemma comp_rightDerivedδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (F.rightDerived n₀).map S.g ≫ F.rightDerivedδ hS n₀ n₁ h = 0 := by
  have key : (Plus.homologyFunctor D n₀).map
      (F.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map S.g)) ≫
        F.plusHomologyδ hS n₀ n₁ h = 0 :=
    (Plus.homologyFunctor D 0).comp_homologySequenceδ _
      (F.mapTriangle_obj_plusSingleTriangle_distinguished hS) _ _ _
  rw [← cancel_epi ((F.rightDerivedFunctorPlusHomologyIso n₀).hom.app S.X₂)]
  simp [rightDerivedδ, ← NatTrans.naturality_assoc, reassoc_of% key]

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

/-- The connecting morphism `RⁿF(X₃) ⟶ Rⁿ⁺¹F(X₁)` is a monomorphism when `RⁿF(X₂)` vanishes. -/
lemma mono_rightDerivedδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (h₀ : Limits.IsZero ((F.rightDerived n₀).obj S.X₂)) : Mono (F.rightDerivedδ hS n₀ n₁ h) :=
  (F.rightDerived_exact₃ hS n₀ n₁ h).mono_g (h₀.eq_of_src _ _)

/-- The connecting morphism `RⁿF(X₃) ⟶ Rⁿ⁺¹F(X₁)` is an epimorphism when `Rⁿ⁺¹F(X₂)` vanishes. -/
lemma epi_rightDerivedδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (h₁ : Limits.IsZero ((F.rightDerived n₁).obj S.X₂)) : Epi (F.rightDerivedδ hS n₀ n₁ h) :=
  (F.rightDerived_exact₁ hS n₀ n₁ h).epi_f (h₁.eq_of_tgt _ _)

/-- The connecting morphism `RⁿF(X₃) ⟶ Rⁿ⁺¹F(X₁)` is an isomorphism when `RⁿF(X₂)` and
`Rⁿ⁺¹F(X₂)` vanish. -/
lemma isIso_rightDerivedδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (h₀ : Limits.IsZero ((F.rightDerived n₀).obj S.X₂))
    (h₁ : Limits.IsZero ((F.rightDerived n₁).obj S.X₂)) :
    IsIso (F.rightDerivedδ hS n₀ n₁ h) :=
  have := F.mono_rightDerivedδ hS n₀ n₁ h h₀
  have := F.epi_rightDerivedδ hS n₀ n₁ h h₁
  isIso_of_mono_of_epi _

/-- The isomorphism `RⁿF(X₃) ≅ Rⁿ⁺¹F(X₁)` given by the connecting morphism of a short exact
sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` with `RⁿF(X₂) = 0` and `Rⁿ⁺¹F(X₂) = 0`. For `X₂` injective and
`n ≥ 1`, `CategoryTheory.Functor.rightDerivedObjX₁IsoOfShortExact` is an isomorphism between the
same objects in the other direction, defined without the connecting morphism. -/
def rightDerivedδIso (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (h₀ : Limits.IsZero ((F.rightDerived n₀).obj S.X₂))
    (h₁ : Limits.IsZero ((F.rightDerived n₁).obj S.X₂)) :
    (F.rightDerived n₀).obj S.X₃ ≅ (F.rightDerived n₁).obj S.X₁ :=
  have := F.isIso_rightDerivedδ hS n₀ n₁ h h₀ h₁
  asIso (F.rightDerivedδ hS n₀ n₁ h)

/-- The forward map of `CategoryTheory.Functor.rightDerivedδIso` is the connecting morphism. -/
@[simp]
lemma rightDerivedδIso_hom (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (h₀ : Limits.IsZero ((F.rightDerived n₀).obj S.X₂))
    (h₁ : Limits.IsZero ((F.rightDerived n₁).obj S.X₂)) :
    (F.rightDerivedδIso hS n₀ n₁ h h₀ h₁).hom = F.rightDerivedδ hS n₀ n₁ h := (rfl)

/-- The connecting morphism followed by the inverse of `CategoryTheory.Functor.rightDerivedδIso` is
the identity. -/
@[reassoc (attr := simp)]
lemma rightDerivedδIso_hom_inv_id (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (h₀ : Limits.IsZero ((F.rightDerived n₀).obj S.X₂))
    (h₁ : Limits.IsZero ((F.rightDerived n₁).obj S.X₂)) :
    F.rightDerivedδ hS n₀ n₁ h ≫ (F.rightDerivedδIso hS n₀ n₁ h h₀ h₁).inv = 𝟙 _ :=
  (F.rightDerivedδIso hS n₀ n₁ h h₀ h₁).hom_inv_id

/-- The inverse of `CategoryTheory.Functor.rightDerivedδIso` followed by the connecting morphism is
the identity. -/
@[reassoc (attr := simp)]
lemma rightDerivedδIso_inv_hom_id (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (h₀ : Limits.IsZero ((F.rightDerived n₀).obj S.X₂))
    (h₁ : Limits.IsZero ((F.rightDerived n₁).obj S.X₂)) :
    (F.rightDerivedδIso hS n₀ n₁ h h₀ h₁).inv ≫ F.rightDerivedδ hS n₀ n₁ h = 𝟙 _ :=
  (F.rightDerivedδIso hS n₀ n₁ h h₀ h₁).inv_hom_id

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
        (ShortComplex.ShortExact.liftSingleTriangle.map _ _ h₁ h₂ φ)) _ _ _
  rw [← cancel_epi ((F.rightDerivedFunctorPlusHomologyIso n₀).hom.app S₁.X₃)]
  simp [rightDerivedδ, ← NatTrans.naturality_assoc, ← NatTrans.naturality, reassoc_of% key]

/-- The connecting morphisms of the long exact sequence of right derived functors are natural in
the functor. -/
@[reassoc]
lemma rightDerivedδ_naturality_functor {F₁ F₂ : C ⥤ D} [F₁.Additive] [F₂.Additive] (τ : F₁ ⟶ F₂)
    {S : ShortComplex C} (hS : S.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    (τ.rightDerived n₀).app S.X₃ ≫ F₂.rightDerivedδ hS n₀ n₁ h =
      F₁.rightDerivedδ hS n₀ n₁ h ≫ (τ.rightDerived n₁).app S.X₁ := by
  have key : (Plus.homologyFunctor D n₀).map
      (τ.rightDerivedFunctorPlus.app ((Plus.singleFunctor C 0).obj S.X₃)) ≫
        F₂.plusHomologyδ hS n₀ n₁ h =
      F₁.plusHomologyδ hS n₀ n₁ h ≫ (Plus.homologyFunctor D n₁).map
        (τ.rightDerivedFunctorPlus.app ((Plus.singleFunctor C 0).obj S.X₁)) :=
    -- `plusHomologyδ` is `homologySequenceδ` of the image triangle by definition.
    (Plus.homologyFunctor D 0).homologySequenceδ_naturality
      ((NatTrans.mapTriangle τ.rightDerivedFunctorPlus).app hS.plusSingleTriangle) _ _ _
  rw [← cancel_epi ((F₁.rightDerivedFunctorPlusHomologyIso n₀).hom.app S.X₃),
    ← reassoc_of% rightDerivedFunctorPlusHomologyIso_hom_app_naturality_functor τ n₀ S.X₃]
  simp [rightDerivedδ, ← rightDerivedFunctorPlusHomologyIso_hom_app_naturality_functor,
    reassoc_of% key]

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

include hS in
/-- A left exact functor sends a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` with
`R¹F(X₁) = 0` to a short exact sequence: by the long exact sequence, `R⁰F(X₂) ⟶ R⁰F(X₃)` is an
epimorphism, and `R⁰F` is `F`. -/
lemma shortExact_map_of_isZero_rightDerived_one [Limits.PreservesFiniteLimits F]
    (h : Limits.IsZero ((F.rightDerived 1).obj S.X₁)) : (S.map F).ShortExact := by
  have := hS.mono_f
  have : Epi ((F.rightDerived 0).map S.g) :=
    (F.rightDerived_exact₃ hS 0 1 rfl).epi_f (h.eq_of_tgt _ _)
  -- `F ⟶ R⁰F` is an isomorphism for left exact `F`, and natural in `S.g`
  have : Epi (F.map S.g ≫ F.toRightDerivedZero.app S.X₃) := by
    rw [F.toRightDerivedZero.naturality]
    infer_instance
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance
      mono_f := inferInstanceAs (Mono (F.map S.f))
      epi_g := (epi_comp_iff_of_isIso _ (F.toRightDerivedZero.app S.X₃)).1 this }

/-- **The first right derived functor as a cokernel.** For `F` left exact and `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`
short exact with `R¹F(X₂) = 0`, the object `R¹F(X₁)` is the cokernel of `F(X₂) ⟶ F(X₃)`. -/
def rightDerivedOneIsoCokernelOfIsZero [Limits.PreservesFiniteLimits F]
    (h₂ : Limits.IsZero ((F.rightDerived 1).obj S.X₂)) :
    (F.rightDerived 1).obj S.X₁ ≅ Limits.cokernel (F.map S.g) :=
  have := F.epi_rightDerivedδ hS 0 1 rfl h₂
  Limits.CokernelCofork.mapIsoOfIsColimit (F.rightDerived_exact₃ hS 0 1 rfl).gIsCokernel
    (kf' := .ofπ _ (Limits.cokernel.condition _)) (Limits.cokernelIsCokernel (F.map S.g))
    (Arrow.isoOfNatIso F.rightDerivedZeroIsoSelf (Arrow.mk S.g))

/-- The inverse of `rightDerivedOneIsoCokernelOfIsZero` is induced by the connecting morphism. -/
@[reassoc (attr := simp)]
lemma π_rightDerivedOneIsoCokernelOfIsZero_inv [Limits.PreservesFiniteLimits F]
    (h₂ : Limits.IsZero ((F.rightDerived 1).obj S.X₂)) :
    Limits.cokernel.π (F.map S.g) ≫ (F.rightDerivedOneIsoCokernelOfIsZero hS h₂).inv =
      F.rightDerivedZeroIsoSelf.inv.app S.X₃ ≫ F.rightDerivedδ hS 0 1 rfl :=
  Limits.CokernelCofork.π_mapOfIsColimit _ (Limits.cokernelIsCokernel (F.map S.g))
    (Arrow.isoOfNatIso F.rightDerivedZeroIsoSelf (Arrow.mk S.g)).inv

/-- `rightDerivedOneIsoCokernelOfIsZero` is natural in short exact sequences with `R¹F(X₂) = 0`. -/
@[reassoc]
lemma rightDerivedOneIsoCokernelOfIsZero_inv_naturality [Limits.PreservesFiniteLimits F]
    {T : ShortComplex C} (hT : T.ShortExact) (h₂ : Limits.IsZero ((F.rightDerived 1).obj S.X₂))
    (h₂' : Limits.IsZero ((F.rightDerived 1).obj T.X₂)) (φ : S ⟶ T) :
    Limits.cokernel.map _ _ (F.map φ.τ₂) (F.map φ.τ₃) (by simp only [← F.map_comp, φ.comm₂₃]) ≫
      (F.rightDerivedOneIsoCokernelOfIsZero hT h₂').inv =
        (F.rightDerivedOneIsoCokernelOfIsZero hS h₂).inv ≫ (F.rightDerived 1).map φ.τ₁ := by
  rw [← cancel_epi (Limits.cokernel.π (F.map S.g))]
  simp [← F.rightDerivedδ_naturality φ hS hT]

include hS in
/-- The map `R⁰F(X₁) ⟶ R⁰F(X₂)` of a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is a
monomorphism: the long exact sequence starts with `0 ⟶ R⁰F(X₁)`. -/
private lemma mono_rightDerived_zero_map_f : Mono ((F.rightDerived 0).map S.f) := by
  -- The third vertex `RF⁺(X₃[0])` of the image triangle has no cohomology in negative degrees.
  have hmono := Triangle.mono_homologyFunctor_map_mor₁_of_isGE _
    (Plus.ι.map_distinguished _ (F.mapTriangle_obj_plusSingleTriangle_distinguished hS))
    ((Plus.isGE_ι_obj_iff _ 0).2 <|
      F.isGE_rightDerivedFunctorPlus_obj ((Plus.singleFunctor C 0).obj S.X₃) 0) le_rfl
  -- So `H⁰(RF⁺(S.f))` is a monomorphism, and it is `R⁰F(S.f)` up to isomorphism. It is restated
  -- here through the `ℕ`-indexed `Plus.homologyFunctor D (0 : ℕ)`, which is
  -- `Plus.ι ⋙ homologyFunctor D 0` by definition.
  have : Mono ((Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
      Plus.homologyFunctor D (0 : ℕ)).map S.f) := hmono
  rw [← Iso.inv_hom_id_app_assoc (F.rightDerivedFunctorPlusHomologyIso 0) S.X₁
    ((F.rightDerived 0).map S.f), ← NatTrans.naturality]
  infer_instance

/-- **`R⁰F` is left exact.** The zeroth right derived functor of an additive functor preserves
finite limits, even when `F` itself does not. -/
instance preservesFiniteLimits_rightDerived_zero :
    Limits.PreservesFiniteLimits (F.rightDerived 0) :=
  -- The sequence of `rightDerived_exact₂` is the image of `S` under `R⁰F` by definition.
  (F.rightDerived 0).preservesFiniteLimits_iff_forall_exact_map_and_mono.mpr fun _ hS ↦
    ⟨F.rightDerived_exact₂ hS 0, F.mono_rightDerived_zero_map_f hS⟩

end

end CategoryTheory.Functor
