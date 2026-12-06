/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Short exact triangles in the bounded below derived category

A short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in an abelian category gives a distinguished
triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` of single complexes in the derived category (Mathlib's
`CategoryTheory.ShortComplex.ShortExact.singleTriangle`). Its objects are bounded below, so it
lifts to the bounded below derived category `DerivedCategory.Plus`, where it is still
distinguished (`CategoryTheory.ShortComplex.ShortExact.plusSingleTriangle_distinguished`) and
natural in morphisms of short exact sequences
(`CategoryTheory.ShortComplex.ShortExact.plusSingleTriangle.map`). Functors defined only on the
bounded below derived category, such as Mathlib's right derived functors
`CategoryTheory.Functor.rightDerivedFunctorPlus`, can therefore be applied to it.

The lift follows Tau Ceti's `CategoryTheory.ShortComplex.ShortExact.boundedSingleTriangle` for the
bounded derived category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

namespace CategoryTheory.ShortComplex.ShortExact

variable {S : ShortComplex A}

open DerivedCategory.Plus in
/-- The triangle of bounded below single objects associated with a short exact sequence. Its
connecting morphism is the unique lift of the connecting morphism
`CategoryTheory.ShortComplex.ShortExact.singleδ` of the derived single triangle. -/
@[implicit_reducible, simps! obj₁ obj₂ obj₃ mor₁ mor₂]
noncomputable def plusSingleTriangle (hS : S.ShortExact) : Triangle (DerivedCategory.Plus A) :=
  Triangle.mk ((singleFunctor A 0).map S.f) ((singleFunctor A 0).map S.g)
    ((DerivedCategory.TStructure.t (C := A)).plus.fullyFaithfulι.preimage
      ((singleFunctorιIso A 0).hom.app S.X₃ ≫ hS.singleδ ≫
        ((singleFunctorιIso A 0).inv.app S.X₁)⟦(1 : ℤ)⟧' ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app ((singleFunctor A 0).obj S.X₁)))

open DerivedCategory.Plus in
/-- The inclusion sends the connecting morphism of the bounded below single triangle to that of
the derived single triangle. -/
lemma plusSingleTriangle_mor₃_hom (hS : S.ShortExact) :
    hS.plusSingleTriangle.mor₃.hom =
      (singleFunctorιIso A 0).hom.app S.X₃ ≫ hS.singleδ ≫
        ((singleFunctorιIso A 0).inv.app S.X₁)⟦(1 : ℤ)⟧' ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app ((singleFunctor A 0).obj S.X₁) :=
  (DerivedCategory.TStructure.t (C := A)).plus.fullyFaithfulι.map_preimage _

open DerivedCategory.Plus in
/-- Inclusion identifies the bounded below single triangle with the derived single triangle. -/
noncomputable def plusSingleTriangleιIso (hS : S.ShortExact) :
    DerivedCategory.Plus.ι.mapTriangle.obj hS.plusSingleTriangle ≅ hS.singleTriangle :=
  Triangle.isoMk _ _ ((singleFunctorιIso A 0).app S.X₁) ((singleFunctorιIso A 0).app S.X₂)
    ((singleFunctorιIso A 0).app S.X₃) ((singleFunctorιIso A 0).hom.naturality S.f)
    ((singleFunctorιIso A 0).hom.naturality S.g) (by
      simp [plusSingleTriangle_mor₃_hom, ← Functor.map_comp])

/-- The bounded below single triangle of a short exact sequence is distinguished. -/
lemma plusSingleTriangle_distinguished (hS : S.ShortExact) :
    hS.plusSingleTriangle ∈ distTriang (DerivedCategory.Plus A) :=
  (DerivedCategory.Plus.ι.map_distinguished_iff _).1 <|
    isomorphic_distinguished _ hS.singleTriangle_distinguished _ hS.plusSingleTriangleιIso

open DerivedCategory.Plus in
/-- The morphism of bounded below single triangles induced by a morphism of short exact
sequences. -/
@[simps]
noncomputable def plusSingleTriangle.map {S₁ S₂ : ShortComplex A} (h₁ : S₁.ShortExact)
    (h₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) : h₁.plusSingleTriangle ⟶ h₂.plusSingleTriangle where
  hom₁ := (singleFunctor A 0).map φ.τ₁
  hom₂ := (singleFunctor A 0).map φ.τ₂
  hom₃ := (singleFunctor A 0).map φ.τ₃
  comm₁ := by simp [← Functor.map_comp, φ.comm₁₂]
  comm₂ := by simp [← Functor.map_comp, φ.comm₂₃]
  comm₃ := by
    apply DerivedCategory.Plus.ι.map_injective
    have h := (singleTriangle.map h₁ h₂ φ).comm₃
    simp only [singleTriangle_mor₃, singleTriangle.map_hom₁, singleTriangle.map_hom₃] at h
    have c := DerivedCategory.Plus.ι.commShiftIso_inv_naturality
      ((singleFunctor A 0).map φ.τ₁) (1 : ℤ)
    have e₁ := (singleFunctorιIso A 0).inv.naturality φ.τ₁
    have e₃ := (singleFunctorιIso A 0).hom.naturality φ.τ₃
    simp only [Functor.comp_map, ObjectProperty.ι_map] at c e₁ e₃
    simp only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
      plusSingleTriangle_mor₃_hom, Category.assoc, ← c, ← Functor.map_comp_assoc, ← e₁,
      reassoc_of% e₃]
    rw [Functor.map_comp, Category.assoc, reassoc_of% h]

end CategoryTheory.ShortComplex.ShortExact
