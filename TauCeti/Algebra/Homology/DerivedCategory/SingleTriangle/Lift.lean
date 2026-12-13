/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Short exact triangles in triangulated subcategories of the derived category

A short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in an abelian category gives a distinguished
triangle `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` of single complexes in the derived category (Mathlib's
`CategoryTheory.ShortComplex.ShortExact.singleTriangle`). For a triangulated subcategory `P` of
the derived category containing every object placed in degree `0`, such as the bounded or the
bounded below derived category, this triangle lifts to `P`
(`CategoryTheory.ShortComplex.ShortExact.liftSingleTriangle`), where it is still distinguished
(`CategoryTheory.ShortComplex.ShortExact.liftSingleTriangle_distinguished`) and natural in
morphisms of short exact sequences
(`CategoryTheory.ShortComplex.ShortExact.liftSingleTriangle.map`).
Functors defined only on `P`, such as Mathlib's bounded below right derived functors
`CategoryTheory.Functor.rightDerivedFunctorPlus`, can therefore be applied to it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

namespace CategoryTheory.ShortComplex.ShortExact

variable (P : ObjectProperty (DerivedCategory A)) [P.IsTriangulated]
  (hP : ∀ X, P ((DerivedCategory.singleFunctor A 0).obj X)) {S : ShortComplex A}

/-- The triangle of single objects associated with a short exact sequence, lifted to a
triangulated subcategory `P` of the derived category containing the objects placed in degree `0`.
Its connecting morphism is the unique lift of the connecting morphism
`CategoryTheory.ShortComplex.ShortExact.singleδ` of the derived single triangle. -/
@[implicit_reducible, simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃]
noncomputable def liftSingleTriangle (hS : S.ShortExact) : Triangle P.FullSubcategory :=
  Triangle.mk ((P.lift (DerivedCategory.singleFunctor A 0) hP).map S.f)
    ((P.lift (DerivedCategory.singleFunctor A 0) hP).map S.g)
    (P.fullyFaithfulι.preimage
      (hS.singleδ ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app
        ((P.lift (DerivedCategory.singleFunctor A 0) hP).obj S.X₁)))

/-- Inclusion identifies the lifted single triangle with the derived single triangle. -/
@[simps!]
noncomputable def liftSingleTriangleιIso (hS : S.ShortExact) :
    P.ι.mapTriangle.obj (hS.liftSingleTriangle P hP) ≅ hS.singleTriangle := by
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ <;>
    simp [ObjectProperty.lift]

/-- The lifted single triangle of a short exact sequence is distinguished. -/
lemma liftSingleTriangle_distinguished (hS : S.ShortExact) :
    hS.liftSingleTriangle P hP ∈ distTriang P.FullSubcategory :=
  (P.ι.map_distinguished_iff _).1 <|
    isomorphic_distinguished _ hS.singleTriangle_distinguished _ (hS.liftSingleTriangleιIso P hP)

/-- The connecting morphism of the lifted single triangle is natural in morphisms of short exact
sequences. -/
@[reassoc]
lemma liftSingleTriangle_mor₃_naturality {S₁ S₂ : ShortComplex A} (φ : S₁ ⟶ S₂)
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) :
    (P.lift (DerivedCategory.singleFunctor A 0) hP).map φ.τ₃ ≫ (h₂.liftSingleTriangle P hP).mor₃ =
      (h₁.liftSingleTriangle P hP).mor₃ ≫
        ((P.lift (DerivedCategory.singleFunctor A 0) hP).map φ.τ₁)⟦(1 : ℤ)⟧' := by
  apply P.ι.map_injective
  have h := (singleTriangle.map h₁ h₂ φ).comm₃
  simp only [singleTriangle_mor₃, singleTriangle.map_hom₁, singleTriangle.map_hom₃] at h
  simpa [← reassoc_of% h] using
    h₁.singleδ ≫= P.ι.commShiftIso_inv_naturality
      ((P.lift (DerivedCategory.singleFunctor A 0) hP).map φ.τ₁) (1 : ℤ)

/-- The morphism of lifted single triangles induced by a morphism of short exact sequences. -/
@[simps]
noncomputable def liftSingleTriangle.map {S₁ S₂ : ShortComplex A} (h₁ : S₁.ShortExact)
    (h₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) :
    h₁.liftSingleTriangle P hP ⟶ h₂.liftSingleTriangle P hP where
  hom₁ := (P.lift (DerivedCategory.singleFunctor A 0) hP).map φ.τ₁
  hom₂ := (P.lift (DerivedCategory.singleFunctor A 0) hP).map φ.τ₂
  hom₃ := (P.lift (DerivedCategory.singleFunctor A 0) hP).map φ.τ₃
  comm₁ := by ext; simp [← Functor.map_comp, φ.comm₁₂]
  comm₂ := by ext; simp [← Functor.map_comp, φ.comm₂₃]
  comm₃ := (liftSingleTriangle_mor₃_naturality P hP φ h₁ h₂).symm

end CategoryTheory.ShortComplex.ShortExact
