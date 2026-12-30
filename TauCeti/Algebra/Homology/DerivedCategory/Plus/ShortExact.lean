/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# The triangle of a short exact sequence of bounded below complexes

A short exact sequence `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` of bounded below cochain complexes in an abelian
category `C` gives a distinguished triangle `K₁ ⟶ K₂ ⟶ K₃ ⟶ K₁⟦1⟧` in the bounded below derived
category `D⁺(C)`. It is the triangle of Mathlib's `DerivedCategory.triangleOfSES` in `D(C)`, lifted
along the fully faithful inclusion `D⁺(C) ⥤ D(C)`.

## Main declarations

* `DerivedCategory.Plus.triangleOfSESδ`: the connecting morphism `K₃ ⟶ K₁⟦1⟧`, natural in the short
  exact sequence by `DerivedCategory.Plus.triangleOfSESδ_naturality`;
* `DerivedCategory.Plus.triangleOfSES`: the triangle, distinguished by
  `DerivedCategory.Plus.triangleOfSES_distinguished`.
-/

public section

open CategoryTheory Category Pretriangulated

namespace DerivedCategory.Plus

noncomputable section

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {S : ShortComplex (CochainComplex.Plus C)} (hS : (S.map (CochainComplex.Plus.ι C)).ShortExact)

/-- The connecting morphism `K₃ ⟶ K₁⟦1⟧` in the bounded below derived category of a short exact
sequence `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` of bounded below complexes. -/
def triangleOfSESδ : Q.obj S.X₃ ⟶ (Q.obj S.X₁)⟦(1 : ℤ)⟧ :=
  Plus.ι.preimage ((QCompιIso C).hom.app S.X₃ ≫ DerivedCategory.triangleOfSESδ hS ≫
    ((QCompιIso C).inv.app S.X₁)⟦(1 : ℤ)⟧' ≫ (Plus.ι.commShiftIso (1 : ℤ)).inv.app (Q.obj S.X₁))

/-- In the derived category, the connecting morphism of a short exact sequence of bounded below
complexes is Mathlib's `DerivedCategory.triangleOfSESδ`, through the identification
`DerivedCategory.Plus.QCompιIso`. -/
@[reassoc]
lemma ι_map_triangleOfSESδ :
    Plus.ι.map (triangleOfSESδ hS) ≫ (Plus.ι.commShiftIso (1 : ℤ)).hom.app (Q.obj S.X₁) ≫
        ((QCompιIso C).hom.app S.X₁)⟦(1 : ℤ)⟧' =
      (QCompιIso C).hom.app S.X₃ ≫ DerivedCategory.triangleOfSESδ hS := by
  have h : ((QCompιIso C).inv.app S.X₁)⟦(1 : ℤ)⟧' ≫
      ((QCompιIso C).hom.app S.X₁)⟦(1 : ℤ)⟧' = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  simp only [triangleOfSESδ, Functor.map_preimage, assoc, Iso.inv_hom_id_app_assoc, h]
  -- the remaining identity is that of the target of `DerivedCategory.triangleOfSESδ hS`, by the
  -- definition of the objects of `S.map (CochainComplex.Plus.ι C)`
  exact congrArg (_ ≫ ·) (comp_id _)

/-- The connecting morphism is natural in the short exact sequence. -/
@[reassoc]
lemma triangleOfSESδ_naturality {S₁ S₂ : ShortComplex (CochainComplex.Plus C)}
    (hS₁ : (S₁.map (CochainComplex.Plus.ι C)).ShortExact)
    (hS₂ : (S₂.map (CochainComplex.Plus.ι C)).ShortExact) (f : S₁ ⟶ S₂) :
    triangleOfSESδ hS₁ ≫ (Q.map f.τ₁)⟦(1 : ℤ)⟧' = Q.map f.τ₃ ≫ triangleOfSESδ hS₂ := by
  apply Plus.ι.map_injective
  have h₁ := (QCompιIso C).hom.naturality f.τ₁
  have h₃ := (QCompιIso C).hom.naturality f.τ₃
  have h := DerivedCategory.triangleOfSESδ_naturality hS₁ hS₂
    ((CochainComplex.Plus.ι C).mapShortComplex.map f)
  simp only [Functor.comp_map, Functor.mapShortComplex_map_τ₁,
    Functor.mapShortComplex_map_τ₃] at h₁ h₃ h
  rw [← cancel_mono ((Plus.ι.commShiftIso (1 : ℤ)).hom.app _ ≫
      ((QCompιIso C).hom.app S₂.X₁)⟦(1 : ℤ)⟧'), Functor.map_comp, Functor.map_comp, assoc, assoc,
    Functor.commShiftIso_hom_naturality_assoc, ι_map_triangleOfSESδ, reassoc_of% h₃, ← h,
    ← Functor.map_comp, h₁, Functor.map_comp, ι_map_triangleOfSESδ_assoc]

/-- The triangle `K₁ ⟶ K₂ ⟶ K₃ ⟶ K₁⟦1⟧` in the bounded below derived category of a short exact
sequence of bounded below complexes. -/
@[expose, simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃]
def triangleOfSES : Triangle (DerivedCategory.Plus C) :=
  Triangle.mk (Q.map S.f) (Q.map S.g) (triangleOfSESδ hS)

/-- The triangle of a short exact sequence of bounded below complexes is distinguished. -/
theorem triangleOfSES_distinguished :
    triangleOfSES hS ∈ distTriang (DerivedCategory.Plus C) := by
  rw [← Plus.ι.map_distinguished_iff]
  -- the maps of the two triangles are related by the naturality of `QCompιIso` and by
  -- `ι_map_triangleOfSESδ`
  refine isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished hS) _
    (Triangle.isoMk _ _ ((QCompιIso C).app S.X₁) ((QCompιIso C).app S.X₂)
      ((QCompιIso C).app S.X₃) ?_ ?_ ?_)
  · exact (QCompιIso C).hom.naturality S.f
  · exact (QCompιIso C).hom.naturality S.g
  · exact (assoc _ _ _).trans (ι_map_triangleOfSESδ hS)

end

end DerivedCategory.Plus
