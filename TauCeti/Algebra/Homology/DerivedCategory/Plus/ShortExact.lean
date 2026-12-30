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
  Plus.ι.preimage (DerivedCategory.triangleOfSESδ hS ≫
    (Plus.ι.commShiftIso (1 : ℤ)).inv.app (Q.obj S.X₁))

/-- In the derived category, the connecting morphism of a short exact sequence of bounded below
complexes is Mathlib's `DerivedCategory.triangleOfSESδ`. -/
@[reassoc]
lemma ι_map_triangleOfSESδ :
    Plus.ι.map (triangleOfSESδ hS) ≫ (Plus.ι.commShiftIso (1 : ℤ)).hom.app (Q.obj S.X₁) =
      DerivedCategory.triangleOfSESδ hS := by
  rw [triangleOfSESδ, Functor.map_preimage, assoc, Iso.inv_hom_id_app]
  exact comp_id _

/-- The connecting morphism is natural in the short exact sequence. -/
@[reassoc]
lemma triangleOfSESδ_naturality {S₁ S₂ : ShortComplex (CochainComplex.Plus C)}
    (hS₁ : (S₁.map (CochainComplex.Plus.ι C)).ShortExact)
    (hS₂ : (S₂.map (CochainComplex.Plus.ι C)).ShortExact) (f : S₁ ⟶ S₂) :
    triangleOfSESδ hS₁ ≫ (Q.map f.τ₁)⟦(1 : ℤ)⟧' = Q.map f.τ₃ ≫ triangleOfSESδ hS₂ := by
  apply Plus.ι.map_injective
  rw [← cancel_mono ((Plus.ι.commShiftIso (1 : ℤ)).hom.app _), Functor.map_comp, Functor.map_comp,
    assoc, assoc, Functor.commShiftIso_hom_naturality, ι_map_triangleOfSESδ_assoc,
    ι_map_triangleOfSESδ]
  -- `Plus.ι.map (Q.map g)` is by definition `DerivedCategory.Q.map g.hom`
  exact DerivedCategory.triangleOfSESδ_naturality hS₁ hS₂
    ((CochainComplex.Plus.ι C).mapShortComplex.map f)

/-- The triangle `K₁ ⟶ K₂ ⟶ K₃ ⟶ K₁⟦1⟧` in the bounded below derived category of a short exact
sequence of bounded below complexes. -/
@[expose, simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃]
def triangleOfSES : Triangle (DerivedCategory.Plus C) :=
  Triangle.mk (Q.map S.f) (Q.map S.g) (triangleOfSESδ hS)

/-- The triangle of a short exact sequence of bounded below complexes is distinguished. -/
theorem triangleOfSES_distinguished :
    triangleOfSES hS ∈ distTriang (DerivedCategory.Plus C) := by
  rw [← Plus.ι.map_distinguished_iff]
  refine isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished hS) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  -- the first two maps of both triangles are by definition `DerivedCategory.Q.map` of the maps of
  -- the short exact sequence
  · exact (comp_id _).trans (id_comp _).symm
  · exact (comp_id _).trans (id_comp _).symm
  · refine (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans ((comp_id _).trans ?_)
    exact (ι_map_triangleOfSESδ hS).trans (id_comp _).symm

end

end DerivedCategory.Plus
