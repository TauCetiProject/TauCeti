/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.BifunctorShift

/-!
# Shifts of bifunctor totalizations

For a bifunctor `F`, Mathlib's `CochainComplex.mapBifunctorShift₁Iso` identifies the total complex
of `F(K⟦n⟧, L)` with the shift by `n` of the total complex of `F(K, L)`. This file records that it
is the identity on each summand `F(K.X (p + n), L.X q)`, with the shifted degrees written as sums.

## Main declarations

* `CochainComplex.ι_mapBifunctorShift₁Iso_hom_f_add`: the isomorphism is the identity on each
  summand.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]

variable [Preadditive C₁] [HasZeroMorphisms C₂] [Preadditive D]
  (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ)
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X₁ : C₁, (F.obj X₁).PreservesZeroMorphisms]
  [HasMapBifunctor K L F]

/-- On the summand `F(K.X (p + n), L.X q)`, the isomorphism `F(K⟦n⟧, L) ≅ F(K, L)⟦n⟧` is the
inclusion. -/
@[reassoc]
lemma ι_mapBifunctorShift₁Iso_hom_f_add (n p q i : ℤ) (h : p + q = i) :
    ιMapBifunctor (K⟦n⟧) L F p q i h ≫ (mapBifunctorShift₁Iso K L F n).hom.f i =
      ιMapBifunctor K L F (p + n) q (i + n) (by lia) := by
  simp [ι_mapBifunctorShift₁Iso_hom_f K L F n p q i h (p + n) (i + n) rfl rfl]

end CochainComplex
