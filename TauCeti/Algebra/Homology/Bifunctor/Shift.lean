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
For the shift by `0`, it also identifies that isomorphism and its analogue
`CochainComplex.mapBifunctorShift₂Iso` in the second variable with the maps induced by
`K⟦0⟧ ≅ K` and `L⟦0⟧ ≅ L`.

## Main declarations

* `CochainComplex.ι_mapBifunctorShift₁Iso_hom_f_add`: the isomorphism is the identity on each
  summand.
* `CochainComplex.mapBifunctorShift₁Iso_zero_hom`, `CochainComplex.mapBifunctorShift₂Iso_zero_hom`:
  the shift by `0`.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

section FirstVariable

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Preadditive C₁] [HasZeroMorphisms C₂] [Preadditive D]
  (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ)
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X₁ : C₁, (F.obj X₁).PreservesZeroMorphisms] (n : ℤ)
  [HasMapBifunctor K L F]

/-- On the summand `F(K.X (p + n), L.X q)`, the isomorphism `F(K⟦n⟧, L) ≅ F(K, L)⟦n⟧` is the
inclusion. -/
@[reassoc]
lemma ι_mapBifunctorShift₁Iso_hom_f_add (p q i : ℤ) (h : p + q = i) :
    ιMapBifunctor (K⟦n⟧) L F p q i h ≫ (mapBifunctorShift₁Iso K L F n).hom.f i =
      ιMapBifunctor K L F (p + n) q (i + n) (by lia) := by
  simp [ι_mapBifunctorShift₁Iso_hom_f K L F n p q i h (p + n) (i + n) rfl rfl]

/-- For the shift by `0`, the isomorphism `F(K⟦0⟧, L) ≅ F(K, L)⟦0⟧` is the identity, up to the
identification of the shift by `0` with the identity functor. -/
lemma mapBifunctorShift₁Iso_zero_hom :
    (mapBifunctorShift₁Iso K L F 0).hom =
      mapBifunctorMap (L₁ := K) ((shiftFunctorZero (CochainComplex C₁ ℤ) ℤ).hom.app K) (𝟙 L) F
          (.up ℤ) ≫
        (shiftFunctorZero (CochainComplex D ℤ) ℤ).inv.app (mapBifunctor K L F) := by
  ext i p q h
  simp [ι_mapBifunctorShift₁Iso_hom_f K L F 0 p q i h p i (by lia) (by lia),
    shiftFunctorZero_eq]

end FirstVariable

/-- For the shift by `0`, the isomorphism `F(K, L⟦0⟧) ≅ F(K, L)⟦0⟧` is the identity, up to the
identification of the shift by `0` with the identity functor. -/
lemma mapBifunctorShift₂Iso_zero_hom {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [HasZeroMorphisms C₁] [Preadditive C₂] [Preadditive D]
    (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ) (F : C₁ ⥤ C₂ ⥤ D)
    [F.PreservesZeroMorphisms] [∀ X₁ : C₁, (F.obj X₁).Additive] [HasMapBifunctor K L F] :
    (mapBifunctorShift₂Iso K L F 0).hom =
      mapBifunctorMap (L₂ := L) (𝟙 K) ((shiftFunctorZero (CochainComplex C₂ ℤ) ℤ).hom.app L) F
          (.up ℤ) ≫
        (shiftFunctorZero (CochainComplex D ℤ) ℤ).inv.app (mapBifunctor K L F) := by
  ext i p q h
  simp [ι_mapBifunctorShift₂Iso_hom_f K L F 0 p q i h q i (by lia) (by lia),
    shiftFunctorZero_eq]

end CochainComplex
