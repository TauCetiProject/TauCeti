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
of `F(K⟦n⟧, L)` with the shift by `n` of the total complex of `F(K, L)`, and
`CochainComplex.mapBifunctorShift₂Iso` does the same for `F(K, L⟦n⟧)`. This file records that the
first is the identity on each summand `F(K.X (p + n), L.X q)`, with the shifted degrees written as
sums, and the values of both isomorphisms at the shift by `0`, as given by Mathlib's `CommShift`
instances on `F.map₂CochainComplex`.

## Main declarations

* `CochainComplex.ι_mapBifunctorShift₁Iso_hom_f_add`: the isomorphism is the identity on each
  summand.
* `CochainComplex.mapBifunctorShift₁Iso_zero_hom`, `CochainComplex.mapBifunctorShift₂Iso_zero_hom`:
  for the shift by `0`, the isomorphisms are induced by `K⟦0⟧ ≅ K` and `L⟦0⟧ ≅ L`.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]

section Summand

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

end Summand

section Zero

variable [Preadditive C₁] [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive]
  [∀ X₁ : C₁, (F.obj X₁).Additive]
  [∀ (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ), HasMapBifunctor K L F]
  (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ)

/-- For the shift by `0`, the isomorphism `F(K⟦0⟧, L) ≅ F(K, L)⟦0⟧` is induced by `K⟦0⟧ ≅ K`, up to
the identification of the shift by `0` with the identity functor. -/
lemma mapBifunctorShift₁Iso_zero_hom :
    (mapBifunctorShift₁Iso K L F 0).hom =
      mapBifunctorMap (L₁ := K) ((shiftFunctorZero (CochainComplex C₁ ℤ) ℤ).hom.app K) (𝟙 L) F
          (.up ℤ) ≫
        (shiftFunctorZero (CochainComplex D ℤ) ℤ).inv.app (mapBifunctor K L F) := by
  rw [← F.commShiftIso_map₂CochainComplex_flip_hom_app, Functor.commShiftIso_zero,
    Functor.CommShift.isoZero_hom_app]
  -- `F.map₂CochainComplex` acts on objects by `mapBifunctor` and on morphisms by `mapBifunctorMap`.
  rfl

/-- For the shift by `0`, the isomorphism `F(K, L⟦0⟧) ≅ F(K, L)⟦0⟧` is induced by `L⟦0⟧ ≅ L`, up to
the identification of the shift by `0` with the identity functor. -/
lemma mapBifunctorShift₂Iso_zero_hom :
    (mapBifunctorShift₂Iso K L F 0).hom =
      mapBifunctorMap (L₂ := L) (𝟙 K) ((shiftFunctorZero (CochainComplex C₂ ℤ) ℤ).hom.app L) F
          (.up ℤ) ≫
        (shiftFunctorZero (CochainComplex D ℤ) ℤ).inv.app (mapBifunctor K L F) := by
  rw [← F.commShiftIso_map₂CochainComplex_hom_app, Functor.commShiftIso_zero,
    Functor.CommShift.isoZero_hom_app]
  -- `F.map₂CochainComplex` acts on objects by `mapBifunctor` and on morphisms by `mapBifunctorMap`.
  rfl

end Zero

end CochainComplex
