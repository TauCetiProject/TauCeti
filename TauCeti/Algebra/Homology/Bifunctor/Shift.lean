/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.BifunctorFlip
public import Mathlib.Algebra.Homology.BifunctorShift
public import TauCeti.CategoryTheory.Preadditive.FunctorCategory

/-!
# Shifts and the flip of a bifunctor on cochain complexes

Let `F : C₁ ⥤ C₂ ⥤ D` preserve zero morphisms in the first variable and be additive
in the second, where `C₁` has zero morphisms and `C₂` and `D` are preadditive.
Mathlib's `HomologicalComplex.mapBifunctorFlipIso` exchanges the two shift
comparisons whenever the total complex exists
(`CochainComplex.mapBifunctorShift₂Iso_hom_comp_mapBifunctorFlipIso_inv_shift`).

On the summand in bidegree `(p, q)` after shifting the second input by `m`, the flip
has sign `(-1)^(p*q)`. Comparing shifts first contributes `(-1)^(p*m)` and the flip
then contributes `(-1)^(p*(q+m))`, giving the same sign.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasZeroMorphisms C₁] [Preadditive C₂] [Preadditive D]
  (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ)
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).Additive]
  [HasMapBifunctor K₁ K₂ F]

-- The left shift comparison for the flip needs its additivity, which follows
-- by evaluation from the additivity of each F.obj X₁.
attribute [local instance] Functor.additive_of_flip_obj in
/-- Shifting the second input and then flipping agrees with flipping first and
shifting the first input of the flipped bifunctor. -/
@[reassoc]
lemma mapBifunctorShift₂Iso_hom_comp_mapBifunctorFlipIso_inv_shift (m : ℤ) :
    (mapBifunctorShift₂Iso K₁ K₂ F m).hom ≫ (mapBifunctorFlipIso K₁ K₂ F (.up ℤ)).inv⟦m⟧' =
      (mapBifunctorFlipIso K₁ (K₂⟦m⟧) F (.up ℤ)).inv ≫
        (mapBifunctorShift₁Iso K₂ K₁ F.flip m).hom := by
  ext j p q h
  -- At the indices q + m and j + m the shift identifications are identities.
  simp [ι_mapBifunctorShift₂Iso_hom_f_assoc K₁ K₂ F m p q j h _ _ rfl rfl,
    ι_mapBifunctorShift₁Iso_hom_f K₂ K₁ F.flip m q p j _ _ _ rfl rfl,
    shiftFunctorObjXIso, smul_smul, mul_add, add_comm (p * q), Int.negOnePow_add,
    ← mul_assoc, ιMapBifunctor]

end CochainComplex
