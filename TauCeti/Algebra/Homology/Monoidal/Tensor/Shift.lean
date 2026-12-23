/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry
public import Mathlib.Algebra.Homology.BifunctorShift
import TauCeti.Algebra.Homology.Bifunctor.Shift

/-!
# Koszul braiding and shifts

For cochain complexes over a braided monoidal preadditive category with biadditive
tensor product, the Koszul braiding exchanges the two shift comparisons whenever the
total tensor products exist in both orders
(`CochainComplex.mapBifunctorShift₂Iso_hom_comp_tensorBraiding_hom_shift`).

The Koszul sign comes from the flip of the tensor bifunctor. Its compatibility with
shifts holds for bifunctors preserving zero morphisms in the first variable and additive
in the second
(`CochainComplex.mapBifunctorShift₂Iso_hom_comp_mapBifunctorFlipIso_inv_shift`).
The remaining map acts on each summand by the braiding in the coefficient category.
-/

public section

open CategoryTheory MonoidalCategory HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

/-- Braiding after the right-variable shift comparison gives the left-variable
comparison after braiding. -/
@[reassoc]
lemma mapBifunctorShift₂Iso_hom_comp_tensorBraiding_hom_shift (K L : CochainComplex C ℤ)
    [HasTensor K L] [HasTensor L K] (m : ℤ) :
    (mapBifunctorShift₂Iso K L (curriedTensor C) m).hom ≫ (tensorBraiding K L).hom⟦m⟧' =
      (tensorBraiding K (L⟦m⟧)).hom ≫ (mapBifunctorShift₁Iso L K (curriedTensor C) m).hom := by
  -- Factor the braiding through the signed flip, then cancel the flip on the shifted inputs.
  rw [← Iso.inv_hom_id_assoc (mapBifunctorFlipIso K L (curriedTensor C) (.up ℤ))
    (tensorBraiding K L).hom, Functor.map_comp,
    mapBifunctorShift₂Iso_hom_comp_mapBifunctorFlipIso_inv_shift_assoc]
  rw [Iso.inv_comp_eq, ← Category.assoc]
  -- On each flipped summand the first shift just reindexes q as q + m.
  ext j q p h
  simp [shiftFunctorObjXIso, ι_mapBifunctorShift₁Iso_hom_f L K _ m q p j h _ _ rfl rfl,
    ι_mapBifunctorShift₁Iso_hom_f_assoc L K _ m q p j h _ _ rfl rfl,
    ιTensorObj, ιMapBifunctor, smul_smul]

end CochainComplex
