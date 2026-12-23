/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry
public import Mathlib.Algebra.Homology.BifunctorShift

/-!
# Koszul braiding and shifts

The Koszul braiding exchanges the two shift comparisons for totalized tensor products
of cochain complexes. Its change of sign on a shifted summand accounts for the sign
in Mathlib's right-variable comparison.
-/

public section

open CategoryTheory MonoidalCategory HomologicalComplex

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

/-- Braiding after the right-variable shift comparison gives the left-variable
comparison after braiding. -/
@[reassoc]
lemma mapBifunctorShift₂Iso_hom_comp_tensorBraiding (K L : CochainComplex C ℤ)
    [HasTensor K L] [HasTensor L K] (m : ℤ) :
    (mapBifunctorShift₂Iso K L (curriedTensor C) m).hom ≫ (tensorBraiding K L).hom⟦m⟧' =
      (tensorBraiding K (L⟦m⟧)).hom ≫ (mapBifunctorShift₁Iso L K (curriedTensor C) m).hom := by
  ext j p q h
  rw [comp_f, comp_f, ι_mapBifunctorShift₂Iso_hom_f_assoc K L _ m p q j h _ _ rfl rfl,
    ιTensorObj_tensorBraiding_hom_f_assoc, Linear.units_smul_comp, Linear.units_smul_comp,
    Category.assoc (β_ _ _).hom,
    ι_mapBifunctorShift₁Iso_hom_f L K _ m q p j _ _ _ rfl rfl]
  simp [shiftFunctorObjXIso, smul_smul, mul_add, add_comm (p * q), Int.negOnePow_add,
    ← mul_assoc, ιTensorObj, ιMapBifunctor]

end CochainComplex
