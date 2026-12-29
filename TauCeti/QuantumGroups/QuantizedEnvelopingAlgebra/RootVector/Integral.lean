/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.RootVector.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.BraidOperator.Basic

/-!
# Integral divided powers of quantum root vectors

The divided powers of the root vectors along a word belong to Lusztig's integral form.
The parameter for the vector at each position is the parameter of the corresponding simple
generator before applying the prefix braid operators.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]
  (hgen : ∀ i, IsGenericQuantumParameter (laurentParameter K ^ D.symmetrizer i))

/-- Divided powers of positive root vectors belong to Lusztig's integral form. -/
theorem quantumDividedPower_rootVectorE_mem_integralForm (w : List ι) (p : Fin w.length) (n : ℕ) :
    quantumDividedPower (laurentParameter K ^ D.symmetrizer w[p]) (rootVectorE hgen w p) n ∈
      integralForm D K := by
  rw [quantumDividedPower_rootVectorE, list_prod_map_braidOperator_mem_integralForm_iff]
  exact quantumDividedPower_e_mem_integralForm _ _

/-- Divided powers of negative root vectors belong to Lusztig's integral form. -/
theorem quantumDividedPower_rootVectorF_mem_integralForm (w : List ι) (p : Fin w.length) (n : ℕ) :
    quantumDividedPower (laurentParameter K ^ D.symmetrizer w[p]) (rootVectorF hgen w p) n ∈
      integralForm D K := by
  rw [quantumDividedPower_rootVectorF, list_prod_map_braidOperator_mem_integralForm_iff]
  exact quantumDividedPower_f_mem_integralForm _ _

/-- Positive root vectors themselves belong to Lusztig's integral form. -/
theorem rootVectorE_mem_integralForm (w : List ι) (p : Fin w.length) :
    rootVectorE hgen w p ∈ integralForm D K := by
  simpa only [quantumDividedPower_one (hgen w[p]).sub_inv_ne_zero] using
    quantumDividedPower_rootVectorE_mem_integralForm hgen w p 1

/-- Negative root vectors themselves belong to Lusztig's integral form. -/
theorem rootVectorF_mem_integralForm (w : List ι) (p : Fin w.length) :
    rootVectorF hgen w p ∈ integralForm D K := by
  simpa only [quantumDividedPower_one (hgen w[p]).sub_inv_ne_zero] using
    quantumDividedPower_rootVectorF_mem_integralForm hgen w p 1

end TauCeti.QuantizedEnvelopingAlgebra
