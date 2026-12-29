/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.RootVector
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.BraidOperator.Basic

/-!
# Divided powers of root vectors in the integral form

Let `A = ℤ[v, v⁻¹]`, let `K` be a field over `A` in which every `vᵢ = v^(dᵢ)` is generic, and let
`U_A` be Lusztig's integral form of the quantized enveloping algebra over `K`. The root vectors
`E_{β_k}` and `F_{β_k}` of a word `i₁ … i_N` in the simple reflections are images of the generators
`E_{i_k}` and `F_{i_k}` under braid operators, and these preserve `U_A`. So the divided powers of
the root vectors in `v^(d_{i_k})` are in `U_A`. This holds for every word, reduced or not.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_rootVectorE_mem_integralForm`,
  `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_rootVectorF_mem_integralForm`.
* `TauCeti.QuantizedEnvelopingAlgebra.rootVectorE_mem_integralForm`,
  `TauCeti.QuantizedEnvelopingAlgebra.rootVectorF_mem_integralForm`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 41.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} [Field K] [Algebra ℤ[T;T⁻¹] K]
  (hgen : ∀ i, IsGenericQuantumParameter (laurentParameter K ^ D.symmetrizer i))
  (ω : List ι) (k : Fin ω.length) (n : ℕ)

/-- **`E_{β_k}^(n) ∈ U_A`**, for the divided power in `v^(d_{i_k})`. -/
theorem quantumDividedPower_rootVectorE_mem_integralForm :
    quantumDividedPower (laurentParameter K ^ D.symmetrizer ω[k]) (rootVectorE hgen ω k) n ∈
      integralForm D K := by
  rw [rootVectorE_def, ← map_quantumDividedPower, list_prod_map_braidOperator_mem_integralForm_iff]
  exact quantumDividedPower_e_mem_integralForm _ n

/-- **`F_{β_k}^(n) ∈ U_A`**, for the divided power in `v^(d_{i_k})`. -/
theorem quantumDividedPower_rootVectorF_mem_integralForm :
    quantumDividedPower (laurentParameter K ^ D.symmetrizer ω[k]) (rootVectorF hgen ω k) n ∈
      integralForm D K := by
  rw [rootVectorF_def, ← map_quantumDividedPower, list_prod_map_braidOperator_mem_integralForm_iff]
  exact quantumDividedPower_f_mem_integralForm _ n

/-- Positive root vectors themselves belong to Lusztig's integral form. -/
theorem rootVectorE_mem_integralForm :
    rootVectorE hgen ω k ∈ integralForm D K := by
  simpa only [quantumDividedPower_one (hgen ω[k]).sub_inv_ne_zero] using
    quantumDividedPower_rootVectorE_mem_integralForm hgen ω k 1

/-- Negative root vectors themselves belong to Lusztig's integral form. -/
theorem rootVectorF_mem_integralForm :
    rootVectorF hgen ω k ∈ integralForm D K := by
  simpa only [quantumDividedPower_one (hgen ω[k]).sub_inv_ne_zero] using
    quantumDividedPower_rootVectorF_mem_integralForm hgen ω k 1

end TauCeti.QuantizedEnvelopingAlgebra
