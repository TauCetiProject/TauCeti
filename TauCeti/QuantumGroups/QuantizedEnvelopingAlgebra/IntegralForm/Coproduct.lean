/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial.Coproduct
public import TauCeti.Algebra.HopfAlgebra.Form

/-!
# The integral form is stable under the Hopf operations

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an `A`-algebra structure, `v = laurentParameter K`,
and let `U_A ⊆ U_v` be Lusztig's integral form (`TauCeti.QuantizedEnvelopingAlgebra.integralForm`).
This file proves that the coproduct `Δ` of `U_v` maps `U_A` into the image of
`Subalgebra.tensorSquareMap K U_A : U_A ⊗[A] U_A → U_v ⊗[K] U_v`, the `A`-span of the tensors
`x ⊗ y` with `x, y ∈ U_A`. With the stability under the counit and the antipode from
`IntegralForm.lean`, `U_A` is stable under the Hopf operations of `U_v` in the sense of
`Subalgebra.IsStableUnderHopfOps`.

The divided powers `Eᵢ^(m)` and `Fᵢ^(m)` have the integral coproducts
`comulAlgHom_quantumDividedPower_e` and `comulAlgHom_quantumDividedPower_f` when `[m]_(vᵢ)! ≠ 0`,
and the toral binomials the integral coproduct `comulAlgHom_toralBinomial` when its denominators
`u^s - u^(-s)` are nonzero. In the remaining cases the generator is zero, by the field convention
`0⁻¹ = 0`, and its coproduct lies in the image trivially.

`Δ` restricts to a map `U_A → U_A ⊗[A] U_A` when `U_A ⊗[A] U_A → U_v ⊗[K] U_v` is injective.
`Subalgebra.tensorSquareMap_injective` gives this when `U_A` is flat over `A` and the
`K`-balanced and `A`-balanced tensor products of `U_v` agree (`TensorProduct.CompatibleSMul`); under
these hypotheses, and when `A → K` is injective (`FaithfulSMul ℤ[T;T⁻¹] K`, as for
`integralFormCounit`) so that the counit restricts, `Subalgebra.IsStableUnderHopfOps.hopfAlgebra`
makes `U_A` a Hopf algebra over `A`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isStableUnderHopfOps_integralForm`: `U_A` is stable under
  `Δ`, `ε` and `S`, checked on the generators.
* `TauCeti.QuantizedEnvelopingAlgebra.comulAlgHom_mem_range_tensorSquareMap_of_mem_integralForm`:
  `Δ(U_A)` lies in the image of `U_A ⊗[A] U_A`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §3.1.
-/

public section

open Finset LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

section IntegralForm

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- `Δ(Eᵢ^(m))` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_quantumDividedPower_e_mem_range_tensorSquareMap (i : ι) (m : ℕ) :
    comulAlgHom D (laurentParameter K)
        (quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (e D (laurentParameter K) i)
          m) ∈ (Subalgebra.tensorSquareMap K (integralForm D K)).range := by
  by_cases hm : quantumFactorial (laurentParameter K ^ D.symmetrizer i) m = 0
  · simp [quantumDividedPower_def, hm]
  rw [comulAlgHom_quantumDividedPower_e _ _ hm]
  refine sum_mem fun a _ => ?_
  rw [← zpow_natCast]
  exact laurentParameter_pow_zpow_smul_mem _ _ (Subalgebra.tmul_mem_range_tensorSquareMap
    (mul_mem (quantumDividedPower_e_mem_integralForm i a) (pow_mem (simpleK_mem_integralForm i) _))
    (quantumDividedPower_e_mem_integralForm i _))

/-- `Δ(Fᵢ^(m))` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_quantumDividedPower_f_mem_range_tensorSquareMap (i : ι) (m : ℕ) :
    comulAlgHom D (laurentParameter K)
        (quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (f D (laurentParameter K) i)
          m) ∈ (Subalgebra.tensorSquareMap K (integralForm D K)).range := by
  by_cases hm : quantumFactorial (laurentParameter K ^ D.symmetrizer i) m = 0
  · simp [quantumDividedPower_def, hm]
  rw [comulAlgHom_quantumDividedPower_f _ _ hm]
  refine sum_mem fun a _ => ?_
  rw [← zpow_natCast]
  exact laurentParameter_pow_zpow_smul_mem _ _ (Subalgebra.tmul_mem_range_tensorSquareMap
    (quantumDividedPower_f_mem_integralForm i a)
    (mul_mem (quantumDividedPower_f_mem_integralForm i _)
      (pow_mem (simpleKInv_mem_integralForm i) _)))

/-- `Δ([Kᵢ; 0 choose m])` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_simpleToralBinomial_mem_range_tensorSquareMap (i : ι) (m : ℕ) :
    comulAlgHom D (laurentParameter K) (simpleToralBinomial D (laurentParameter K) i m) ∈
      (Subalgebra.tensorSquareMap K (integralForm D K)).range := by
  by_cases H : ∀ s < m, (laurentParameter K ^ D.symmetrizer i) ^ ((s : ℤ) + 1) -
      (laurentParameter K ^ D.symmetrizer i) ^ (-((s : ℤ) + 1)) ≠ 0
  · rw [simpleToralBinomial_def, comulAlgHom_toralBinomial _ _ H]
    refine sum_mem fun a _ => ?_
    simp only [zero_mul, zpow_zero, one_smul, ← simpleToralBinomial_def]
    exact Subalgebra.tmul_mem_range_tensorSquareMap
      (mul_mem (simpleToralBinomial_mem_integralForm i a) (k_mem_integralForm _))
      (mul_mem (k_mem_integralForm _) (simpleToralBinomial_mem_integralForm i _))
  · push Not at H
    obtain ⟨s, hs, h⟩ := H
    rw [simpleToralBinomial_def, toralBinomial_eq_zero_of_lt D _ hs h, map_zero]
    exact zero_mem _

/-- `Δ([K_y; c choose m])` lies in the image of `B ⊗[A] B` for every `A`-subalgebra `B` of `U_v`
containing the `K_z` and the binomials `[K_y; c choose m]`. -/
theorem comulAlgHom_toralBinomial_mem_range_tensorSquareMap_of_mem
    {B : Subalgebra ℤ[T;T⁻¹] (QuantizedEnvelopingAlgebra D (laurentParameter K))} {y : Y}
    (hk : ∀ z, k D (laurentParameter K) z ∈ B)
    (hB : ∀ c m, toralBinomial D (laurentParameter K) (laurentParameter K) y c m ∈ B)
    (c : ℤ) (m : ℕ) :
    comulAlgHom D (laurentParameter K)
        (toralBinomial D (laurentParameter K) (laurentParameter K) y c m) ∈
      (Subalgebra.tensorSquareMap K B).range := by
  by_cases H : ∀ s < m, laurentParameter K ^ ((s : ℤ) + 1) -
      laurentParameter K ^ (-((s : ℤ) + 1)) ≠ 0
  · rw [comulAlgHom_toralBinomial _ _ H]
    exact sum_mem fun a _ => laurentParameter_zpow_smul_mem _
      (Subalgebra.tmul_mem_range_tensorSquareMap
        (mul_mem (hB c a) (hk _)) (mul_mem (hk _) (hB 0 _)))
  · push Not at H
    obtain ⟨s, hs, h⟩ := H
    rw [toralBinomial_eq_zero_of_lt D _ hs h, map_zero]
    exact zero_mem _

/-- `Δ([K_y; c choose m])` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_toralBinomial_mem_range_tensorSquareMap (y : Y) (c : ℤ) (m : ℕ) :
    comulAlgHom D (laurentParameter K)
        (toralBinomial D (laurentParameter K) (laurentParameter K) y c m) ∈
      (Subalgebra.tensorSquareMap K (integralForm D K)).range :=
  comulAlgHom_toralBinomial_mem_range_tensorSquareMap_of_mem k_mem_integralForm
    (toralBinomial_mem_integralForm y) c m

/-- `Δ(K_y) = K_y ⊗ K_y` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_k_mem_range_tensorSquareMap (y : Y) :
    comulAlgHom D (laurentParameter K) (k D (laurentParameter K) y) ∈
      (Subalgebra.tensorSquareMap K (integralForm D K)).range := by
  rw [comulAlgHom_k]
  exact Subalgebra.tmul_mem_range_tensorSquareMap (k_mem_integralForm y) (k_mem_integralForm y)

/-- **`U_A` is stable under `Δ`, `ε` and `S`**: Lusztig's integral form is stable under the Hopf
operations of `U_v`. It suffices to check the generators (`Subalgebra.IsStableUnderHopfOps.adjoin`).
-/
theorem isStableUnderHopfOps_integralForm :
    (integralForm D K).IsStableUnderHopfOps K := by
  have hcomul : integralFormGenerators D K ⊆ {x | comulAlgHom D (laurentParameter K) x ∈
      (Subalgebra.tensorSquareMap K (integralForm D K)).range} :=
    (integralFormGenerators_subset_iff D K).mpr
      ⟨comulAlgHom_quantumDividedPower_e_mem_range_tensorSquareMap,
        comulAlgHom_quantumDividedPower_f_mem_range_tensorSquareMap,
        comulAlgHom_k_mem_range_tensorSquareMap,
        comulAlgHom_simpleToralBinomial_mem_range_tensorSquareMap,
        comulAlgHom_toralBinomial_mem_range_tensorSquareMap⟩
  rw [integralForm_def] at hcomul ⊢
  refine Subalgebra.IsStableUnderHopfOps.adjoin (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · simpa using hcomul hx
  · simpa [Algebra.mem_bot] using
      counitAlgHom_mem_range_of_mem_integralForm (subset_integralForm D K hx)
  · simpa [← integralForm_def] using
      antipodeLinearEquiv_mem_integralForm (subset_integralForm D K hx)

/-- **`U_A` is stable under the coproduct**: `Δ` maps `U_A` into the image of
`U_A ⊗[A] U_A → U_v ⊗[K] U_v`, the `A`-span of the tensors `x ⊗ y` with `x, y ∈ U_A`. -/
theorem comulAlgHom_mem_range_tensorSquareMap_of_mem_integralForm
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} (hx : x ∈ integralForm D K) :
    comulAlgHom D (laurentParameter K) x ∈
      (Subalgebra.tensorSquareMap K (integralForm D K)).range := by
  simpa using (isStableUnderHopfOps_integralForm).comul_mem hx

end IntegralForm

end QuantizedEnvelopingAlgebra

end TauCeti
