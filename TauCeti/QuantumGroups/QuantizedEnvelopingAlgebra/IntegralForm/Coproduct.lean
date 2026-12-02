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
`comulAlgHom_quantumDividedPower_e` and `comulAlgHom_quantumDividedPower_f`, and the toral binomials
the integral coproduct `comulAlgHom_toralBinomial`.

`Δ` restricts to a map `U_A → U_A ⊗[A] U_A` once `U_A ⊗[A] U_A → U_v ⊗[K] U_v` is injective, which
`Subalgebra.tensorSquareMap_injective` gives when `U_A` is flat over `A`; then
`Subalgebra.IsStableUnderHopfOps.hopfAlgebra` makes `U_A` a Hopf algebra over `A`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.comulAlgHom_mem_range_tensorSquareMap`: `Δ(U_A)` lies in
  the image of `U_A ⊗[A] U_A`.
* `TauCeti.QuantizedEnvelopingAlgebra.isStableUnderHopfOps_integralForm`: `U_A` is stable under
  `Δ`, `ε` and `S`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §3.1.
-/

public section

open Finset LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

section IntegralForm

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- For `x, y ∈ U_A`, the tensor `x ⊗ y` lies in the image of `U_A ⊗[A] U_A`. -/
theorem tmul_mem_range_tensorSquareMap
    {x y : QuantizedEnvelopingAlgebra D (laurentParameter K)}
    (hx : x ∈ integralForm D K) (hy : y ∈ integralForm D K) :
    x ⊗ₜ[K] y ∈ (Subalgebra.tensorSquareMap K (integralForm D K)).range :=
  ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, Subalgebra.tensorSquareMap_tmul _ _ _⟩

variable (hserre : ∀ i j, i ≠ j →
  quantumFactorial (laurentParameter K ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
include hserre

/-- `Δ(Eᵢ^(m))` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_quantumDividedPower_e_mem_range_tensorSquareMap (i : ι) (m : ℕ) :
    comulAlgHom D (laurentParameter K) hserre
        (quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (e D (laurentParameter K) i)
          m) ∈ (Subalgebra.tensorSquareMap K (integralForm D K)).range := by
  by_cases hm : quantumFactorial (laurentParameter K ^ D.symmetrizer i) m = 0
  · simp [quantumDividedPower_def, hm]
  rw [comulAlgHom_quantumDividedPower_e _ _ _ hm]
  refine sum_mem fun a _ => ?_
  rw [← zpow_natCast]
  exact laurentParameter_pow_zpow_smul_mem _ _ (tmul_mem_range_tensorSquareMap
    (mul_mem (quantumDividedPower_e_mem_integralForm i a) (pow_mem (simpleK_mem_integralForm i) _))
    (quantumDividedPower_e_mem_integralForm i _))

/-- `Δ(Fᵢ^(m))` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_quantumDividedPower_f_mem_range_tensorSquareMap (i : ι) (m : ℕ) :
    comulAlgHom D (laurentParameter K) hserre
        (quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (f D (laurentParameter K) i)
          m) ∈ (Subalgebra.tensorSquareMap K (integralForm D K)).range := by
  by_cases hm : quantumFactorial (laurentParameter K ^ D.symmetrizer i) m = 0
  · simp [quantumDividedPower_def, hm]
  rw [comulAlgHom_quantumDividedPower_f _ _ _ hm]
  refine sum_mem fun a _ => ?_
  rw [← zpow_natCast]
  exact laurentParameter_pow_zpow_smul_mem _ _ (tmul_mem_range_tensorSquareMap
    (quantumDividedPower_f_mem_integralForm i a)
    (mul_mem (quantumDividedPower_f_mem_integralForm i _)
      (pow_mem (simpleKInv_mem_integralForm i) _)))

/-- `Δ([Kᵢ; 0 choose m])` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_simpleToralBinomial_mem_range_tensorSquareMap (i : ι) (m : ℕ) :
    comulAlgHom D (laurentParameter K) hserre (simpleToralBinomial D (laurentParameter K) i m) ∈
      (Subalgebra.tensorSquareMap K (integralForm D K)).range := by
  by_cases H : ∀ s < m, (laurentParameter K ^ D.symmetrizer i) ^ ((s : ℤ) + 1) -
      (laurentParameter K ^ D.symmetrizer i) ^ (-((s : ℤ) + 1)) ≠ 0
  · rw [simpleToralBinomial_def, comulAlgHom_toralBinomial _ _ _ H]
    refine sum_mem fun a _ => ?_
    rw [zero_mul, zpow_zero, one_smul, ← simpleToralBinomial_def, ← simpleToralBinomial_def]
    exact tmul_mem_range_tensorSquareMap
      (mul_mem (simpleToralBinomial_mem_integralForm i a) (k_mem_integralForm _))
      (mul_mem (k_mem_integralForm _) (simpleToralBinomial_mem_integralForm i _))
  · push Not at H
    obtain ⟨s, hs, h⟩ := H
    rw [simpleToralBinomial_def, toralBinomial_eq_zero_of_lt D _ hs h, map_zero]
    exact zero_mem _

/-- `Δ([K_y; c choose m])` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_toralBinomial_mem_range_tensorSquareMap (y : Y) (c : ℤ) (m : ℕ) :
    comulAlgHom D (laurentParameter K) hserre
        (toralBinomial D (laurentParameter K) (laurentParameter K) y c m) ∈
      (Subalgebra.tensorSquareMap K (integralForm D K)).range := by
  by_cases H : ∀ s < m, laurentParameter K ^ ((s : ℤ) + 1) -
      laurentParameter K ^ (-((s : ℤ) + 1)) ≠ 0
  · rw [comulAlgHom_toralBinomial _ _ _ H]
    exact sum_mem fun a _ => laurentParameter_zpow_smul_mem _
      (tmul_mem_range_tensorSquareMap
        (mul_mem (toralBinomial_mem_integralForm y c a) (k_mem_integralForm _))
        (mul_mem (k_mem_integralForm _) (toralBinomial_mem_integralForm y 0 _)))
  · push Not at H
    obtain ⟨s, hs, h⟩ := H
    rw [toralBinomial_eq_zero_of_lt D _ hs h, map_zero]
    exact zero_mem _

/-- **`U_A` is stable under the coproduct**: `Δ` maps `U_A` into the image of
`U_A ⊗[A] U_A → U_v ⊗[K] U_v`, the `A`-span of the tensors `x ⊗ y` with `x, y ∈ U_A`. -/
theorem comulAlgHom_mem_range_tensorSquareMap
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} (hx : x ∈ integralForm D K) :
    comulAlgHom D (laurentParameter K) hserre x ∈
      (Subalgebra.tensorSquareMap K (integralForm D K)).range := by
  refine integralForm_induction
    (comulAlgHom_quantumDividedPower_e_mem_range_tensorSquareMap hserre)
    (comulAlgHom_quantumDividedPower_f_mem_range_tensorSquareMap hserre) (fun y => ?_)
    (comulAlgHom_simpleToralBinomial_mem_range_tensorSquareMap hserre)
    (comulAlgHom_toralBinomial_mem_range_tensorSquareMap hserre) (fun a => ?_)
    (fun x y hx hy => ?_) (fun x y hx hy => ?_) hx
  · rw [comulAlgHom_k]
    exact tmul_mem_range_tensorSquareMap (k_mem_integralForm y) (k_mem_integralForm y)
  · rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  · rw [map_add]; exact add_mem hx hy
  · rw [map_mul]; exact mul_mem hx hy

/-- **`U_A` is stable under `Δ`, `ε` and `S`**: Lusztig's integral form is stable under the Hopf
operations of `U_v`. -/
theorem isStableUnderHopfOps_integralForm :
    letI := hopfAlgebra D (laurentParameter K) hserre
    (integralForm D K).IsStableUnderHopfOps K :=
  letI := hopfAlgebra D (laurentParameter K) hserre
  { comul_mem := fun _ hx => by
      simpa using comulAlgHom_mem_range_tensorSquareMap hserre hx
    counit_mem := fun _ hx => by
      simpa [Algebra.mem_bot] using counitAlgHom_mem_range_of_mem_integralForm hx
    antipode_mem := fun _ hx => by
      simpa using antipodeLinearEquiv_mem_integralForm hx }

end IntegralForm

end QuantizedEnvelopingAlgebra

end TauCeti
