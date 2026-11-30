/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial.Coproduct

/-!
# The coproduct of Lusztig's integral form

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an `A`-algebra structure, `v = laurentParameter K`,
and let `U_A ⊆ U_v` be Lusztig's integral form (`TauCeti.QuantizedEnvelopingAlgebra.integralForm`).
This file proves that the coproduct `Δ` of `U_v` maps `U_A` into the `A`-subalgebra of
`U_v ⊗[K] U_v` spanned by the tensors `x ⊗ y` with `x, y ∈ U_A`, that is, into the image of the
natural `A`-algebra map `U_A ⊗[A] U_A → U_v ⊗[K] U_v`.

The divided powers `Eᵢ^(m)` and `Fᵢ^(m)` have the integral coproducts
`comulAlgHom_quantumDividedPower_e` and `comulAlgHom_quantumDividedPower_f`, and the toral binomials
the integral coproduct `comulAlgHom_toralBinomial`.

The statement uses the image of `U_A ⊗[A] U_A` rather than `U_A ⊗[A] U_A` itself: the map
`U_A ⊗[A] U_A → U_v ⊗[K] U_v` is injective when `U_A` is flat over `A`, for instance free, and only
then does `Δ` restrict to a map `U_A → U_A ⊗[A] U_A`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormTensorMap D K`: the `A`-algebra map
  `U_A ⊗[A] U_A →ₐ[A] U_v ⊗[K] U_v`, `x ⊗ y ↦ x ⊗ y`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.comulAlgHom_mem_range_integralFormTensorMap`: `Δ(U_A)` lies
  in the image of `U_A ⊗[A] U_A`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §3.1.
-/

public section

open Finset LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

section IntegralForm

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)
  (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- The `ℤ[v, v⁻¹]`-algebra map `U_A ⊗[A] U_A → U_v ⊗[K] U_v`, `x ⊗ y ↦ x ⊗ y`. Its range is the
`A`-span of the tensors `x ⊗ y` with `x, y ∈ U_A`. -/
noncomputable def integralFormTensorMap :
    integralForm D K ⊗[ℤ[T;T⁻¹]] integralForm D K →ₐ[ℤ[T;T⁻¹]]
      QuantizedEnvelopingAlgebra D (laurentParameter K) ⊗[K]
        QuantizedEnvelopingAlgebra D (laurentParameter K) :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft : _ →ₐ[K] QuantizedEnvelopingAlgebra D (laurentParameter K)
        ⊗[K] QuantizedEnvelopingAlgebra D (laurentParameter K)).restrictScalars ℤ[T;T⁻¹]).comp
      (integralForm D K).val)
    ((Algebra.TensorProduct.includeRight.restrictScalars ℤ[T;T⁻¹]).comp (integralForm D K).val)
    fun x y => by
      rw [commute_iff_eq]
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Subalgebra.coe_val, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one]

/-- `integralFormTensorMap` sends `x ⊗ y` to the same tensor in `U_v ⊗[K] U_v`. -/
@[simp] theorem integralFormTensorMap_tmul (x y : integralForm D K) :
    integralFormTensorMap D K (x ⊗ₜ y) =
      (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) ⊗ₜ
        (y : QuantizedEnvelopingAlgebra D (laurentParameter K)) := by
  simp [integralFormTensorMap]

variable {D K}

/-- For `x, y ∈ U_A`, the tensor `x ⊗ y` lies in the image of `U_A ⊗[A] U_A`. -/
theorem tmul_mem_range_integralFormTensorMap
    {x y : QuantizedEnvelopingAlgebra D (laurentParameter K)}
    (hx : x ∈ integralForm D K) (hy : y ∈ integralForm D K) :
    x ⊗ₜ[K] y ∈ (integralFormTensorMap D K).range :=
  ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, integralFormTensorMap_tmul D K _ _⟩

/-- The image of `U_A ⊗[A] U_A` is stable under multiplication by `v^n`, `n ∈ ℤ`. -/
theorem zpow_smul_mem_range_integralFormTensorMap (n : ℤ)
    {z : QuantizedEnvelopingAlgebra D (laurentParameter K) ⊗[K]
      QuantizedEnvelopingAlgebra D (laurentParameter K)}
    (hz : z ∈ (integralFormTensorMap D K).range) :
    laurentParameter K ^ n • z ∈ (integralFormTensorMap D K).range := by
  rw [← algebraMap_T_eq_laurentParameter_zpow, algebraMap_smul]
  exact Subalgebra.smul_mem _ hz _

/-- The image of `U_A ⊗[A] U_A` is stable under multiplication by `(v^d)^n`, `d n ∈ ℕ`. -/
theorem pow_pow_smul_mem_range_integralFormTensorMap (d n : ℕ)
    {z : QuantizedEnvelopingAlgebra D (laurentParameter K) ⊗[K]
      QuantizedEnvelopingAlgebra D (laurentParameter K)}
    (hz : z ∈ (integralFormTensorMap D K).range) :
    (laurentParameter K ^ d) ^ n • z ∈ (integralFormTensorMap D K).range := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul]
  exact zpow_smul_mem_range_integralFormTensorMap _ hz

variable (hserre : ∀ i j, i ≠ j →
  quantumFactorial (laurentParameter K ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
include hserre

/-- `Δ(Eᵢ^(m))` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_quantumDividedPower_e_mem_range_integralFormTensorMap (i : ι) (m : ℕ) :
    comulAlgHom D (laurentParameter K) hserre
        (quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (e D (laurentParameter K) i)
          m) ∈ (integralFormTensorMap D K).range := by
  by_cases hm : quantumFactorial (laurentParameter K ^ D.symmetrizer i) m = 0
  · simp [quantumDividedPower_def, hm]
  rw [comulAlgHom_quantumDividedPower_e _ _ _ hm]
  exact sum_mem fun a _ => pow_pow_smul_mem_range_integralFormTensorMap _ _
    (tmul_mem_range_integralFormTensorMap
      (mul_mem (quantumDividedPower_e_mem_integralForm i a)
        (pow_mem (simpleK_mem_integralForm i) _))
      (quantumDividedPower_e_mem_integralForm i _))

/-- `Δ(Fᵢ^(m))` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_quantumDividedPower_f_mem_range_integralFormTensorMap (i : ι) (m : ℕ) :
    comulAlgHom D (laurentParameter K) hserre
        (quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (f D (laurentParameter K) i)
          m) ∈ (integralFormTensorMap D K).range := by
  by_cases hm : quantumFactorial (laurentParameter K ^ D.symmetrizer i) m = 0
  · simp [quantumDividedPower_def, hm]
  rw [comulAlgHom_quantumDividedPower_f _ _ _ hm]
  exact sum_mem fun a _ => pow_pow_smul_mem_range_integralFormTensorMap _ _
    (tmul_mem_range_integralFormTensorMap (quantumDividedPower_f_mem_integralForm i a)
      (mul_mem (quantumDividedPower_f_mem_integralForm i _)
        (pow_mem (simpleKInv_mem_integralForm i) _)))

/-- `Δ([Kᵢ; 0 choose m])` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_simpleToralBinomial_mem_range_integralFormTensorMap (i : ι) (m : ℕ) :
    comulAlgHom D (laurentParameter K) hserre (simpleToralBinomial D (laurentParameter K) i m) ∈
      (integralFormTensorMap D K).range := by
  by_cases H : ∀ s < m, (laurentParameter K ^ D.symmetrizer i) ^ ((s : ℤ) + 1) -
      (laurentParameter K ^ D.symmetrizer i) ^ (-((s : ℤ) + 1)) ≠ 0
  · rw [simpleToralBinomial_def, comulAlgHom_toralBinomial _ _ _ H]
    refine sum_mem fun a _ => ?_
    rw [zero_mul, zpow_zero, one_smul, ← simpleToralBinomial_def, ← simpleToralBinomial_def]
    exact tmul_mem_range_integralFormTensorMap
      (mul_mem (simpleToralBinomial_mem_integralForm i a) (k_mem_integralForm _))
      (mul_mem (k_mem_integralForm _) (simpleToralBinomial_mem_integralForm i _))
  · push Not at H
    obtain ⟨s, hs, h⟩ := H
    rw [simpleToralBinomial_def, toralBinomial_eq_zero_of_lt D _ hs h, map_zero]
    exact zero_mem _

/-- `Δ([K_y; c choose m])` lies in the image of `U_A ⊗[A] U_A`. -/
theorem comulAlgHom_toralBinomial_mem_range_integralFormTensorMap (y : Y) (c : ℤ) (m : ℕ) :
    comulAlgHom D (laurentParameter K) hserre
        (toralBinomial D (laurentParameter K) (laurentParameter K) y c m) ∈
      (integralFormTensorMap D K).range := by
  by_cases H : ∀ s < m, laurentParameter K ^ ((s : ℤ) + 1) -
      laurentParameter K ^ (-((s : ℤ) + 1)) ≠ 0
  · rw [comulAlgHom_toralBinomial _ _ _ H]
    exact sum_mem fun a _ => zpow_smul_mem_range_integralFormTensorMap _
      (tmul_mem_range_integralFormTensorMap
        (mul_mem (toralBinomial_mem_integralForm y c a) (k_mem_integralForm _))
        (mul_mem (k_mem_integralForm _) (toralBinomial_mem_integralForm y 0 _)))
  · push Not at H
    obtain ⟨s, hs, h⟩ := H
    rw [toralBinomial_eq_zero_of_lt D _ hs h, map_zero]
    exact zero_mem _

/-- **`U_A` is stable under the coproduct**: `Δ` maps `U_A` into the image of
`U_A ⊗[A] U_A → U_v ⊗[K] U_v`, the `A`-span of the tensors `x ⊗ y` with `x, y ∈ U_A`. -/
theorem comulAlgHom_mem_range_integralFormTensorMap
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} (hx : x ∈ integralForm D K) :
    comulAlgHom D (laurentParameter K) hserre x ∈ (integralFormTensorMap D K).range := by
  refine integralForm_induction
    (comulAlgHom_quantumDividedPower_e_mem_range_integralFormTensorMap hserre)
    (comulAlgHom_quantumDividedPower_f_mem_range_integralFormTensorMap hserre) (fun y => ?_)
    (comulAlgHom_simpleToralBinomial_mem_range_integralFormTensorMap hserre)
    (comulAlgHom_toralBinomial_mem_range_integralFormTensorMap hserre) (fun a => ?_)
    (fun x y hx hy => ?_) (fun x y hx hy => ?_) hx
  · rw [comulAlgHom_k]
    exact tmul_mem_range_integralFormTensorMap (k_mem_integralForm y) (k_mem_integralForm y)
  · rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  · rw [map_add]; exact add_mem hx hy
  · rw [map_mul]; exact mul_mem hx hy

end IntegralForm

end QuantizedEnvelopingAlgebra

end TauCeti
