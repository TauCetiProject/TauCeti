/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.QuantumGroups.HalfAlgebra.PowerCoefficient
import TauCeti.QuantumGroups.HalfAlgebra.RankOne
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Triangular
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

/-!
# The divided powers of a simple generator are independent in every specialization

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form and `U_R = R ⊗_A U_A` its specialization
over a commutative `A`-algebra `R`. This file shows that for every `R` and every simple root `i` the
divided powers `Eᵢ^(n)`, `n ≥ 0`, are linearly independent over `R` in `U_R`, and so are the
`Fᵢ^(n)`. In particular none of them vanishes if `R ≠ 0`, also at a root of unity and in positive
characteristic, where `(Eᵢ^(1))ⁿ = [n]! Eᵢ^(n)` can be zero.

For the proof, let `cₙ` be the coefficient of `Eᵢⁿ` in the triangular decomposition of `U_v`: the
counit on `U⁻` and `U⁰`, and the coefficient of `θᵢⁿ` on `U⁺` (`TauCeti.halfPowerCoeff`). Then
`[n]! cₙ` takes values in `A` on `U_A = U_A⁻ U_A⁰ U_A⁺`, because
`([n]! / [m]!) cₙ₋ₘ = [n choose m] [n - m]! cₙ₋ₘ`. So it is a linear form on `U_A` which sends
`Eᵢ^(m)` to `δₘₙ`, and this property is preserved by base change to `R`.

The last results are checks of §3.2 of the roadmap QuantumEnvelopingAlgebras. If `vᵢ² = -1` in
`R ≠ 0`, then `(Eᵢ^(1))² = 0` and `Eᵢ^(2) ≠ 0`. This applies to `R = ℂ` with `v = √-1` and `dᵢ = 1`,
and also to `R = 𝔽₂` with `v = 1`. So the specialized divided power `Eᵢ^(2)` cannot be defined
as `(Eᵢ^(1))² / [2]!` there. If `v = 1` in `R`, then `(Eᵢ^(1))² = 2 Eᵢ^(2)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.linearIndependent_specializedDividedE`,
  `TauCeti.QuantizedEnvelopingAlgebra.linearIndependent_specializedDividedF`: the independence.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_ne_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_ne_zero`: none vanishes if `R ≠ 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_one_pow_eq_zero_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_one_pow_eq_zero_iff`: `(Eᵢ^(1))ⁿ` and
  `(Fᵢ^(1))ⁿ` vanish in `U_R` exactly when `[n]!` in the parameter `vᵢ` vanishes in `R`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_one_sq_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_one_sq_eq_zero`: the case `vᵢ² = -1`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_one_sq_of_algebraMap_T_eq_one`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_one_sq_of_algebraMap_T_eq_one`:
  the case `v = 1`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §§4 and 6.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}

/-! ### The coefficient form on `U_v` -/

section Coefficient

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K
local notation "χ" => cartanBraiding D v
local notation "hχ" => cartanBraiding_symm D v
local notation "θ" => halfGenerator χ hχ
local notation "c" => halfPowerCoeff χ hχ

/-- The coefficient of `Eᵢⁿ` in the triangular decomposition. -/
private noncomputable def powerCoeff (hv : IsGenericQuantumParameter v) (i : ι) (n : ℕ) :
    QuantizedEnvelopingAlgebra D v →ₗ[K] K :=
  (LinearMap.mul' K K ∘ₗ TensorProduct.map
    ((counitAlgHom D v).toLinearMap ∘ₗ (negativeHalf D v).toLinearMap)
    (LinearMap.mul' K K ∘ₗ TensorProduct.map
      ((counitAlgHom D v).toLinearMap ∘ₗ (torusAlgHom D v).toLinearMap) (c i n))) ∘ₗ
    (triangularEquiv hv.ne_zero).symm.toLinearMap

private theorem powerCoeff_mul (hv : IsGenericQuantumParameter v) (i : ι) (n : ℕ)
    (x : Half χ hχ) (a : AddMonoidAlgebra K Y) (z : Half χ hχ) :
    powerCoeff hv i n (negativeHalf D v x * (torusAlgHom D v a * positiveHalf D v z)) =
      counitAlgHom D v (negativeHalf D v x) * (counitAlgHom D v (torusAlgHom D v a) * c i n z) := by
  simp [powerCoeff]

private theorem powerCoeff_positiveHalf (hv : IsGenericQuantumParameter v) (i : ι) (n : ℕ)
    (z : Half χ hχ) : powerCoeff hv i n (positiveHalf D v z) = c i n z := by
  simpa using powerCoeff_mul hv i n 1 1 z

private theorem norm_ne_zero (hv : IsGenericQuantumParameter v) (i : ι) (n : ℕ) :
    freePairing χ (FreeAlgebra.ι K i ^ n) (FreeAlgebra.ι K i ^ n) ≠ 0 :=
  freePairing_ι_pow_ι_pow_ne_zero D (hv.pow (D.symmetrizer_pos i)) n

private theorem algebraMap_laurentEval_pow (d : ℕ) (p : ℤ[T;T⁻¹]) :
    algebraMap ℤ[T;T⁻¹] K (laurentEval (genericUnit ℤ ^ d) p) =
      laurentEval (laurentParameterUnit K ^ d) p := by
  have h := DFunLike.congr_fun
    (comp_laurentEval (algebraMap ℤ[T;T⁻¹] K).toIntAlgHom (genericUnit ℤ ^ d)) p
  refine h.trans (congrArg (fun u => laurentEval u p) (Units.ext ?_))
  rw [map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, val_laurentParameterUnit,
    laurentParameter_def]
  exact congrArg (· ^ d) (congrArg (algebraMap ℤ[T;T⁻¹] K) (genericUnit_val ℤ))

/-- If the numbers `[n]! cₙ(z)` lie in `A`, then so do the numbers `[n]! cₙ(θⱼ^(m) z)`. -/
private theorem factorial_mul_coeff_dividedPower_mul_mem (hv : IsGenericQuantumParameter v)
    (i j : ι) (m : ℕ) {z : Half χ hχ}
    (hz : ∀ n, quantumFactorial (v ^ D.symmetrizer i) n * c i n z ∈ (algebraMap ℤ[T;T⁻¹] K).range)
    (n : ℕ) : quantumFactorial (v ^ D.symmetrizer i) n *
      c i n (quantumDividedPower (v ^ D.symmetrizer j) (θ j) m * z) ∈
        (algebraMap ℤ[T;T⁻¹] K).range := by
  rw [quantumDividedPower_def, smul_mul_assoc, map_smul, smul_eq_mul]
  rcases eq_or_ne j i with rfl | hij
  · rw [halfPowerCoeff_generator_pow_mul χ hχ (norm_ne_zero hv j)]
    split_ifs with hmn
    · obtain ⟨a, ha⟩ := hz (n - m)
      refine ⟨laurentEval (genericUnit ℤ ^ D.symmetrizer j)
        (laurentQuantumBinomial n m) * a, ?_⟩
      have hd := hv.pow (D.symmetrizer_pos j)
      have := quantumFactorial_ne_zero hd m
      have := quantumFactorial_ne_zero hd (n - m)
      rw [map_mul, ha, algebraMap_laurentEval_pow, laurentEval_laurentQuantumBinomial,
        Units.val_pow_eq_pow_val, val_laurentParameterUnit,
        quantumBinomial_eq_div (quantumFactorial_ne_zero hd n) hmn]
      field_simp
    · simp [zero_mem]
  · cases m with
    | zero => simpa using hz n
    | succ m =>
      rw [pow_succ', mul_assoc, halfPowerCoeff_generator_mul_of_ne χ hχ hij, mul_zero, mul_zero]
      exact zero_mem _

/-- On the positive part `U_A⁺`, the forms `[n]! cₙ` take values in `A`. -/
private theorem exists_positiveHalf_eq (hv : IsGenericQuantumParameter v) (i : ι)
    {p : QuantizedEnvelopingAlgebra D v} (hp : p ∈ integralFormPositive D K) :
    ∃ z : Half χ hχ, positiveHalf D v z = p ∧ ∀ n,
      quantumFactorial (v ^ D.symmetrizer i) n * c i n z ∈ (algebraMap ℤ[T;T⁻¹] K).range := by
  rw [mem_integralFormPositive_iff] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    induction hp using Submonoid.closure_induction_left with
    | one =>
      refine ⟨1, map_one _, fun n => ?_⟩
      cases n with
      | zero => simp [one_mem]
      | succ n =>
        have h := halfPowerCoeff_generator_pow χ hχ (norm_ne_zero hv i) (n + 1) 0
        rw [pow_zero, ite_eq_right (Nat.succ_ne_zero n).symm] at h
        rw [h, mul_zero]
        exact zero_mem _
    | mul_left g hg y _ ih =>
      obtain ⟨⟨j, m⟩, rfl⟩ := hg
      obtain ⟨z, rfl, hz⟩ := ih
      exact ⟨quantumDividedPower (v ^ D.symmetrizer j) (θ j) m * z, by simp,
        factorial_mul_coeff_dividedPower_mul_mem hv i j m hz⟩
  | zero => exact ⟨0, map_zero _, fun n => by simp [zero_mem]⟩
  | add p₁ p₂ _ _ h₁ h₂ =>
    obtain ⟨z₁, rfl, h₁⟩ := h₁
    obtain ⟨z₂, rfl, h₂⟩ := h₂
    exact ⟨z₁ + z₂, map_add _ _ _, fun n => by
      rw [map_add, mul_add]; exact add_mem (h₁ n) (h₂ n)⟩
  | smul a p _ h =>
    obtain ⟨z, rfl, h⟩ := h
    refine ⟨algebraMap ℤ[T;T⁻¹] K a • z, by rw [map_smul, algebraMap_smul], fun n => ?_⟩
    rw [map_smul, smul_eq_mul, mul_left_comm]
    exact mul_mem ⟨a, rfl⟩ (h n)

/-- The form `[n]! cₙ` takes values in `A` on `U_A`. -/
private theorem quantumFactorial_mul_powerCoeff_mem_range (hv : IsGenericQuantumParameter v)
    (i : ι) (n : ℕ) {x : QuantizedEnvelopingAlgebra D v} (hx : x ∈ integralForm D K) :
    quantumFactorial (v ^ D.symmetrizer i) n * powerCoeff hv i n x ∈
      (algebraMap ℤ[T;T⁻¹] K).range := by
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_integralForm_eq_mul hv, mul_assoc] at hx
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    induction hb using Submodule.mul_induction_on' with
    | mem_mul_mem t ht p hp =>
      rw [Subalgebra.mem_toSubmodule] at ha ht hp
      obtain ⟨z, rfl, hz⟩ := exists_positiveHalf_eq hv i hp
      have ha' : a ∈ (negativeHalf D v).range := by
        have hle : integralFormNegative D K ≤
            (negativeHalf D v).range.restrictScalars ℤ[T;T⁻¹] := by
          rw [integralFormNegative_le_iff]
          exact fun j m => ⟨quantumDividedPower (v ^ D.symmetrizer j) (θ j) m, by simp⟩
        exact hle ha
      obtain ⟨x, rfl⟩ := ha'
      have ht' := ht
      rw [integralFormTorus_eq_map] at ht'
      obtain ⟨s, -, rfl⟩ := ht'
      obtain ⟨a₁, h₁⟩ := counitAlgHom_mem_range_of_mem_integralForm
        (integralFormNegative_le_integralForm D K ha)
      obtain ⟨a₂, h₂⟩ := counitAlgHom_mem_range_of_mem_integralForm
        (integralFormTorus_le_integralForm D ht)
      obtain ⟨a₃, h₃⟩ := hz n
      refine ⟨a₁ * (a₂ * a₃), ?_⟩
      have h := powerCoeff_mul hv i n x s z
      refine Eq.trans ?_ (congrArg (quantumFactorial (v ^ D.symmetrizer i) n * ·) h.symm)
      rw [map_mul, map_mul, h₁, h₂, h₃]
      exact ((mul_left_comm _ _ _).trans (congrArg _ (mul_left_comm _ _ _))).symm
    | add b₁ _ b₂ _ h₁ h₂ => rw [mul_add, map_add, mul_add]; exact add_mem h₁ h₂
  | add x₁ _ x₂ _ h₁ h₂ => rw [map_add, mul_add]; exact add_mem h₁ h₂

private theorem quantumFactorial_mul_powerCoeff_dividedPower (hv : IsGenericQuantumParameter v)
    (i : ι) (n m : ℕ) :
    quantumFactorial (v ^ D.symmetrizer i) n *
        powerCoeff hv i n (quantumDividedPower (v ^ D.symmetrizer i) (e D v i) m) =
      if m = n then 1 else 0 := by
  have h : quantumDividedPower (v ^ D.symmetrizer i) (e D v i) m =
      positiveHalf D v (quantumDividedPower (v ^ D.symmetrizer i) (θ i) m) := by simp
  rw [h, powerCoeff_positiveHalf, quantumDividedPower_def, map_smul, smul_eq_mul,
    halfPowerCoeff_generator_pow χ hχ (norm_ne_zero hv i)]
  split_ifs with hmn
  · rw [hmn, mul_one, mul_inv_cancel₀ (quantumFactorial_ne_zero (hv.pow (D.symmetrizer_pos i)) n)]
  · simp

end Coefficient

/-! ### Independence in the specializations -/

section Specialized

variable (D) (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

local notation "𝕂" => FractionRing ℤ[T;T⁻¹]
local notation "hv" => isGenericQuantumParameter_laurentParameter 𝕂

/-- The form `[n]! cₙ` on `U_A`. -/
private noncomputable def integralPowerCoeff (i : ι) (n : ℕ) :
    integralForm D 𝕂 →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  (LinearEquiv.ofInjective (Algebra.linearMap ℤ[T;T⁻¹] 𝕂)
      (FaithfulSMul.algebraMap_injective _ _)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] 𝕂))
      ((quantumFactorial (laurentParameter 𝕂 ^ D.symmetrizer i) n •
        powerCoeff hv i n).restrictScalars ℤ[T;T⁻¹] ∘ₗ (integralForm D 𝕂).val.toLinearMap)
      fun x => quantumFactorial_mul_powerCoeff_mem_range hv i n x.property

private theorem algebraMap_integralPowerCoeff (i : ι) (n : ℕ) (x : integralForm D 𝕂) :
    algebraMap ℤ[T;T⁻¹] 𝕂 (integralPowerCoeff D i n x) =
      quantumFactorial (laurentParameter 𝕂 ^ D.symmetrizer i) n *
        powerCoeff hv i n (x : QuantizedEnvelopingAlgebra D (laurentParameter 𝕂)) :=
  congrArg Subtype.val (LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective
    (Algebra.linearMap ℤ[T;T⁻¹] 𝕂) (FaithfulSMul.algebraMap_injective _ _)) _)

/-- The base change of the form `[n]! cₙ` to `U_R`. -/
private noncomputable def specializedPowerCoeff (i : ι) (n : ℕ) :
    IntegralFormBaseChange D R →ₗ[R] R :=
  (AlgebraTensorModule.rid ℤ[T;T⁻¹] R R).toLinearMap ∘ₗ (integralPowerCoeff D i n).baseChange R

private theorem specializedPowerCoeff_specializedDividedE (i : ι) (n m : ℕ) :
    specializedPowerCoeff D R i n (specializedDividedE D R i m) = if m = n then 1 else 0 := by
  have h : integralPowerCoeff D i n
      ⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := 𝕂) i m⟩ =
        if m = n then 1 else 0 := by
    apply FaithfulSMul.algebraMap_injective ℤ[T;T⁻¹] 𝕂
    rw [algebraMap_integralPowerCoeff, quantumFactorial_mul_powerCoeff_dividedPower]
    split_ifs <;> simp
  rw [specializedDividedE_def, specializedPowerCoeff, LinearMap.comp_apply,
    LinearMap.baseChange_tmul, h]
  split_ifs <;> simp

/-- The Chevalley involution on `U_R`. -/
private noncomputable def specializedInvolution :
    IntegralFormBaseChange D R →ₗ[R] IntegralFormBaseChange D R :=
  LinearMap.baseChange R
    (((chevalleyInvolution D (laurentParameter 𝕂)).toLinearMap.restrictScalars ℤ[T;T⁻¹]).restrict
      (p := Subalgebra.toSubmodule (integralForm D 𝕂))
      (q := Subalgebra.toSubmodule (integralForm D 𝕂))
      fun _ hx => chevalleyInvolution_mem_integralForm hx)

private theorem specializedInvolution_specializedDividedF (i : ι) (m : ℕ) :
    specializedInvolution D R (specializedDividedF D R i m) = specializedDividedE D R i m := by
  rw [specializedDividedF_def, specializedDividedE_def, specializedInvolution,
    LinearMap.baseChange_tmul]
  have h : chevalleyInvolution D (laurentParameter 𝕂) (quantumDividedPower
      (laurentParameter 𝕂 ^ D.symmetrizer i) (f D (laurentParameter 𝕂) i) m) =
        quantumDividedPower (laurentParameter 𝕂 ^ D.symmetrizer i) (e D _ i) m := by simp
  exact congrArg _ (Subtype.ext h)

/-- **The divided powers `Eᵢ^(n)`, `n ≥ 0`, are linearly independent in `U_R`**, for every
commutative ring `R` over `ℤ[v, v⁻¹]`. -/
theorem linearIndependent_specializedDividedE (i : ι) :
    LinearIndependent R (specializedDividedE D R i) :=
  .of_pairwise_dual_eq_zero_one _ (specializedPowerCoeff D R i)
    (fun n m h => by simp [specializedPowerCoeff_specializedDividedE, h.symm])
    fun n => by simp [specializedPowerCoeff_specializedDividedE]

/-- **The divided powers `Fᵢ^(n)`, `n ≥ 0`, are linearly independent in `U_R`**, for every
commutative ring `R` over `ℤ[v, v⁻¹]`. -/
theorem linearIndependent_specializedDividedF (i : ι) :
    LinearIndependent R (specializedDividedF D R i) :=
  .of_pairwise_dual_eq_zero_one _
    (fun n => specializedPowerCoeff D R i n ∘ₗ specializedInvolution D R)
    (fun n m h => by simp [specializedInvolution_specializedDividedF,
      specializedPowerCoeff_specializedDividedE, h.symm])
    fun n => by simp [specializedInvolution_specializedDividedF,
      specializedPowerCoeff_specializedDividedE]

/-- No divided power `Eᵢ^(n)` vanishes in a nonzero specialization. -/
theorem specializedDividedE_ne_zero [Nontrivial R] (i : ι) (n : ℕ) :
    specializedDividedE D R i n ≠ 0 :=
  (linearIndependent_specializedDividedE D R i).ne_zero n

/-- No divided power `Fᵢ^(n)` vanishes in a nonzero specialization. -/
theorem specializedDividedF_ne_zero [Nontrivial R] (i : ι) (n : ℕ) :
    specializedDividedF D R i n ≠ 0 :=
  (linearIndependent_specializedDividedF D R i).ne_zero n

/-! ### Powers of `Eᵢ^(1)` and `Fᵢ^(1)` -/

/-- `x^(1)` to the power `n` is `[n]! x^(n)`, with an integral coefficient. -/
private theorem quantumDividedPower_one_pow (i : ι)
    (x : QuantizedEnvelopingAlgebra D (laurentParameter 𝕂)) (n : ℕ) :
    quantumDividedPower (laurentParameter 𝕂 ^ D.symmetrizer i) x 1 ^ n =
      laurentEval (genericUnit ℤ ^ D.symmetrizer i) (laurentQuantumFactorial n) •
        quantumDividedPower (laurentParameter 𝕂 ^ D.symmetrizer i) x n := by
  have hd := (hv).pow (D.symmetrizer_pos i)
  rw [quantumDividedPower_one hd.sub_inv_ne_zero,
    ← algebraMap_smul 𝕂 (laurentEval (genericUnit ℤ ^ D.symmetrizer i) _),
    algebraMap_laurentEval_pow, laurentEval_laurentQuantumFactorial
      (by simpa using hd.sub_inv_ne_zero), Units.val_pow_eq_pow_val, val_laurentParameterUnit,
    quantumFactorial_smul_quantumDividedPower (quantumFactorial_ne_zero hd n)]

private theorem specializedDividedE_one_pow (i : ι) (n : ℕ) :
    specializedDividedE D R i 1 ^ n =
      algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ D.symmetrizer i)
        (laurentQuantumFactorial n)) • specializedDividedE D R i n := by
  rw [specializedDividedE_def, specializedDividedE_def, Algebra.TensorProduct.tmul_pow, one_pow,
    algebraMap_smul, ← TensorProduct.tmul_smul]
  exact congrArg _ (Subtype.ext (quantumDividedPower_one_pow D i _ n))

private theorem specializedDividedF_one_pow (i : ι) (n : ℕ) :
    specializedDividedF D R i 1 ^ n =
      algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ D.symmetrizer i)
        (laurentQuantumFactorial n)) • specializedDividedF D R i n := by
  rw [specializedDividedF_def, specializedDividedF_def, Algebra.TensorProduct.tmul_pow, one_pow,
    algebraMap_smul, ← TensorProduct.tmul_smul]
  exact congrArg _ (Subtype.ext (quantumDividedPower_one_pow D i _ n))

/-- In `U_R`, the power `(Eᵢ^(1))ⁿ` vanishes exactly when the quantum factorial `[n]!` in the
parameter `vᵢ = v^(dᵢ)` vanishes in `R`. -/
theorem specializedDividedE_one_pow_eq_zero_iff (i : ι) (n : ℕ) :
    specializedDividedE D R i 1 ^ n = 0 ↔ algebraMap ℤ[T;T⁻¹] R
      (laurentEval (genericUnit ℤ ^ D.symmetrizer i) (laurentQuantumFactorial n)) = 0 := by
  rw [specializedDividedE_one_pow]
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  simpa [specializedPowerCoeff_specializedDividedE, Algebra.algebraMap_eq_smul_one] using
    congrArg (specializedPowerCoeff D R i n) h

/-- In `U_R`, the power `(Fᵢ^(1))ⁿ` vanishes exactly when the quantum factorial `[n]!` in the
parameter `vᵢ = v^(dᵢ)` vanishes in `R`. -/
theorem specializedDividedF_one_pow_eq_zero_iff (i : ι) (n : ℕ) :
    specializedDividedF D R i 1 ^ n = 0 ↔ algebraMap ℤ[T;T⁻¹] R
      (laurentEval (genericUnit ℤ ^ D.symmetrizer i) (laurentQuantumFactorial n)) = 0 := by
  rw [specializedDividedF_one_pow]
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  simpa [specializedInvolution_specializedDividedF, specializedPowerCoeff_specializedDividedE,
    Algebra.algebraMap_eq_smul_one] using
    congrArg (specializedPowerCoeff D R i n ∘ₗ specializedInvolution D R) h

private theorem algebraMap_laurentEval_two (d : ℕ) :
    algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d) (laurentQuantumFactorial 2)) =
      algebraMap ℤ[T;T⁻¹] R (T d) + algebraMap ℤ[T;T⁻¹] R (T (-d)) := by
  have h2 : laurentQuantumFactorial 2 = T 1 + T (-1) := by
    rw [laurentQuantumFactorial_def, Finset.prod_range_succ, Finset.prod_range_one]
    have h := laurentQuantumInteger_add 1 1
    simp only [laurentQuantumInteger_one, mul_one] at h
    simpa using h
  rw [h2, map_add, laurentEval_T, laurentEval_T, ← map_add]
  congr 1
  rw [zpow_one, ← zpow_natCast, ← zpow_mul, genericUnit_zpow_val, genericUnit_zpow_val, mul_neg_one]

private theorem algebraMap_laurentEval_two_eq_zero {d : ℕ}
    (hR : algebraMap ℤ[T;T⁻¹] R (T d) ^ 2 = -1) :
    algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d) (laurentQuantumFactorial 2)) = 0 := by
  rw [algebraMap_laurentEval_two]
  have h1 : algebraMap ℤ[T;T⁻¹] R (T d) * algebraMap ℤ[T;T⁻¹] R (T (-d)) = 1 := by
    rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  linear_combination algebraMap ℤ[T;T⁻¹] R (T (-d)) * hR - algebraMap ℤ[T;T⁻¹] R (T d) * h1

private theorem algebraMap_laurentEval_two_eq_two (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (d : ℕ) :
    algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d) (laurentQuantumFactorial 2)) = 2 := by
  have hT : algebraMap ℤ[T;T⁻¹] R (T d) = 1 := by
    rw [← mul_one (d : ℤ), ← T_pow, map_pow, hR, one_pow]
  have hT' : algebraMap ℤ[T;T⁻¹] R (T (-d)) = 1 := by
    rw [← one_mul (algebraMap ℤ[T;T⁻¹] R (T (-d))), ← hT, ← map_mul, ← T_add, add_neg_cancel,
      T_zero, map_one, hT]
  rw [algebraMap_laurentEval_two, hT, hT', one_add_one_eq_two]

/-- **At `vᵢ² = -1` the square of `Eᵢ^(1)` vanishes**, while `Eᵢ^(2)` does not if `R ≠ 0`, by
`TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_ne_zero`. This applies to `R = ℂ` with
`v = √-1` if `dᵢ = 1`, and to every ring of characteristic two with `v = 1`, such as `𝔽₂`. -/
theorem specializedDividedE_one_sq_eq_zero {i : ι}
    (hR : algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i)) ^ 2 = -1) :
    specializedDividedE D R i 1 ^ 2 = 0 :=
  (specializedDividedE_one_pow_eq_zero_iff D R i 2).2 (algebraMap_laurentEval_two_eq_zero R hR)

/-- **At `vᵢ² = -1` the square of `Fᵢ^(1)` vanishes**, while `Fᵢ^(2)` does not if `R ≠ 0`, by
`TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_ne_zero`. -/
theorem specializedDividedF_one_sq_eq_zero {i : ι}
    (hR : algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i)) ^ 2 = -1) :
    specializedDividedF D R i 1 ^ 2 = 0 :=
  (specializedDividedF_one_pow_eq_zero_iff D R i 2).2 (algebraMap_laurentEval_two_eq_zero R hR)

/-- At `v = 1` the square of `Eᵢ^(1)` is `2 Eᵢ^(2)`. So `Eᵢ^(2)` is `(Eᵢ^(1))² / 2` if `2` is
invertible in `R`. -/
theorem specializedDividedE_one_sq_of_algebraMap_T_eq_one
    (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) :
    specializedDividedE D R i 1 ^ 2 = (2 : R) • specializedDividedE D R i 2 := by
  rw [specializedDividedE_one_pow, algebraMap_laurentEval_two_eq_two R hR]

/-- At `v = 1` the square of `Fᵢ^(1)` is `2 Fᵢ^(2)`. So `Fᵢ^(2)` is `(Fᵢ^(1))² / 2` if `2` is
invertible in `R`. -/
theorem specializedDividedF_one_sq_of_algebraMap_T_eq_one
    (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1) (i : ι) :
    specializedDividedF D R i 1 ^ 2 = (2 : R) • specializedDividedF D R i 2 := by
  rw [specializedDividedF_one_pow, algebraMap_laurentEval_two_eq_two R hR]

end Specialized

end TauCeti.QuantizedEnvelopingAlgebra
