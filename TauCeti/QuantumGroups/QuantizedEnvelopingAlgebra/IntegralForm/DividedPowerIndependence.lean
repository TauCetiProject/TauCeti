/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.QuantumGroups.HalfAlgebra.PolynomialProjection
import TauCeti.QuantumGroups.HalfAlgebra.RankOne
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Chevalley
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
counit on `U⁻` and `U⁰`, and on `U⁺` the coefficient of `Xⁿ` in the image under the projection
`TauCeti.halfToPolynomial` with `θᵢ ↦ X` and `θⱼ ↦ 0` for `j ≠ i`. Then
`[n]! cₙ` takes values in `A` on `U_A = U_A⁻ U_A⁰ U_A⁺`, because
`([n]! / [m]!) cₙ₋ₘ = [n choose m] [n - m]! cₙ₋ₘ`. So it is a linear form on `U_A` which sends
`Eᵢ^(m)` to `δₘₙ`, and this property is preserved by base change to `R`.

If `vᵢ² = -1` in `R ≠ 0`, then `(Eᵢ^(1))² = 0` and `Eᵢ^(2) ≠ 0`. This applies to `R = ℂ` with
`v = √-1` and `dᵢ = 1`, and also to `R = 𝔽₂` with `v = 1`. So the specialized divided power `Eᵢ^(2)`
cannot be defined as `(Eᵢ^(1))² / [2]!` there.

The `Eᵢ^(n)` are also independent over `A` in the positive half `U_A⁺` of the integral form in the
quantized enveloping algebra over any field `K` in which `A` embeds, and the `Fᵢ^(n)` in the
negative half `U_A⁻`. Here `v` is generic, and it is enough that the powers of `Eᵢ` are independent
over `K`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.linearIndependent_specializedDividedE`,
  `TauCeti.QuantizedEnvelopingAlgebra.linearIndependent_specializedDividedF`: the independence.
* `TauCeti.QuantizedEnvelopingAlgebra.linearIndependent_quantumDividedPower_e`,
  `TauCeti.QuantizedEnvelopingAlgebra.linearIndependent_quantumDividedPower_f`: the independence in
  `U_A⁺` and `U_A⁻`, if `A` embeds in `K`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_ne_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_ne_zero`: none vanishes if `R ≠ 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_one_pow_eq_zero_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_one_pow_eq_zero_iff`: `(Eᵢ^(1))ⁿ` and
  `(Fᵢ^(1))ⁿ` vanish in `U_R` exactly when `[n]!` in the parameter `vᵢ` vanishes in `R`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_one_sq_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_one_sq_eq_zero`: the case `vᵢ² = -1`.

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

/-- The projection of the half algebra to the polynomials in `θᵢ`. The norms of the powers of `θᵢ`
are not zero, because `v` is generic. -/
private noncomputable abbrev toPolynomial (hv : IsGenericQuantumParameter v) (i : ι) :
    Half χ hχ →ₐ[K] Polynomial K :=
  halfToPolynomial χ hχ i fun n => (IsRegular.of_ne_zero
    (freePairing_ι_pow_ι_pow_ne_zero D (hv.pow (D.symmetrizer_pos i)) n)).left

/-- The coefficient of `Eᵢⁿ` in the triangular decomposition. -/
private noncomputable def powerCoeff (hv : IsGenericQuantumParameter v) (i : ι) (n : ℕ) :
    QuantizedEnvelopingAlgebra D v →ₗ[K] K :=
  (dualDistrib K _ _ (((counitAlgHom D v).toLinearMap ∘ₗ (negativeHalf D v).toLinearMap) ⊗ₜ
    dualDistrib K _ _ (((counitAlgHom D v).toLinearMap ∘ₗ (torusAlgHom D v).toLinearMap) ⊗ₜ
      (Polynomial.lcoeff K n ∘ₗ (toPolynomial hv i).toLinearMap)))) ∘ₗ
    (triangularEquiv hv.ne_zero).symm.toLinearMap

private theorem powerCoeff_mul (hv : IsGenericQuantumParameter v) (i : ι) (n : ℕ)
    (x : Half χ hχ) (a : AddMonoidAlgebra K Y) (z : Half χ hχ) :
    powerCoeff hv i n (negativeHalf D v x * (torusAlgHom D v a * positiveHalf D v z)) =
      counitAlgHom D v (negativeHalf D v x) *
        (counitAlgHom D v (torusAlgHom D v a) * (toPolynomial hv i z).coeff n) := by
  simp [powerCoeff]

private theorem powerCoeff_positiveHalf (hv : IsGenericQuantumParameter v) (i : ι) (n : ℕ)
    (z : Half χ hχ) : powerCoeff hv i n (positiveHalf D v z) = (toPolynomial hv i z).coeff n := by
  simpa using powerCoeff_mul hv i n 1 1 z

/-- If the numbers `[n]! cₙ(z)` lie in `A`, then so do the numbers `[n]! cₙ(θⱼ^(m) z)`. -/
private theorem factorial_mul_coeff_dividedPower_mul_mem (hv : IsGenericQuantumParameter v)
    (i j : ι) (m : ℕ) {z : Half χ hχ}
    (hz : ∀ n, quantumFactorial (v ^ D.symmetrizer i) n * (toPolynomial hv i z).coeff n ∈
      (algebraMap ℤ[T;T⁻¹] K).range) (n : ℕ) :
    quantumFactorial (v ^ D.symmetrizer i) n *
      (toPolynomial hv i (quantumDividedPower (v ^ D.symmetrizer j) (θ j) m * z)).coeff n ∈
        (algebraMap ℤ[T;T⁻¹] K).range := by
  rw [quantumDividedPower_def, smul_mul_assoc, map_smul, map_mul, map_pow,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rcases eq_or_ne j i with rfl | hij
  · rw [halfToPolynomial_generator_self, Polynomial.coeff_X_pow_mul']
    split_ifs with hmn
    · obtain ⟨a, ha⟩ := hz (n - m)
      refine ⟨laurentQuantumBinomialAt D j n m * a, ?_⟩
      have hd := hv.pow (D.symmetrizer_pos j)
      have := quantumFactorial_ne_zero hd m
      have := quantumFactorial_ne_zero hd (n - m)
      rw [map_mul, ha, algebraMap_laurentQuantumBinomialAt,
        quantumBinomial_eq_div (quantumFactorial_ne_zero hd n) hmn]
      field_simp
    · simp [zero_mem]
  · rw [halfToPolynomial_generator_of_ne χ hχ _ hij]
    cases m with
    | zero => simpa using hz n
    | succ m => simp [zero_mem]

/-- On the positive part `U_A⁺`, the forms `[n]! cₙ` take values in `A`. -/
private theorem exists_positiveHalf_eq (hv : IsGenericQuantumParameter v) (i : ι)
    {p : QuantizedEnvelopingAlgebra D v} (hp : p ∈ integralFormPositive D K) :
    ∃ z : Half χ hχ, positiveHalf D v z = p ∧ ∀ n,
      quantumFactorial (v ^ D.symmetrizer i) n * (toPolynomial hv i z).coeff n ∈
        (algebraMap ℤ[T;T⁻¹] K).range := by
  rw [mem_integralFormPositive_iff] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    induction hp using Submonoid.closure_induction_left with
    | one =>
      refine ⟨1, map_one _, fun n => ?_⟩
      cases n with
      | zero => simp [one_mem]
      | succ n => simp [Polynomial.coeff_one, zero_mem]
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
      rw [map_add, Polynomial.coeff_add, mul_add]; exact add_mem (h₁ n) (h₂ n)⟩
  | smul a p _ h =>
    obtain ⟨z, rfl, h⟩ := h
    refine ⟨algebraMap ℤ[T;T⁻¹] K a • z, by rw [map_smul, algebraMap_smul], fun n => ?_⟩
    rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_left_comm]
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
          exact fun j m => (Subalgebra.mem_restrictScalars _).2
            ⟨quantumDividedPower (v ^ D.symmetrizer j) (θ j) m, by simp⟩
        exact (Subalgebra.mem_restrictScalars _).1 (hle ha)
      obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).1 ha'
      have ht' := ht
      rw [integralFormTorus_eq_map] at ht'
      obtain ⟨s, -, hs⟩ := ht'
      rw [AlgHom.coe_toRingHom, AlgHom.restrictScalars_apply] at hs
      subst hs
      obtain ⟨a₁, h₁⟩ := counitAlgHom_mem_range_of_mem_integralForm
        (integralFormNegative_le_integralForm D K ha)
      obtain ⟨a₂, h₂⟩ := counitAlgHom_mem_range_of_mem_integralForm
        (integralFormTorus_le_integralForm D ht)
      obtain ⟨a₃, h₃⟩ := hz n
      refine ⟨a₁ * (a₂ * a₃), ?_⟩
      rw [powerCoeff_mul, map_mul, map_mul, h₁, h₂, h₃]
      ring
    | add b₁ _ b₂ _ h₁ h₂ => rw [mul_add, map_add, mul_add]; exact add_mem h₁ h₂
  | add x₁ _ x₂ _ h₁ h₂ => rw [map_add, mul_add]; exact add_mem h₁ h₂

private theorem quantumFactorial_mul_powerCoeff_dividedPower (hv : IsGenericQuantumParameter v)
    (i : ι) (n m : ℕ) :
    quantumFactorial (v ^ D.symmetrizer i) n *
        powerCoeff hv i n (quantumDividedPower (v ^ D.symmetrizer i) (e D v i) m) =
      if m = n then 1 else 0 := by
  have h : quantumDividedPower (v ^ D.symmetrizer i) (e D v i) m =
      positiveHalf D v (quantumDividedPower (v ^ D.symmetrizer i) (θ i) m) := by simp
  rw [h, powerCoeff_positiveHalf, quantumDividedPower_def, map_smul, map_pow,
    halfToPolynomial_generator_self, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    Polynomial.coeff_X_pow]
  simp only [eq_comm (a := n)]
  split_ifs with hmn
  · rw [hmn, mul_one, mul_inv_cancel₀ (quantumFactorial_ne_zero (hv.pow (D.symmetrizer_pos i)) n)]
  · simp

end Coefficient

/-! ### Independence in the halves of the integral form -/

section Half

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] [FaithfulSMul ℤ[T;T⁻¹] K]

variable (D K) in
/-- The divided powers `Eᵢ^(n)`, `n ≥ 0`, are linearly independent over `A` in `U_A⁺`, if `A` embeds
in `K`. -/
theorem linearIndependent_quantumDividedPower_e (i : ι) :
    LinearIndependent ℤ[T;T⁻¹] fun n : ℕ => (⟨_, quantumDividedPower_e_mem_integralFormPositive i n⟩
      : integralFormPositive D K) := by
  have hv := isGenericQuantumParameter_laurentParameter K
  have hi := hv.pow (D.symmetrizer_pos i)
  have hpow : LinearIndependent K fun n : ℕ => e D (laurentParameter K) i ^ n := by
    have := (linearIndependent_halfGenerator_pow _ (cartanBraiding_symm D (laurentParameter K)) i
      fun n => (IsRegular.of_ne_zero (freePairing_ι_pow_ι_pow_ne_zero D hi n)).left).map'
        (positiveHalf D _).toLinearMap (LinearMap.ker_eq_bot.2 (positiveHalf_injective hv.ne_zero))
    simpa [Function.comp_def] using this
  have hdiv : LinearIndependent K fun n : ℕ =>
      quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
        (e D (laurentParameter K) i) n := by
    convert hpow.units_smul fun n => (Units.mk0 _ (quantumFactorial_ne_zero hi n))⁻¹ using 2 with n
    rw [quantumDividedPower_def, Pi.smul_apply', Units.smul_def, Units.val_inv_eq_inv_val,
      Units.val_mk0]
  refine LinearIndependent.of_comp (integralFormPositive D K).val.toLinearMap ?_
  exact hdiv.restrict_scalars' ℤ[T;T⁻¹]

variable (D K) in
/-- The divided powers `Fᵢ^(n)`, `n ≥ 0`, are linearly independent over `A` in `U_A⁻`, if `A` embeds
in `K`. -/
theorem linearIndependent_quantumDividedPower_f (i : ι) :
    LinearIndependent ℤ[T;T⁻¹] fun n : ℕ => (⟨_, quantumDividedPower_f_mem_integralFormNegative i n⟩
      : integralFormNegative D K) := by
  simpa only [Function.comp_def, AlgEquiv.toLinearMap_apply,
    integralFormPositiveEquivNegative_quantumDividedPower] using
      (linearIndependent_quantumDividedPower_e D K i).map'
        (integralFormPositiveEquivNegative D K).toLinearMap
        (LinearMap.ker_eq_bot.2 (integralFormPositiveEquivNegative D K).injective)

end Half

/-! ### Independence in the specializations -/

section Specialized

variable (D) (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

local notation "𝕂" => FractionRing ℤ[T;T⁻¹]
local notation "hv" => isGenericQuantumParameter_laurentParameter 𝕂

private theorem smul_powerCoeff_mem_range (i : ι) (n : ℕ) (x : integralForm D 𝕂) :
    (quantumFactorial (laurentParameter 𝕂 ^ D.symmetrizer i) n • powerCoeff hv i n)
      ((integralForm D 𝕂).val.toLinearMap x) ∈ LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] 𝕂) := by
  obtain ⟨a, ha⟩ := quantumFactorial_mul_powerCoeff_mem_range hv i n x.property
  exact ⟨a, by rw [Algebra.linearMap_apply, ha, LinearMap.smul_apply, smul_eq_mul,
    AlgHom.toLinearMap_apply, Subalgebra.coe_val]⟩

/-- The form `[n]! cₙ` on `U_A`. -/
private noncomputable def integralPowerCoeff (i : ι) (n : ℕ) :
    integralForm D 𝕂 →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  LinearMap.restrictScalarsRange (integralForm D 𝕂).val.toLinearMap
    (Algebra.linearMap ℤ[T;T⁻¹] 𝕂) (FaithfulSMul.algebraMap_injective _ _)
    (quantumFactorial (laurentParameter 𝕂 ^ D.symmetrizer i) n • powerCoeff hv i n)
    (smul_powerCoeff_mem_range D i n)

private theorem algebraMap_integralPowerCoeff (i : ι) (n : ℕ) (x : integralForm D 𝕂) :
    algebraMap ℤ[T;T⁻¹] 𝕂 (integralPowerCoeff D i n x) =
      quantumFactorial (laurentParameter 𝕂 ^ D.symmetrizer i) n *
        powerCoeff hv i n (x : QuantizedEnvelopingAlgebra D (laurentParameter 𝕂)) := by
  have h := LinearMap.restrictScalarsRange_apply (integralForm D 𝕂).val.toLinearMap
    (Algebra.linearMap ℤ[T;T⁻¹] 𝕂) (FaithfulSMul.algebraMap_injective _ _) _
    (smul_powerCoeff_mem_range D i n) x
  rw [Algebra.linearMap_apply, LinearMap.smul_apply, smul_eq_mul, AlgHom.toLinearMap_apply,
    Subalgebra.coe_val] at h
  rw [integralPowerCoeff]
  exact h

/-- The base change of the form `[n]! cₙ` to `U_R`. -/
private noncomputable def specializedPowerCoeff (i : ι) (n : ℕ) :
    IntegralFormBaseChange D R →ₗ[R] R :=
  Module.Dual.baseChange R (integralPowerCoeff D i n)

private theorem specializedPowerCoeff_specializedDividedE (i : ι) (n m : ℕ) :
    specializedPowerCoeff D R i n (specializedDividedE D R i m) = if m = n then 1 else 0 := by
  have h : integralPowerCoeff D i n
      ⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := 𝕂) i m⟩ =
        if m = n then 1 else 0 := by
    apply FaithfulSMul.algebraMap_injective ℤ[T;T⁻¹] 𝕂
    rw [algebraMap_integralPowerCoeff, quantumFactorial_mul_powerCoeff_dividedPower]
    split_ifs <;> simp
  rw [specializedDividedE_def, specializedPowerCoeff, Module.Dual.baseChange_apply_tmul, h]
  split_ifs <;> simp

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
  .of_comp (specializedChevalleyInvolution D R).toLinearMap <| by
    simpa [Function.comp_def] using linearIndependent_specializedDividedE D R i

/-- No divided power `Eᵢ^(n)` vanishes in a nonzero specialization. -/
@[simp]
theorem specializedDividedE_ne_zero [Nontrivial R] (i : ι) (n : ℕ) :
    specializedDividedE D R i n ≠ 0 :=
  (linearIndependent_specializedDividedE D R i).ne_zero n

/-- No divided power `Fᵢ^(n)` vanishes in a nonzero specialization. -/
@[simp]
theorem specializedDividedF_ne_zero [Nontrivial R] (i : ι) (n : ℕ) :
    specializedDividedF D R i n ≠ 0 :=
  (linearIndependent_specializedDividedF D R i).ne_zero n

/-! ### Powers of `Eᵢ^(1)` and `Fᵢ^(1)` -/

/-- In `U_R`, the power `(Eᵢ^(1))ⁿ` vanishes exactly when the quantum factorial `[n]!` in the
parameter `vᵢ = v^(dᵢ)` vanishes in `R`. -/
@[simp]
theorem specializedDividedE_one_pow_eq_zero_iff (i : ι) (n : ℕ) :
    specializedDividedE D R i 1 ^ n = 0 ↔ algebraMap ℤ[T;T⁻¹] R
      (laurentEval (genericUnit ℤ ^ D.symmetrizer i) (laurentQuantumFactorial n)) = 0 := by
  rw [specializedDividedE_one_pow]
  exact ((linearIndependent_specializedDividedE D R i).smul_left_injective n).eq_iff'
    (zero_smul R _)

/-- In `U_R`, the power `(Fᵢ^(1))ⁿ` vanishes exactly when the quantum factorial `[n]!` in the
parameter `vᵢ = v^(dᵢ)` vanishes in `R`. -/
@[simp]
theorem specializedDividedF_one_pow_eq_zero_iff (i : ι) (n : ℕ) :
    specializedDividedF D R i 1 ^ n = 0 ↔ algebraMap ℤ[T;T⁻¹] R
      (laurentEval (genericUnit ℤ ^ D.symmetrizer i) (laurentQuantumFactorial n)) = 0 := by
  rw [specializedDividedF_one_pow]
  exact ((linearIndependent_specializedDividedF D R i).smul_left_injective n).eq_iff'
    (zero_smul R _)

/-- **At `vᵢ² = -1` the square of `Eᵢ^(1)` vanishes**, while `Eᵢ^(2)` does not if `R ≠ 0`, by
`TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_ne_zero`. This applies to `R = ℂ` with
`v = √-1` if `dᵢ = 1`, and to every ring of characteristic two with `v = 1`, such as `𝔽₂`. -/
theorem specializedDividedE_one_sq_eq_zero {i : ι}
    (hR : algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i)) ^ 2 = -1) :
    specializedDividedE D R i 1 ^ 2 = 0 :=
  (specializedDividedE_one_pow_eq_zero_iff D R i 2).2
    (algebraMap_laurentEval_laurentQuantumFactorial_two_eq_zero hR)

/-- **At `vᵢ² = -1` the square of `Fᵢ^(1)` vanishes**, while `Fᵢ^(2)` does not if `R ≠ 0`, by
`TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_ne_zero`. -/
theorem specializedDividedF_one_sq_eq_zero {i : ι}
    (hR : algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i)) ^ 2 = -1) :
    specializedDividedF D R i 1 ^ 2 = 0 :=
  (specializedDividedF_one_pow_eq_zero_iff D R i 2).2
    (algebraMap_laurentEval_laurentQuantumFactorial_two_eq_zero hR)

end Specialized

end TauCeti.QuantizedEnvelopingAlgebra
