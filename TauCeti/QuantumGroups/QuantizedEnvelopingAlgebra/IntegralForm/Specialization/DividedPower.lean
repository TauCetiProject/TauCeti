/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization
public import TauCeti.QuantumGroups.QuantumInteger.CommutatorString

/-!
# Relations between divided powers in the specialized integral form

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form inside the quantized enveloping algebra
`U_v` over the fraction field of `A`, and let `U_R = R ⊗_A U_A` for a commutative `A`-algebra `R`. A
linear relation over `A` between elements of `U_A` can be checked in `U_v`, and then holds in `U_R`.
This file applies the principle to the product of two divided powers of `Eᵢ` and to the vanishing of
a `q`-commutator string with `Eᵢ`, and the same for `Fᵢ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.sum_smul_one_tmul_eq_zero`: a relation over `A` in `U_v`
  between elements of `U_A` holds in `U_R`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedE_mul_specializedDividedE`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedDividedF_mul_specializedDividedF`:
  `Eᵢ^(a) Eᵢ^(b) = [a + b choose a]ᵢ Eᵢ^(a+b)` in `U_R`, and the same for `Fᵢ`. Over a field the
  coefficient is the Gaussian binomial at the image of `vᵢ`
  (`specializedDividedE_mul_eq_quantumBinomial_smul`,
  `specializedDividedF_mul_eq_quantumBinomial_smul`).
* `TauCeti.QuantizedEnvelopingAlgebra.sum_specializedDividedE_mul_tmul_mul_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.sum_specializedDividedF_mul_tmul_mul_eq_zero`: if a
  `q`-commutator string of `w ∈ U_A` with `Eᵢ` or `Fᵢ` vanishes in `U_v`, its specialization
  vanishes in `U_R`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open Finset LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

local notation "K₀" => FractionRing ℤ[T;T⁻¹]
local notation "U₀" => QuantizedEnvelopingAlgebra D (laurentParameter K₀)

/-- A linear relation with coefficients in `ℤ[v, v⁻¹]` between elements of `U_A` that holds in `U_v`
holds in `U_R`. -/
theorem sum_smul_one_tmul_eq_zero {σ : Type*} {t : Finset σ} {c : σ → ℤ[T;T⁻¹]}
    {x : σ → integralForm D K₀}
    (h : ∑ s ∈ t, algebraMap ℤ[T;T⁻¹] K₀ (c s) • (x s : U₀) = 0) :
    ∑ s ∈ t, algebraMap ℤ[T;T⁻¹] R (c s) • (1 ⊗ₜ x s : IntegralFormBaseChange D R) = 0 := by
  have h0 : ∑ s ∈ t, c s • x s = 0 := Subtype.ext (by simpa [algebraMap_smul] using h)
  simp only [algebraMap_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, h0,
    TensorProduct.tmul_zero]

/-! ### Products of divided powers -/

/-- The image in a field of the Gaussian binomial in `v^d`. -/
private theorem algebraMap_laurentEval_genericUnit_pow_laurentQuantumBinomial (K : Type*) [Field K]
    [Algebra ℤ[T;T⁻¹] K] (d n r : ℕ) :
    algebraMap ℤ[T;T⁻¹] K (laurentEval (R := ℤ) (genericUnit ℤ ^ d) (laurentQuantumBinomial n r)) =
      quantumBinomial (laurentParameter K ^ d) n r := by
  have h := DFunLike.congr_fun (comp_laurentEval (R := ℤ) (algebraMap ℤ[T;T⁻¹] K).toIntAlgHom
    (genericUnit ℤ ^ d)) (laurentQuantumBinomial n r)
  rw [AlgHom.comp_apply, laurentEval_laurentQuantumBinomial, Units.coe_map, MonoidHom.coe_ofClass,
    Units.val_pow_eq_pow_val, genericUnit_val, map_pow, RingHom.toIntAlgHom_apply,
    RingHom.toIntAlgHom_apply, ← laurentParameter_def] at h
  exact h

/-- The product of two divided powers in `vᵢ` of an element of `U_v`, all of whose divided powers
lie in `U_A`, specialized to `U_R`. -/
private theorem one_tmul_dividedPower_mul (i : ι) {u : U₀}
    (hu : ∀ n, quantumDividedPower (laurentParameter K₀ ^ D.symmetrizer i) u n ∈ integralForm D K₀)
    (a b : ℕ) :
    (1 ⊗ₜ ⟨_, hu a⟩ * 1 ⊗ₜ ⟨_, hu b⟩ : IntegralFormBaseChange D R) =
      algebraMap ℤ[T;T⁻¹] R (laurentEval (R := ℤ) (genericUnit ℤ ^ D.symmetrizer i)
        (laurentQuantumBinomial (a + b) a)) • 1 ⊗ₜ ⟨_, hu (a + b)⟩ := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, algebraMap_smul, ← TensorProduct.tmul_smul]
  refine congrArg _ (Subtype.ext ?_)
  rw [Subalgebra.coe_mul, Subalgebra.coe_smul, ← algebraMap_smul K₀,
    algebraMap_laurentEval_genericUnit_pow_laurentQuantumBinomial]
  exact quantumDividedPower_mul_quantumDividedPower u (quantumFactorial_ne_zero
    ((isGenericQuantumParameter_laurentParameter _).pow (D.symmetrizer_pos i)) (a + b))

variable (D R) in
/-- `Eᵢ^(a) Eᵢ^(b) = [a + b choose a]ᵢ Eᵢ^(a+b)` in `U_R`. -/
theorem specializedDividedE_mul_specializedDividedE (i : ι) (a b : ℕ) :
    specializedDividedE D R i a * specializedDividedE D R i b =
      algebraMap ℤ[T;T⁻¹] R (laurentEval (R := ℤ) (genericUnit ℤ ^ D.symmetrizer i)
        (laurentQuantumBinomial (a + b) a)) • specializedDividedE D R i (a + b) := by
  simpa only [specializedDividedE_def] using
    one_tmul_dividedPower_mul i (quantumDividedPower_e_mem_integralForm i) a b

variable (D R) in
/-- `Fᵢ^(a) Fᵢ^(b) = [a + b choose a]ᵢ Fᵢ^(a+b)` in `U_R`. -/
theorem specializedDividedF_mul_specializedDividedF (i : ι) (a b : ℕ) :
    specializedDividedF D R i a * specializedDividedF D R i b =
      algebraMap ℤ[T;T⁻¹] R (laurentEval (R := ℤ) (genericUnit ℤ ^ D.symmetrizer i)
        (laurentQuantumBinomial (a + b) a)) • specializedDividedF D R i (a + b) := by
  simpa only [specializedDividedF_def] using
    one_tmul_dividedPower_mul i (quantumDividedPower_f_mem_integralForm i) a b

section Field

variable (D) (k : Type*) [Field k] [Algebra ℤ[T;T⁻¹] k]

/-- Over a field `k`, `Eᵢ^(a) Eᵢ^(b)` is `Eᵢ^(a+b)` times the Gaussian binomial
`[a + b choose a]` at the image of `vᵢ` in `k`. -/
theorem specializedDividedE_mul_eq_quantumBinomial_smul (i : ι) (a b : ℕ) :
    specializedDividedE D k i a * specializedDividedE D k i b =
      quantumBinomial (laurentParameter k ^ D.symmetrizer i) (a + b) a •
        specializedDividedE D k i (a + b) := by
  rw [specializedDividedE_mul_specializedDividedE,
    algebraMap_laurentEval_genericUnit_pow_laurentQuantumBinomial]

/-- Over a field `k`, `Fᵢ^(a) Fᵢ^(b)` is `Fᵢ^(a+b)` times the Gaussian binomial
`[a + b choose a]` at the image of `vᵢ` in `k`. -/
theorem specializedDividedF_mul_eq_quantumBinomial_smul (i : ι) (a b : ℕ) :
    specializedDividedF D k i a * specializedDividedF D k i b =
      quantumBinomial (laurentParameter k ^ D.symmetrizer i) (a + b) a •
        specializedDividedF D k i (a + b) := by
  rw [specializedDividedF_mul_specializedDividedF,
    algebraMap_laurentEval_genericUnit_pow_laurentQuantumBinomial]

end Field

/-! ### Vanishing `q`-commutator strings -/

/-- If a `q`-commutator string of `x` and `w` with entries in `U_A` vanishes in `U_v`, the
corresponding sum vanishes in `U_R`. -/
private theorem sum_one_tmul_eq_zero_of_qCommString {x w : U₀} {d n : ℕ} {a : ℤ}
    (hx : ∀ r, quantumDividedPower (laurentParameter K₀ ^ d) x r ∈ integralForm D K₀)
    (hw : w ∈ integralForm D K₀) (h : qCommString (laurentParameter K₀ ^ d) a x w n = 0) :
    ∑ s ∈ range (n + 1), algebraMap ℤ[T;T⁻¹] R ((-1) ^ s * T (d * ((s : ℤ) * (a + n - 1)))) •
      ((1 ⊗ₜ ⟨_, hx (n - s)⟩ : IntegralFormBaseChange D R) * 1 ⊗ₜ ⟨w, hw⟩ * 1 ⊗ₜ ⟨_, hx s⟩) =
      0 := by
  have h1 := sum_smul_one_tmul_eq_zero (D := D) (R := R) (t := range (n + 1))
    (c := fun s => (-1) ^ s * T (d * ((s : ℤ) * (a + n - 1))))
    (x := fun s => ⟨_, hx (n - s)⟩ * ⟨w, hw⟩ * ⟨_, hx s⟩) (by
      rw [← h, qCommString_def]
      refine sum_congr rfl fun s _ => ?_
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, map_mul, map_pow, map_neg, map_one,
        algebraMap_T_eq_laurentParameter_zpow, zpow_mul, zpow_natCast])
  simpa only [Algebra.TensorProduct.tmul_mul_tmul, one_mul] using h1

/-- If the `q`-commutator string of length `n` of `w ∈ U_A` with `Eᵢ` vanishes in `U_v`, its
specialization vanishes in `U_R`. -/
theorem sum_specializedDividedE_mul_tmul_mul_eq_zero (i : ι) {w : U₀} (hw : w ∈ integralForm D K₀)
    {a : ℤ} {n : ℕ}
    (h : qCommString (laurentParameter K₀ ^ D.symmetrizer i) a (e D (laurentParameter K₀) i) w n =
      0) :
    ∑ s ∈ range (n + 1),
      algebraMap ℤ[T;T⁻¹] R ((-1) ^ s * T (D.symmetrizer i * ((s : ℤ) * (a + n - 1)))) •
        (specializedDividedE D R i (n - s) * 1 ⊗ₜ ⟨w, hw⟩ * specializedDividedE D R i s) = 0 := by
  simpa only [specializedDividedE_def] using
    sum_one_tmul_eq_zero_of_qCommString (quantumDividedPower_e_mem_integralForm i) hw h

/-- If the `q`-commutator string of length `n` of `w ∈ U_A` with `Fᵢ` vanishes in `U_v`, its
specialization vanishes in `U_R`. -/
theorem sum_specializedDividedF_mul_tmul_mul_eq_zero (i : ι) {w : U₀} (hw : w ∈ integralForm D K₀)
    {a : ℤ} {n : ℕ}
    (h : qCommString (laurentParameter K₀ ^ D.symmetrizer i) a (f D (laurentParameter K₀) i) w n =
      0) :
    ∑ s ∈ range (n + 1),
      algebraMap ℤ[T;T⁻¹] R ((-1) ^ s * T (D.symmetrizer i * ((s : ℤ) * (a + n - 1)))) •
        (specializedDividedF D R i (n - s) * 1 ⊗ₜ ⟨w, hw⟩ * specializedDividedF D R i s) = 0 := by
  simpa only [specializedDividedF_def] using
    sum_one_tmul_eq_zero_of_qCommString (quantumDividedPower_f_mem_integralForm i) hw h

end TauCeti.QuantizedEnvelopingAlgebra
