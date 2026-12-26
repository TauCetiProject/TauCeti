/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.Frobenius.ModifiedDatum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.AdString
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization.DividedPower
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Serre.Basic
import TauCeti.QuantumGroups.QuantumInteger.RootOfUnity.Serre

/-!
# The Serre relations of the modified datum at a root of unity

Let `k` be a field over `ℤ[v, v⁻¹]` in which the image `ζ` of `v` has `ζ²` of order `L ≥ 1`, and let
`U_k` be the specialized integral form of the quantized enveloping algebra of a Cartan datum `D`.
Let `ℓᵢ` be the order of `ζᵢ²`, and let `D*` be the modified datum, with Cartan matrix
`aᵢⱼ* = ℓⱼ aᵢⱼ / ℓᵢ`. This file proves that the elements `Eᵢ^(ℓᵢ)` satisfy the Serre relations of
`D*`: for `i ≠ j`,

  `∑_(s ≤ 1 - aᵢⱼ*) (-1)^s Eᵢ^(ℓᵢ (1 - aᵢⱼ* - s)) Eⱼ^(ℓⱼ) Eᵢ^(ℓᵢ s) = 0`,

and the same for the `Fᵢ`. These are the Serre relations needed for the splitting
`Xᵢ^(n) ↦ Eᵢ^(ℓᵢ n)` of the quantum Frobenius map on the positive half. They hold for every Cartan
datum and every `L ≥ 1`. The products of the `Eᵢ^(ℓᵢ n)` can differ by signs from those of the
classical divided powers.

The relation comes from the generic relations `S_n(Eⱼ^(m)) = 0` for `n > -aᵢⱼ m`, where `S_n` is the
`q`-commutator string with `Eᵢ`. They follow from the Serre relation by the Leibniz rule, have
coefficients in `ℤ[v, v⁻¹]`, and so hold in `U_k`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.sum_specializedDividedE_frobeniusOrder_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.sum_specializedDividedF_frobeniusOrder_eq_zero`: the
  relations.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 35.
-/

public section

open Finset LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] {L : ℕ} {i j : ι}

local notation "K₀" => FractionRing ℤ[T;T⁻¹]

omit [DecidableEq ι] in
/-- If `ζ²` has order `L`, then `ζᵢ² = ζ^(2 dᵢ)` has order `ℓᵢ`. -/
theorem isPrimitiveRoot_laurentParameter_pow_symmetrizer_sq
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (i : ι) :
    IsPrimitiveRoot ((laurentParameter k ^ D.symmetrizer i) ^ 2) (D.frobeniusOrder L i) := by
  have h := D.toSymmetrizableDatum.isPrimitiveRoot_pow_two_mul_symmetrizer hζ i
  rw [mul_comm, pow_mul] at h
  simpa using h

omit [DecidableEq ι] in
/-- The relation `ℓᵢ (-aᵢⱼ*) = ℓⱼ (-aᵢⱼ)` in natural numbers, in terms of the length of the Serre
relation of `D*`. -/
private theorem exists_serreLength_eq (hL : 0 < L) (hij : i ≠ j) : ∃ m c : ℕ,
    D.cartan i j = -m ∧ (D.modifiedDatum L hL).serreLength i j = c + 1 ∧
      D.frobeniusOrder L i * c = D.frobeniusOrder L j * m := by
  have h1 := D.toSymmetrizableDatum.frobeniusOrder_mul_modifiedDatum_cartan L hL i j
  simp only [← D.cartan_modifiedDatum, CartanDatum.toSymmetrizableDatum_cartan,
    CartanDatum.toSymmetrizableDatum_frobeniusOrder] at h1
  have hm := D.natCast_toNat_neg_cartan hij
  have hc := (D.modifiedDatum L hL).natCast_toNat_neg_cartan hij
  refine ⟨(-D.cartan i j).toNat, (-(D.modifiedDatum L hL).cartan i j).toNat, by rw [hm, neg_neg],
    (D.modifiedDatum L hL).serreLength_eq_toNat_add_one hij, ?_⟩
  zify
  linear_combination (D.frobeniusOrder L i : ℤ) * hc - (D.frobeniusOrder L j : ℤ) * hm - h1

omit [DecidableEq ι] in
/-- The length `1 - aᵢⱼ` of the Serre relation of `D`, for `aᵢⱼ = -m`. -/
private theorem serreLength_eq_of_cartan_eq (hij : i ≠ j) {m : ℕ} (hm : D.cartan i j = -m) :
    D.serreLength i j = m + 1 := by
  rw [D.serreLength_eq_toNat_add_one hij, hm, neg_neg, Int.toNat_natCast]

/-- The argument for `Eᵢ`, `Eⱼ` and for `Fᵢ`, `Fⱼ`: `x` multiplies like the divided powers of `Eᵢ`,
and `x` and `y` satisfy the specializations of the generic relations of length `n > ℓⱼ (-aᵢⱼ)`. -/
private theorem sum_frobeniusOrder_eq_zero (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (hij : i ≠ j)
    {x : ℕ → IntegralFormBaseChange D k} {y : IntegralFormBaseChange D k}
    (hx : ∀ a b, x a * x b =
      quantumBinomial (laurentParameter k ^ D.symmetrizer i) (a + b) a • x (a + b))
    (hy : ∀ m : ℕ, D.cartan i j = -m → ∀ n, D.frobeniusOrder L j * m < n →
      ∑ s ∈ range (n + 1), algebraMap ℤ[T;T⁻¹] k ((-1) ^ s * T (D.symmetrizer i *
        ((s : ℤ) * (D.frobeniusOrder L j * D.cartan i j + n - 1)))) • (x (n - s) * y * x s) = 0) :
    ∑ s ∈ range ((D.modifiedDatum L hL).serreLength i j + 1), (-1 : k) ^ s •
      (x (D.frobeniusOrder L i * ((D.modifiedDatum L hL).serreLength i j - s)) * y *
        x (D.frobeniusOrder L i * s)) = 0 := by
  obtain ⟨m, c, hm, hlen, hcm⟩ := exists_serreLength_eq (D := D) hL hij
  have hp := isPrimitiveRoot_laurentParameter_pow_symmetrizer_sq (D := D) hζ i
  have h4 : (D.frobeniusOrder L i : ℤ) * c = D.frobeniusOrder L j * m := by exact_mod_cast hcm
  rw [hlen]
  refine hp.sum_neg_one_pow_smul_mul_mul_eq_zero (D.frobeniusOrder_pos hL i) hx fun n _ hn => ?_
  rw [← hy m hm n (hcm ▸ hn)]
  refine sum_congr rfl fun s _ => ?_
  rw [map_mul, map_pow, map_neg, map_one, algebraMap_T_eq_laurentParameter_zpow,
    zpow_mul _ (D.symmetrizer i : ℤ), zpow_natCast _ (D.symmetrizer i), h4, hm]
  congr 3
  ring

/-- **The Serre relations of the modified datum** for the elements `Eᵢ^(ℓᵢ)` at a root of unity: for
`i ≠ j`, if `ζ²` has order `L ≥ 1`. -/
theorem sum_specializedDividedE_frobeniusOrder_eq_zero (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (hij : i ≠ j) :
    ∑ s ∈ range ((D.modifiedDatum L hL).serreLength i j + 1), (-1 : k) ^ s •
      (specializedDividedE D k i
          (D.frobeniusOrder L i * ((D.modifiedDatum L hL).serreLength i j - s)) *
        specializedDividedE D k j (D.frobeniusOrder L j) *
        specializedDividedE D k i (D.frobeniusOrder L i * s)) = 0 := by
  have hv := isGenericQuantumParameter_laurentParameter_pow_symmetrizer D K₀
  refine sum_frobeniusOrder_eq_zero hL hζ hij
    (specializedDividedE_mul_eq_quantumBinomial_smul D k i) fun m hm n hn => ?_
  have h : qCommString (laurentParameter K₀ ^ D.symmetrizer i) (D.cartan i j)
      (e D (laurentParameter K₀) i) (e D (laurentParameter K₀) j) (m + 1) = 0 := by
    rw [← adStringE_def, ← serreLength_eq_of_cartan_eq hij hm,
      adStringE_serreLength_eq_zero hij (quantumFactorial_ne_zero (hv i) _)]
  rw [specializedDividedE_def D k j]
  exact sum_specializedDividedE_mul_tmul_mul_eq_zero i _
    (qCommString_quantumDividedPower_eq_zero _ h _ (quantumFactorial_ne_zero (hv i) n) hn)

/-- **The Serre relations of the modified datum** for the elements `Fᵢ^(ℓᵢ)` at a root of unity: for
`i ≠ j`, if `ζ²` has order `L ≥ 1`. -/
theorem sum_specializedDividedF_frobeniusOrder_eq_zero (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (hij : i ≠ j) :
    ∑ s ∈ range ((D.modifiedDatum L hL).serreLength i j + 1), (-1 : k) ^ s •
      (specializedDividedF D k i
          (D.frobeniusOrder L i * ((D.modifiedDatum L hL).serreLength i j - s)) *
        specializedDividedF D k j (D.frobeniusOrder L j) *
        specializedDividedF D k i (D.frobeniusOrder L i * s)) = 0 := by
  have hv := isGenericQuantumParameter_laurentParameter_pow_symmetrizer D K₀
  refine sum_frobeniusOrder_eq_zero hL hζ hij
    (specializedDividedF_mul_eq_quantumBinomial_smul D k i) fun m hm n hn => ?_
  have h : qCommString (laurentParameter K₀ ^ D.symmetrizer i) (D.cartan i j)
      (f D (laurentParameter K₀) i) (f D (laurentParameter K₀) j) (m + 1) = 0 := by
    rw [← serreLength_eq_of_cartan_eq hij hm, qCommString_serreLength,
      serreF_eq_zero D _ hij (quantumFactorial_ne_zero (hv i) _), smul_zero]
  rw [specializedDividedF_def D k j]
  exact sum_specializedDividedF_mul_tmul_mul_eq_zero i _
    (qCommString_quantumDividedPower_eq_zero _ h _ (quantumFactorial_ne_zero (hv i) n) hn)

end TauCeti.QuantizedEnvelopingAlgebra
