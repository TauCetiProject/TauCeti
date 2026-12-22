/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.Frobenius.ModifiedDatum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.AdString
import TauCeti.QuantumGroups.QuantumInteger.RootOfUnity.String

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
local notation "U₀" => QuantizedEnvelopingAlgebra D (laurentParameter K₀)

private theorem algebraMap_laurentEval_laurentQuantumBinomial (K : Type*) [Field K]
    [Algebra ℤ[T;T⁻¹] K] (d n r : ℕ) : algebraMap ℤ[T;T⁻¹] K
      (laurentEval ((isUnit_T (R := ℤ) d).unit) (laurentQuantumBinomial n r)) =
      quantumBinomial (laurentParameter K ^ d) n r := by
  let u : Kˣ := laurentParameterUnit K ^ d
  have h := laurentEval_unique (R := ℤ) u ((algebraMap ℤ[T;T⁻¹] K).toIntAlgHom.comp
    (laurentEval ((isUnit_T (R := ℤ) d).unit))) (by simp [u])
  refine (DFunLike.congr_fun h (laurentQuantumBinomial n r)).trans ?_
  simp [laurentEval_laurentQuantumBinomial, u]

/-- The Gaussian binomial `[n choose r]` in `v^d`, as an element of `ℤ[v, v⁻¹]` with the expected
image in every field. -/
private theorem exists_algebraMap_eq_quantumBinomial (d n r : ℕ) : ∃ c : ℤ[T;T⁻¹],
    algebraMap ℤ[T;T⁻¹] K₀ c = quantumBinomial (laurentParameter K₀ ^ d) n r ∧
      algebraMap ℤ[T;T⁻¹] k c = quantumBinomial (laurentParameter k ^ d) n r := by
  exact ⟨_, algebraMap_laurentEval_laurentQuantumBinomial K₀ d n r,
    algebraMap_laurentEval_laurentQuantumBinomial k d n r⟩

/-- A relation between elements of `U_A` with coefficients in `ℤ[v, v⁻¹]`, checked in `U`, holds in
`U_k`. -/
private theorem sum_smul_one_tmul_eq_zero {n : ℕ} {c : ℕ → ℤ[T;T⁻¹]} {x : ℕ → integralForm D K₀}
    (h : ∑ s ∈ range n, algebraMap ℤ[T;T⁻¹] K₀ (c s) • (x s : U₀) = 0) :
    ∑ s ∈ range n, algebraMap ℤ[T;T⁻¹] k (c s) • (1 ⊗ₜ x s : IntegralFormBaseChange D k) = 0 := by
  have h0 : ∑ s ∈ range n, c s • x s = 0 := Subtype.ext (by simpa [algebraMap_smul] using h)
  simp only [algebraMap_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, h0,
    TensorProduct.tmul_zero]

/-- Divided powers in `U_A` multiply in `U_k` with Gaussian binomial coefficients. -/
private theorem one_tmul_dividedPower_mul {x : U₀} {d : ℕ}
    (hd : IsGenericQuantumParameter (laurentParameter K₀ ^ d))
    (hx : ∀ r, quantumDividedPower (laurentParameter K₀ ^ d) x r ∈ integralForm D K₀) (a b : ℕ) :
    (1 ⊗ₜ ⟨_, hx a⟩ : IntegralFormBaseChange D k) * 1 ⊗ₜ ⟨_, hx b⟩ =
      quantumBinomial (laurentParameter k ^ d) (a + b) b • 1 ⊗ₜ ⟨_, hx (a + b)⟩ := by
  obtain ⟨e, he, he'⟩ := exists_algebraMap_eq_quantumBinomial (k := k) d (a + b) b
  rw [← he', algebraMap_smul, ← TensorProduct.tmul_smul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul]
  refine congrArg _ (Subtype.ext ?_)
  have h1 := quantumDividedPower_mul_quantumDividedPower x (quantumFactorial_ne_zero hd (a + b))
  rw [← quantumBinomial_symm _ (Nat.le_add_right a b), Nat.add_sub_cancel_left, ← he,
    algebraMap_smul] at h1
  exact h1

private theorem algebraMap_neg_one_pow_mul_T (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K] (d s : ℕ)
    (z : ℤ) : algebraMap ℤ[T;T⁻¹] K ((-1) ^ s * T (d * z)) =
      (-1) ^ s * (laurentParameter K ^ d) ^ z := by
  rw [map_mul, map_pow, map_neg, map_one, algebraMap_T_eq_laurentParameter_zpow, zpow_mul,
    zpow_natCast]

/-- If a `q`-commutator string of `x` and `w` with entries in `U_A` vanishes in `U`, the
corresponding sum vanishes in `U_k`. -/
private theorem sum_one_tmul_eq_zero_of_qCommString {x w : U₀} {d n : ℕ} {a : ℤ}
    (hx : ∀ r, quantumDividedPower (laurentParameter K₀ ^ d) x r ∈ integralForm D K₀)
    (hw : w ∈ integralForm D K₀) (h : qCommString (laurentParameter K₀ ^ d) a x w n = 0) :
    ∑ s ∈ range (n + 1), ((-1 : k) ^ s * (laurentParameter k ^ d) ^ ((s : ℤ) * (a + n - 1))) •
      ((1 ⊗ₜ ⟨_, hx (n - s)⟩ : IntegralFormBaseChange D k) * 1 ⊗ₜ ⟨w, hw⟩ * 1 ⊗ₜ ⟨_, hx s⟩) =
      0 := by
  have h1 := sum_smul_one_tmul_eq_zero (D := D) (k := k) (n := n + 1)
    (c := fun s => (-1) ^ s * T (d * ((s : ℤ) * (a + n - 1))))
    (x := fun s => ⟨_, hx (n - s)⟩ * ⟨w, hw⟩ * ⟨_, hx s⟩) (by
      rw [qCommString_def] at h
      rw [← h]
      refine sum_congr rfl fun s _ => ?_
      rw [algebraMap_neg_one_pow_mul_T]
      rfl)
  rw [← h1]
  refine sum_congr rfl fun s _ => ?_
  rw [algebraMap_neg_one_pow_mul_T, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]

omit [DecidableEq ι] in
/-- The relation `ℓᵢ (-aᵢⱼ*) = ℓⱼ (-aᵢⱼ)` in natural numbers, in terms of the lengths of the Serre
relations of `D` and `D*`. -/
private theorem exists_serreLength_eq (hL : 0 < L) (hij : i ≠ j) : ∃ m c : ℕ,
    D.cartan i j = -m ∧ D.serreLength i j = m + 1 ∧ (D.modifiedDatum L hL).serreLength i j = c + 1 ∧
      D.frobeniusOrder L i * c = D.frobeniusOrder L j * m := by
  have h1 := D.toSymmetrizableDatum.frobeniusOrder_mul_modifiedDatum_cartan L hL i j
  simp only [← D.cartan_modifiedDatum, CartanDatum.toSymmetrizableDatum_cartan,
    CartanDatum.toSymmetrizableDatum_frobeniusOrder] at h1
  have hm := D.natCast_toNat_neg_cartan hij
  have hc := (D.modifiedDatum L hL).natCast_toNat_neg_cartan hij
  refine ⟨(-D.cartan i j).toNat, (-(D.modifiedDatum L hL).cartan i j).toNat, by rw [hm, neg_neg],
    D.serreLength_eq_toNat_add_one hij, (D.modifiedDatum L hL).serreLength_eq_toNat_add_one hij, ?_⟩
  zify
  linear_combination (D.frobeniusOrder L i : ℤ) * hc - (D.frobeniusOrder L j : ℤ) * hm - h1

/-- The argument for `Eᵢ`, `Eⱼ` and for `Fᵢ`, `Fⱼ`: `x` and `w` are elements of `U` with divided
powers in `U_A` that satisfy the Serre relation. -/
private theorem sum_one_tmul_frobeniusOrder_eq_zero (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (hij : i ≠ j) {x w : U₀}
    (hx : ∀ r, quantumDividedPower (laurentParameter K₀ ^ D.symmetrizer i) x r ∈ integralForm D K₀)
    (hw : ∀ r, quantumDividedPower (laurentParameter K₀ ^ D.symmetrizer j) w r ∈ integralForm D K₀)
    (h : qCommString (laurentParameter K₀ ^ D.symmetrizer i) (D.cartan i j) x w
      (D.serreLength i j) = 0) :
    ∑ s ∈ range ((D.modifiedDatum L hL).serreLength i j + 1), (-1 : k) ^ s •
      ((1 ⊗ₜ ⟨_, hx (D.frobeniusOrder L i * ((D.modifiedDatum L hL).serreLength i j - s))⟩ :
          IntegralFormBaseChange D k) * 1 ⊗ₜ ⟨_, hw (D.frobeniusOrder L j)⟩ *
        1 ⊗ₜ ⟨_, hx (D.frobeniusOrder L i * s)⟩) = 0 := by
  have hgen : IsGenericQuantumParameter (laurentParameter K₀ ^ D.symmetrizer i) :=
    (isGenericQuantumParameter_laurentParameter _).pow (D.symmetrizer_pos i)
  obtain ⟨m, c, hm, hlen, hlen', hcm⟩ := exists_serreLength_eq (D := D) hL hij
  have hp : IsPrimitiveRoot ((laurentParameter k ^ D.symmetrizer i) ^ 2)
      (D.frobeniusOrder L i) := by
    have h1 := D.toSymmetrizableDatum.isPrimitiveRoot_pow_two_mul_symmetrizer hζ i
    rw [mul_comm, pow_mul] at h1
    simpa using h1
  have h4 : (D.frobeniusOrder L i : ℤ) * c = D.frobeniusOrder L j * m := by exact_mod_cast hcm
  rw [hlen] at h
  rw [hlen']
  refine sum_neg_one_pow_smul_mul_mul_eq_zero_of_isPrimitiveRoot hp (D.frobeniusOrder_pos hL i)
    (x := fun r => (1 ⊗ₜ ⟨_, hx r⟩ : IntegralFormBaseChange D k))
    (one_tmul_dividedPower_mul hgen hx) fun n hn => ?_
  rw [hcm] at hn
  -- The generic relation for `n > ℓⱼ m`.
  have h1 := qCommString_pow_eq_zero h (D.frobeniusOrder L j) (quantumFactorial_ne_zero hgen n) hn
  have h2 := qCommString_smul (laurentParameter K₀ ^ D.symmetrizer i)
    (D.frobeniusOrder L j * D.cartan i j) 1
    (quantumFactorial (laurentParameter K₀ ^ D.symmetrizer j) (D.frobeniusOrder L j))⁻¹ x
    (w ^ D.frobeniusOrder L j) n
  rw [h1, smul_zero, one_smul, ← quantumDividedPower_def] at h2
  have h3 := sum_one_tmul_eq_zero_of_qCommString (k := k) hx (hw _) h2
  rw [← h3]
  refine sum_congr rfl fun s _ => ?_
  congr 3
  rw [h4, hm]
  ring

/-- **The Serre relations of the modified datum** for the elements `Eᵢ^(ℓᵢ)` at a root of unity. -/
theorem sum_specializedDividedE_frobeniusOrder_eq_zero (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (hij : i ≠ j) :
    ∑ s ∈ range ((D.modifiedDatum L hL).serreLength i j + 1), (-1 : k) ^ s •
      (specializedDividedE D k i
          (D.frobeniusOrder L i * ((D.modifiedDatum L hL).serreLength i j - s)) *
        specializedDividedE D k j (D.frobeniusOrder L j) *
        specializedDividedE D k i (D.frobeniusOrder L i * s)) = 0 := by
  simp only [specializedDividedE_def]
  exact sum_one_tmul_frobeniusOrder_eq_zero hL hζ hij _ _
    (by
      rw [← adStringE_def, adStringE_serreLength_eq_zero hij (quantumFactorial_ne_zero
        ((isGenericQuantumParameter_laurentParameter _).pow (D.symmetrizer_pos i)) _)])

/-- **The Serre relations of the modified datum** for the elements `Fᵢ^(ℓᵢ)` at a root of unity. -/
theorem sum_specializedDividedF_frobeniusOrder_eq_zero (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (hij : i ≠ j) :
    ∑ s ∈ range ((D.modifiedDatum L hL).serreLength i j + 1), (-1 : k) ^ s •
      (specializedDividedF D k i
          (D.frobeniusOrder L i * ((D.modifiedDatum L hL).serreLength i j - s)) *
        specializedDividedF D k j (D.frobeniusOrder L j) *
        specializedDividedF D k i (D.frobeniusOrder L i * s)) = 0 := by
  simp only [specializedDividedF_def]
  exact sum_one_tmul_frobeniusOrder_eq_zero hL hζ hij _ _
    (by
      rw [← adStringF_def, ← chevalleyInvolution_adStringE, adStringE_serreLength_eq_zero hij
        (quantumFactorial_ne_zero
          ((isGenericQuantumParameter_laurentParameter _).pow (D.symmetrizer_pos i)) _), map_zero])

end TauCeti.QuantizedEnvelopingAlgebra
