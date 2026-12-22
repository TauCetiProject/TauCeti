/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Specialization

/-!
# Powers of divided powers in the specialized integral form

Let `U_R = R ⊗_A U_A` be the specialization of Lusztig's integral form over a commutative ring `R`
over `A = ℤ[v, v⁻¹]`. This file computes the powers of the divided powers `Eᵢ^(n)` and `Fᵢ^(n)` in
`U_R`, for instance

`(Fᵢ^(n))^m = (∏_{j < m} [(j + 1) n choose n]) Fᵢ^(m n)`,

with Gaussian binomials in the parameter `v^dᵢ`. The factor for `j = m - 1` is a multiple of `[m]`
in the parameter `v^(dᵢ n)`. So `(Fᵢ^(n))^m = 0` if this quantum integer is zero in `R`, and `m` and
`n` are not zero.

In particular, if `v` is `1` or `-1` in `R` and `R` is a field of characteristic `p > 0`, then
`(Fᵢ^(n))^p = 0` for all `n ≠ 0`. So over such a field every `Fᵢ^(n)` with `n ≠ 0` is nilpotent on
every `U_R`-module, and to ask this for each `n` separately is no condition on a module.

## Main results

* `specializedDividedE_pow`, `specializedDividedF_pow`: the powers of the divided powers.
* `specializedDividedE_pow_eq_zero`, `specializedDividedF_pow_eq_zero`: the vanishing for a zero of
  a quantum integer.
* `specializedDividedE_pow_eq_zero_of_algebraMap_T_sq_eq_one`,
  `specializedDividedF_pow_eq_zero_of_algebraMap_T_sq_eq_one`: the vanishing at `v² = 1`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open Finset LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- The power of a divided power over the field of fractions of `ℤ[v, v⁻¹]`, with an integral
coefficient. -/
private theorem quantumDividedPower_pow_laurentParameter (i : ι)
    (x : QuantizedEnvelopingAlgebra D (laurentParameter (FractionRing ℤ[T;T⁻¹]))) (m n : ℕ) :
    quantumDividedPower (laurentParameter (FractionRing ℤ[T;T⁻¹]) ^ D.symmetrizer i) x n ^ m =
      laurentEval (genericUnit ℤ ^ D.symmetrizer i)
        (∏ j ∈ range m, laurentQuantumBinomial ((j + 1) * n) n) •
          quantumDividedPower (laurentParameter (FractionRing ℤ[T;T⁻¹]) ^ D.symmetrizer i) x
            (m * n) := by
  rw [quantumDividedPower_pow x (quantumFactorial_ne_zero
    ((isGenericQuantumParameter_laurentParameter _).pow (D.symmetrizer_pos i)) _),
    ← algebraMap_smul (FractionRing ℤ[T;T⁻¹]) (laurentEval (genericUnit ℤ ^ D.symmetrizer i) _),
    algebraMap_laurentEval_genericUnit_pow, map_prod]
  simp [laurentEval_laurentQuantumBinomial]

variable {R} in
private theorem algebraMap_laurentEval_prod_eq_zero (d : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ (d * n))
      (laurentQuantumInteger m)) = 0) :
    algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d)
      (∏ j ∈ range m, laurentQuantumBinomial ((j + 1) * n) n)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h' : algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d)
      (laurentEval (genericUnit ℤ ^ n) (laurentQuantumInteger (m + 1 : ℕ)))) = 0 := by
    refine (congrArg _ (laurentEval_laurentEval_genericUnit_pow (genericUnit ℤ ^ d) n _)).trans ?_
    rw [← pow_mul]
    exact h
  rw [Nat.succ_eq_add_one, prod_range_succ, laurentQuantumBinomial_mul_left _ hn, map_mul, map_mul,
    map_mul, map_mul, h', zero_mul, mul_zero]

variable {R} in
/-- If `v² = 1` in `R`, then the quantum integer `[m]` in any parameter `v^d` is a unit times `m`,
so it is zero in `R` if `m` is. -/
private theorem algebraMap_laurentEval_laurentQuantumInteger_eq_zero
    (hq : algebraMap ℤ[T;T⁻¹] R (T 1) ^ 2 = 1) (d : ℕ) {m : ℕ} (hm : (m : R) = 0) :
    algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d) (laurentQuantumInteger m)) = 0 := by
  have hu : Units.map ((algebraMap ℤ[T;T⁻¹] R).toIntAlgHom : ℤ[T;T⁻¹] →* R)
      (genericUnit ℤ) ^ 2 = 1 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact (congrArg (fun a => algebraMap ℤ[T;T⁻¹] R a ^ 2) (genericUnit_val ℤ)).trans hq
  refine (DFunLike.congr_fun (comp_laurentEval (R := ℤ) (algebraMap ℤ[T;T⁻¹] R).toIntAlgHom
    (genericUnit ℤ ^ d)) (laurentQuantumInteger m)).trans ?_
  rw [map_pow, laurentQuantumInteger_natCast_eq_sum, map_sum]
  generalize Units.map ((algebraMap ℤ[T;T⁻¹] R).toIntAlgHom : ℤ[T;T⁻¹] →* R) (genericUnit ℤ) = u
    at hu ⊢
  have hd : (u ^ d) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]
  have hj (j : ℕ) : laurentEval (R := ℤ) (u ^ d) (T (2 * (j : ℤ) + 1 - m)) =
      (((u ^ d) ^ (1 - m : ℤ) : Rˣ) : R) := by
    rw [laurentEval_T, add_sub_assoc, zpow_add, zpow_mul, zpow_ofNat, hd, one_zpow, one_mul]
  rw [sum_congr rfl fun j _ => hj j, sum_const, card_range, nsmul_eq_mul, hm, zero_mul]

/-- A power of `Eᵢ^(n)` in `U_R`: `(Eᵢ^(n))^m = (∏_{j < m} [(j + 1) n choose n]) Eᵢ^(m n)`, with
the Gaussian binomials in the parameter `v^dᵢ`. -/
theorem specializedDividedE_pow (i : ι) (m n : ℕ) :
    specializedDividedE D R i n ^ m =
      algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ D.symmetrizer i)
        (∏ j ∈ range m, laurentQuantumBinomial ((j + 1) * n) n)) •
          specializedDividedE D R i (m * n) := by
  rw [specializedDividedE_def, specializedDividedE_def, Algebra.TensorProduct.tmul_pow, one_pow,
    algebraMap_smul, ← TensorProduct.tmul_smul]
  exact congrArg _ (Subtype.ext (quantumDividedPower_pow_laurentParameter D i _ m n))

/-- `(Eᵢ^(n))^m = 0` in `U_R` for `m, n ≠ 0`, when `[m]` in the parameter `v^(dᵢ n)` is zero in
`R`. -/
theorem specializedDividedE_pow_eq_zero (i : ι) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ (D.symmetrizer i * n))
      (laurentQuantumInteger m)) = 0) :
    specializedDividedE D R i n ^ m = 0 := by
  rw [specializedDividedE_pow, algebraMap_laurentEval_prod_eq_zero _ hm hn h, zero_smul]

/-- Let `R` be a commutative ring over `ℤ[v, v⁻¹]` in which `v² = 1`, and let `m ≠ 0` be a natural
number that is zero in `R`, for instance the characteristic of a field. Then `(Eᵢ^(n))^m = 0` in
`U_R` for every `n ≠ 0`. -/
theorem specializedDividedE_pow_eq_zero_of_algebraMap_T_sq_eq_one
    (hq : algebraMap ℤ[T;T⁻¹] R (T 1) ^ 2 = 1) (i : ι) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : (m : R) = 0) : specializedDividedE D R i n ^ m = 0 :=
  specializedDividedE_pow_eq_zero D R i hm hn
    (algebraMap_laurentEval_laurentQuantumInteger_eq_zero hq _ h)

/-- A power of `Fᵢ^(n)` in `U_R`: `(Fᵢ^(n))^m = (∏_{j < m} [(j + 1) n choose n]) Fᵢ^(m n)`, with
the Gaussian binomials in the parameter `v^dᵢ`. -/
theorem specializedDividedF_pow (i : ι) (m n : ℕ) :
    specializedDividedF D R i n ^ m =
      algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ D.symmetrizer i)
        (∏ j ∈ range m, laurentQuantumBinomial ((j + 1) * n) n)) •
          specializedDividedF D R i (m * n) := by
  rw [specializedDividedF_def, specializedDividedF_def, Algebra.TensorProduct.tmul_pow, one_pow,
    algebraMap_smul, ← TensorProduct.tmul_smul]
  exact congrArg _ (Subtype.ext (quantumDividedPower_pow_laurentParameter D i _ m n))

/-- `(Fᵢ^(n))^m = 0` in `U_R` for `m, n ≠ 0`, when `[m]` in the parameter `v^(dᵢ n)` is zero in
`R`. -/
theorem specializedDividedF_pow_eq_zero (i : ι) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ (D.symmetrizer i * n))
      (laurentQuantumInteger m)) = 0) :
    specializedDividedF D R i n ^ m = 0 := by
  rw [specializedDividedF_pow, algebraMap_laurentEval_prod_eq_zero _ hm hn h, zero_smul]

/-- Let `R` be a commutative ring over `ℤ[v, v⁻¹]` in which `v² = 1`, and let `m ≠ 0` be a natural
number that is zero in `R`, for instance the characteristic of a field. Then `(Fᵢ^(n))^m = 0` in
`U_R` for every `n ≠ 0`. -/
theorem specializedDividedF_pow_eq_zero_of_algebraMap_T_sq_eq_one
    (hq : algebraMap ℤ[T;T⁻¹] R (T 1) ^ 2 = 1) (i : ι) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : (m : R) = 0) : specializedDividedF D R i n ^ m = 0 :=
  specializedDividedF_pow_eq_zero D R i hm hn
    (algebraMap_laurentEval_laurentQuantumInteger_eq_zero hq _ h)

end TauCeti.QuantizedEnvelopingAlgebra
