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
      (∏ j ∈ range m, laurentQuantumBinomialAt D i ((j + 1) * n) n) •
        quantumDividedPower (laurentParameter (FractionRing ℤ[T;T⁻¹]) ^ D.symmetrizer i) x
          (m * n) := by
  rw [quantumDividedPower_pow x (quantumFactorial_ne_zero
    (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D _ i) _),
    ← algebraMap_smul (FractionRing ℤ[T;T⁻¹])
      (∏ j ∈ range m, laurentQuantumBinomialAt D i ((j + 1) * n) n), map_prod]
  simp only [algebraMap_laurentQuantumBinomialAt]

omit [DecidableEq ι] in
/-- The coefficient of `(Fᵢ^(n))^m`, as the value at `v^dᵢ` of a product of Gaussian binomials. -/
private theorem prod_laurentQuantumBinomialAt (i : ι) (m n : ℕ) :
    ∏ j ∈ range m, laurentQuantumBinomialAt D i ((j + 1) * n) n =
      laurentEval (genericUnit ℤ ^ D.symmetrizer i)
        (∏ j ∈ range m, laurentQuantumBinomial ((j + 1) * n) n) := by
  have h : (isUnit_T (R := ℤ) (D.symmetrizer i)).unit = genericUnit ℤ ^ D.symmetrizer i :=
    Units.ext (by simp)
  simp only [laurentQuantumBinomialAt_def, h, map_prod]

/-- A power of `Eᵢ^(n)` in `U_R`: `(Eᵢ^(n))^m = (∏_{j < m} [(j + 1) n choose n]) Eᵢ^(m n)`, with
the Gaussian binomials in the parameter `v^dᵢ`. -/
theorem specializedDividedE_pow (i : ι) (m n : ℕ) :
    specializedDividedE D R i n ^ m =
      algebraMap ℤ[T;T⁻¹] R (∏ j ∈ range m, laurentQuantumBinomialAt D i ((j + 1) * n) n) •
        specializedDividedE D R i (m * n) := by
  rw [specializedDividedE_def, specializedDividedE_def, Algebra.TensorProduct.tmul_pow, one_pow,
    algebraMap_smul, ← TensorProduct.tmul_smul]
  refine congrArg _ (Subtype.ext ?_)
  rw [SubmonoidClass.coe_pow, Subalgebra.coe_smul]
  exact quantumDividedPower_pow_laurentParameter D i _ m n

/-- `(Eᵢ^(n))^m = 0` in `U_R` for `m, n ≠ 0`, when `[m]` in the parameter `v^(dᵢ n)` is zero in
`R`. -/
theorem specializedDividedE_pow_eq_zero (i : ι) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ (D.symmetrizer i * n))
      (laurentQuantumInteger m)) = 0) :
    specializedDividedE D R i n ^ m = 0 := by
  rw [specializedDividedE_pow, prod_laurentQuantumBinomialAt,
    algebraMap_laurentEval_prod_laurentQuantumBinomial_eq_zero _ hm hn h, zero_smul]

/-- Let `R` be a commutative ring over `ℤ[v, v⁻¹]` in which `v² = 1`, and let `m ≠ 0` be a natural
number that is zero in `R`, for instance the characteristic of a field. Then `(Eᵢ^(n))^m = 0` in
`U_R` for every `n ≠ 0`. -/
theorem specializedDividedE_pow_eq_zero_of_algebraMap_T_sq_eq_one
    (hq : algebraMap ℤ[T;T⁻¹] R (T 1) ^ 2 = 1) (i : ι) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : (m : R) = 0) : specializedDividedE D R i n ^ m = 0 :=
  specializedDividedE_pow_eq_zero D R i hm hn
    (algebraMap_laurentEval_laurentQuantumInteger_eq_zero hq _ (by rwa [Int.cast_natCast]))

/-- A power of `Fᵢ^(n)` in `U_R`: `(Fᵢ^(n))^m = (∏_{j < m} [(j + 1) n choose n]) Fᵢ^(m n)`, with
the Gaussian binomials in the parameter `v^dᵢ`. -/
theorem specializedDividedF_pow (i : ι) (m n : ℕ) :
    specializedDividedF D R i n ^ m =
      algebraMap ℤ[T;T⁻¹] R (∏ j ∈ range m, laurentQuantumBinomialAt D i ((j + 1) * n) n) •
        specializedDividedF D R i (m * n) := by
  rw [specializedDividedF_def, specializedDividedF_def, Algebra.TensorProduct.tmul_pow, one_pow,
    algebraMap_smul, ← TensorProduct.tmul_smul]
  refine congrArg _ (Subtype.ext ?_)
  rw [SubmonoidClass.coe_pow, Subalgebra.coe_smul]
  exact quantumDividedPower_pow_laurentParameter D i _ m n

/-- `(Fᵢ^(n))^m = 0` in `U_R` for `m, n ≠ 0`, when `[m]` in the parameter `v^(dᵢ n)` is zero in
`R`. -/
theorem specializedDividedF_pow_eq_zero (i : ι) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ (D.symmetrizer i * n))
      (laurentQuantumInteger m)) = 0) :
    specializedDividedF D R i n ^ m = 0 := by
  rw [specializedDividedF_pow, prod_laurentQuantumBinomialAt,
    algebraMap_laurentEval_prod_laurentQuantumBinomial_eq_zero _ hm hn h, zero_smul]

/-- Let `R` be a commutative ring over `ℤ[v, v⁻¹]` in which `v² = 1`, and let `m ≠ 0` be a natural
number that is zero in `R`, for instance the characteristic of a field. Then `(Fᵢ^(n))^m = 0` in
`U_R` for every `n ≠ 0`. -/
theorem specializedDividedF_pow_eq_zero_of_algebraMap_T_sq_eq_one
    (hq : algebraMap ℤ[T;T⁻¹] R (T 1) ^ 2 = 1) (i : ι) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : (m : R) = 0) : specializedDividedF D R i n ^ m = 0 :=
  specializedDividedF_pow_eq_zero D R i hm hn
    (algebraMap_laurentEval_laurentQuantumInteger_eq_zero hq _ (by rwa [Int.cast_natCast]))

end TauCeti.QuantizedEnvelopingAlgebra
