/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Normalization
public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Kernel
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.Algebra.Field.Basic

/-!
# Norms of products with powers of a generator

Let `f` be the half algebra of a symmetric braiding `χ`, with the form for which the generators
`θᵢ` have norms `cᵢ`, and let `Rᵢ` and `Lᵢ` be the right and left skew derivatives. For `x` and `y`
in `ker Rᵢ`, the products `x θᵢᵐ` and `y θᵢⁿ` are orthogonal for `m ≠ n`, and for `m = n` their
product is `(x, y)` times a factor that depends only on `i` and `n`. The word reversal gives the
same for the products `θᵢᵐ x` and `θᵢⁿ y` with `x` and `y` in `ker Lᵢ`. So the sums `∑ (ker Rᵢ) θᵢⁿ`
and `∑ θᵢⁿ (ker Lᵢ)` are orthogonal.

For Lusztig's form of a Cartan datum and divided powers, the factor is `∏ (1 - qᵢ^(-2t))⁻¹`, over
`1 ≤ t ≤ n`. It is congruent to `1` at `q = ∞`, so almost orthonormal families in `ker Rᵢ` give
almost orthonormal families in `f`.

## Main results

* `TauCeti.halfPairingWithNorms_mul_pow_mul_pow`, `TauCeti.halfPairingWithNorms_pow_mul_pow_mul`:
  the statements for powers.
* `TauCeti.CartanDatum.lusztigHalfPairing_mul_quantumDividedPower`,
  `TauCeti.CartanDatum.lusztigHalfPairing_quantumDividedPower_mul`: the statements for Lusztig's
  form and divided powers.
* `TauCeti.CartanDatum.lusztigHalfPairing_quantumDividedPower`: the products of the divided powers
  of `θᵢ` with each other.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Lemma 1.4.4 and Section 38.2.
-/

public section

open Finset

namespace TauCeti

section Pairing

variable {I R : Type*} [CommRing R] [DecidableEq I] (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i)
  (c : I → R) {i : I}

local notation "θ" => halfGenerator χ hχ

private theorem halfPairingWithNorms_mul_pow_eq_zero {x y : Half χ hχ}
    (hy : y ∈ halfRemoveRightKer χ hχ i) (n : ℕ) :
    halfPairingWithNorms χ hχ c (x * θ i ^ (n + 1)) y = 0 := by
  rw [pow_succ, ← mul_assoc, halfPairingWithNorms_mul_generator_left,
    mem_halfRemoveRightKer.1 hy, map_zero, mul_zero]

/-- For `x` and `y` in the kernel of `Rᵢ`, the products `x θᵢᵐ` and `y θᵢⁿ` are orthogonal for
`m ≠ n`, and for `m = n` their product is `(x, y)` times the norm of `θᵢⁿ`. -/
theorem halfPairingWithNorms_mul_pow_mul_pow {x y : Half χ hχ}
    (hx : x ∈ halfRemoveRightKer χ hχ i) (hy : y ∈ halfRemoveRightKer χ hχ i) (m n : ℕ) :
    halfPairingWithNorms χ hχ c (x * θ i ^ m) (y * θ i ^ n) =
      if m = n then (∏ t ∈ range n, c i * ∑ k ∈ range (t + 1), χ i i ^ k) *
        halfPairingWithNorms χ hχ c x y else 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      rw [(isSymm_halfPairingWithNorms χ hχ c).eq, pow_zero, mul_one,
        halfPairingWithNorms_mul_pow_eq_zero χ hχ c hx, ite_eq_right (by omega)]
  | succ m ih =>
    cases n with
    | zero =>
      rw [pow_zero, mul_one, halfPairingWithNorms_mul_pow_eq_zero χ hχ c hy,
        ite_eq_right (by omega)]
    | succ n =>
      rw [pow_succ (θ i) m, ← mul_assoc, halfPairingWithNorms_mul_generator_left,
        halfRemoveRight_mul_halfGenerator_pow_succ (mem_halfRemoveRightKer.1 hy), map_smul, ih]
      by_cases h : m = n
      · subst h
        simp [prod_range_succ]
        ring
      · simp [h]

/-- For `x` and `y` in the kernel of `Lᵢ`, the products `θᵢᵐ x` and `θᵢⁿ y` are orthogonal for
`m ≠ n`, and for `m = n` their product is `(x, y)` times the norm of `θᵢⁿ`. -/
theorem halfPairingWithNorms_pow_mul_pow_mul {x y : Half χ hχ}
    (hx : x ∈ halfRemoveKer χ hχ i) (hy : y ∈ halfRemoveKer χ hχ i) (m n : ℕ) :
    halfPairingWithNorms χ hχ c (θ i ^ m * x) (θ i ^ n * y) =
      if m = n then (∏ t ∈ range n, c i * ∑ k ∈ range (t + 1), χ i i ^ k) *
        halfPairingWithNorms χ hχ c x y else 0 := by
  have h := halfPairingWithNorms_mul_pow_mul_pow χ hχ c
    (halfReverse_mem_halfRemoveRightKer_iff.2 hx) (halfReverse_mem_halfRemoveRightKer_iff.2 hy) m n
  rw [halfPairingWithNorms_halfReverse] at h
  rw [← h, ← halfPairingWithNorms_halfReverse]
  simp only [halfReverse_mul, halfReverse_pow, halfReverse_generator]

end Pairing

namespace CartanDatum

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K} {i : ι}

local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)

/-- If `p ^ (2 * (t + 1)) = 1`, then both sides are zero. -/
private theorem norm_mul_sum_div {p : K} (h0 : p ≠ 0) (t : ℕ) :
    (1 - (p ^ 2)⁻¹)⁻¹ * (∑ k ∈ range (t + 1), (p ^ 2) ^ k) *
      ((quantumInteger p (t + 1))⁻¹ * (quantumInteger p (t + 1))⁻¹) =
        (1 - (p ^ (2 * (t + 1)))⁻¹)⁻¹ := by
  have hq : quantumInteger p (t + 1) =
      ((p ^ (t + 1)) ^ 2 - 1) / p ^ (t + 1) / ((p ^ 2 - 1) / p) := by
    rw [quantumInteger_def, zpow_neg]
    norm_cast
    congr 1 <;> field_simp
  by_cases ht : p ^ (2 * (t + 1)) = 1
  · simp [hq, ht, ← pow_mul, mul_comm (t + 1) 2]
  have h2' : p ^ 2 - 1 ≠ 0 := fun h => ht (by rw [pow_mul, sub_eq_zero.1 h, one_pow])
  have h2 : p - p⁻¹ ≠ 0 := (sub_inv_eq_zero_iff h0).not.2 (sub_ne_zero.1 h2')
  have ht' : (p ^ (t + 1)) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (by rwa [← pow_mul, mul_comm])
  simp_rw [← pow_mul]
  rw [sum_range_pow_two_mul_eq_pow_mul_quantumInteger h2, hq, mul_comm 2 (t + 1),
    pow_mul p (t + 1) 2]
  field_simp
  ring

/-- **Norms of products with divided powers.** For `x` and `y` in the kernel of `Rᵢ`, the products
`x θᵢ^(m)` and `y θᵢ^(n)` are orthogonal for Lusztig's form if `m ≠ n`, and for `m = n` their
product is `(x, y)` times `∏ (1 - qᵢ^(-2t))⁻¹`, over `1 ≤ t ≤ n`. -/
theorem lusztigHalfPairing_mul_quantumDividedPower (hq : q ≠ 0) {x y : Half χ hχ}
    (hx : x ∈ halfRemoveRightKer χ hχ i) (hy : y ∈ halfRemoveRightKer χ hχ i) (m n : ℕ) :
    D.lusztigHalfPairing q (x * quantumDividedPower (q ^ D.symmetrizer i) (θ i) m)
        (y * quantumDividedPower (q ^ D.symmetrizer i) (θ i) n) =
      if m = n then (∏ t ∈ range n, (1 - ((q ^ D.symmetrizer i) ^ (2 * (t + 1)))⁻¹)⁻¹) *
        D.lusztigHalfPairing q x y else 0 := by
  rw [lusztigHalfPairing_def, quantumDividedPower_def, quantumDividedPower_def, mul_smul_comm,
    mul_smul_comm, map_smul, map_smul, LinearMap.smul_apply,
    halfPairingWithNorms_mul_pow_mul_pow _ _ _ hx hy]
  split_ifs with h
  · subst h
    simp only [smul_eq_mul, ← mul_assoc]
    congr 1
    rw [quantumFactorial_def, ← prod_inv_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun t _ ↦ ?_
    rw [← norm_mul_sum_div (pow_ne_zero _ hq), cartanBraiding_self D q i]
    ring
  · simp

/-- For `x` and `y` in the kernel of `Lᵢ`, the products `θᵢ^(m) x` and `θᵢ^(n) y` are orthogonal for
Lusztig's form if `m ≠ n`, and for `m = n` their product is `(x, y)` times `∏ (1 - qᵢ^(-2t))⁻¹`,
over `1 ≤ t ≤ n`. -/
theorem lusztigHalfPairing_quantumDividedPower_mul (hq : q ≠ 0) {x y : Half χ hχ}
    (hx : x ∈ halfRemoveKer χ hχ i) (hy : y ∈ halfRemoveKer χ hχ i) (m n : ℕ) :
    D.lusztigHalfPairing q (quantumDividedPower (q ^ D.symmetrizer i) (θ i) m * x)
        (quantumDividedPower (q ^ D.symmetrizer i) (θ i) n * y) =
      if m = n then (∏ t ∈ range n, (1 - ((q ^ D.symmetrizer i) ^ (2 * (t + 1)))⁻¹)⁻¹) *
        D.lusztigHalfPairing q x y else 0 := by
  have h := D.lusztigHalfPairing_mul_quantumDividedPower hq
    (halfReverse_mem_halfRemoveRightKer_iff.2 hx) (halfReverse_mem_halfRemoveRightKer_iff.2 hy) m n
  rw [lusztigHalfPairing_halfReverse] at h
  rw [← h, ← lusztigHalfPairing_halfReverse]
  simp only [halfReverse_mul, halfReverse_quantumDividedPower, halfReverse_generator]

/-- The divided powers of `θᵢ` are orthogonal for Lusztig's form, and the norm of `θᵢ^(n)` is
`∏ (1 - qᵢ^(-2t))⁻¹`, over `1 ≤ t ≤ n`. -/
@[simp]
theorem lusztigHalfPairing_quantumDividedPower (hq : q ≠ 0) (i : ι) (m n : ℕ) :
    D.lusztigHalfPairing q (quantumDividedPower (q ^ D.symmetrizer i) (θ i) m)
        (quantumDividedPower (q ^ D.symmetrizer i) (θ i) n) =
      if m = n then ∏ t ∈ range n, (1 - ((q ^ D.symmetrizer i) ^ (2 * (t + 1)))⁻¹)⁻¹ else 0 := by
  simpa [lusztigHalfPairing_def] using
    D.lusztigHalfPairing_mul_quantumDividedPower hq (one_mem (halfRemoveRightKer χ hχ i))
      (one_mem _) m n

end CartanDatum

end TauCeti
