/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Normalization
public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivativeKernel
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
import Mathlib.Algebra.Field.GeomSum

/-!
# Norms of products with powers of a generator

Let `f` be the half algebra of a symmetric braiding `χ`, with the form for which the generators
`θᵢ` have norms `cᵢ`, and let `Rᵢ` be the right skew derivative. For `x` and `y` in `ker Rᵢ`, the
products `x θᵢᵐ` and `y θᵢⁿ` are orthogonal for `m ≠ n`, and for `m = n` their product is `(x, y)`
times a factor that depends only on `i` and `n`. So the decomposition `f = ⨁ (ker Rᵢ) θᵢⁿ` is
orthogonal.

For Lusztig's form of a Cartan datum and divided powers, the factor is `∏ (1 - qᵢ^(-2t))⁻¹`, over
`1 ≤ t ≤ n`. It is congruent to `1` at `q = ∞`, so almost orthonormal bases of `ker Rᵢ` give almost
orthonormal bases of `f`.

## Main results

* `TauCeti.halfPairingWithNorms_mul_pow_mul_pow`: the statement for powers.
* `TauCeti.CartanDatum.lusztigHalfPairing_mul_quantumDividedPower`: the statement for Lusztig's form
  and divided powers.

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
        halfRemoveRight_mul_halfGenerator_pow_succ hy, map_smul, ih]
      by_cases h : m = n
      · subst h
        simp [prod_range_succ]
        ring
      · simp [h]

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
  have h2 : p ^ 2 ≠ 1 := fun h ↦ ht (by rw [pow_mul, h, one_pow])
  have ht' : (p ^ (t + 1)) ^ 2 ≠ 1 := by rwa [← pow_mul, mul_comm]
  rw [geom_sum_eq h2, hq, ← pow_mul, mul_comm 2 (t + 1), pow_mul p (t + 1) 2]
  have h2' := sub_ne_zero.2 h2
  have ht'' := sub_ne_zero.2 ht'
  field_simp

/-- **Norms of products with divided powers.** For `x` and `y` in the kernel of `Rᵢ`, the products
`x θᵢ^(m)` and `y θᵢ^(n)` are orthogonal for Lusztig's form if `m ≠ n`, and for `m = n` their
product is `(x, y)` times `∏ (1 - qᵢ^(-2t))⁻¹`, over `1 ≤ t ≤ n`. -/
theorem lusztigHalfPairing_mul_quantumDividedPower (hq : q ≠ 0) {x y : Half χ hχ}
    (hx : x ∈ halfRemoveRightKer χ hχ i) (hy : y ∈ halfRemoveRightKer χ hχ i) (m n : ℕ) :
    D.lusztigHalfPairing q (x * quantumDividedPower (q ^ D.symmetrizer i) (θ i) m)
        (y * quantumDividedPower (q ^ D.symmetrizer i) (θ i) n) =
      if m = n then (∏ t ∈ range n, (1 - ((q ^ D.symmetrizer i) ^ (2 * (t + 1)))⁻¹)⁻¹) *
        D.lusztigHalfPairing q x y else 0 := by
  have hii : χ i i = (q ^ D.symmetrizer i) ^ 2 := cartanBraiding_self D q i
  rw [lusztigHalfPairing_def, quantumDividedPower_def, quantumDividedPower_def, mul_smul_comm,
    mul_smul_comm, map_smul, map_smul, LinearMap.smul_apply,
    halfPairingWithNorms_mul_pow_mul_pow _ _ _ hx hy]
  split_ifs with h
  · subst h
    simp only [smul_eq_mul, ← mul_assoc]
    congr 1
    rw [quantumFactorial_def, ← prod_inv_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun t _ ↦ ?_
    rw [← norm_mul_sum_div (pow_ne_zero _ hq), hii]
    ring
  · simp

end CartanDatum

end TauCeti
