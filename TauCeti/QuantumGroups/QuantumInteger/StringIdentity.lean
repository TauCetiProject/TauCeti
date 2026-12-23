/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Binomial

import TauCeti.Algebra.Ring.QPochhammer.Basic
import TauCeti.Algebra.Ring.QPochhammer.Saalschutz
import TauCeti.QuantumGroups.QuantumInteger.Gaussian
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

/-!
# An alternating sum of products of three Gaussian binomials

For `q ≠ 0` in a field and natural numbers `c`, `m`,
`∑ (j ≤ m), (-1)^j [c + j choose j] [m + c + 1 + j choose c + 1 + j] [c + 1 + m choose c + 1 + j]`
is equal to `1`. This is the scalar identity behind Kashiwara's formula expressing a vector `u` of
negative weight at `i` through the vectors `Fᵢ^(k) Eᵢ^(k) u`, evaluated on one term `Fᵢ^(n) w` of
the string decomposition of `u`.

For generic `q` it is the case `(a, b, c) = (Q^(c+1), Q^(m+c+2), Q^(-m-c-1))` with base `Q = q²` of
the terminating q-Pfaff–Saalschütz identity
`TauCeti.sum_gaussianBinomial_mul_qPochhammer_saalschutz`, divided by its right side. The identity
for every `q ≠ 0`, including roots of unity and `±1`, is the specialization of the one in
`ℤ[v, v⁻¹]`, which is checked in the fraction field.

## Main results

* `TauCeti.sum_neg_one_pow_mul_quantumBinomial_mul_mul_eq_one`: the identity.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455--485,
  Section 4.1.
-/

public section

namespace TauCeti

open Finset LaurentPolynomial

variable {K : Type*} [Field K] {q : K}

/-- `(q²; q²)_n ≠ 0` for generic `q`. -/
private theorem qPochhammer_sq_self_ne_zero (hq : IsGenericQuantumParameter q) (n : ℕ) :
    qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := by
  rw [Ne, qPochhammer_eq_zero_iff]
  rintro ⟨i, -, hi⟩
  exact hq.pow_ne_one (n := 2 * (i + 1)) (by omega) (by rw [pow_mul, pow_succ', hi])

/-- The summand of the identity. -/
private noncomputable def identityTerm (q : K) (c m j : ℕ) : K :=
  (-1) ^ j * quantumBinomial q (c + j) j * quantumBinomial q (m + c + 1 + j) (c + 1 + j) *
    quantumBinomial q (c + 1 + m) (c + 1 + j)

/-- The summand of the identity, multiplied by the right side of the q-Pfaff–Saalschütz identity at
`(a, b, c) = (Q^(c+1), Q^(m+c+2), Q^(-m-c-1))` and base `Q = q²`, is the summand of the latter.
Here `m = j + s`. -/
private theorem identityTerm_mul (hq : IsGenericQuantumParameter q) (c j s : ℕ) :
    identityTerm q c (j + s) j * (qPochhammer ((q ^ 2) ^ (j + s))⁻¹ (q ^ 2) (j + s) *
        qPochhammer (q ^ 2) (q ^ 2) (j + s)) =
      gaussianBinomial (q ^ 2) (j + s) j * qPochhammer ((q ^ 2) ^ (c + 1)) (q ^ 2) j *
        qPochhammer ((q ^ 2) ^ (j + s + c + 2)) (q ^ 2) j *
        ((q ^ 2) ^ (j + s + c + 1))⁻¹ ^ j *
        qPochhammer ((q ^ 2) ^ (j + s + c + 1))⁻¹ (q ^ 2) s *
        qPochhammer ((q ^ 2) ^ (c + j + 2)) (q ^ 2) s := by
  have h0 := hq.ne_zero
  have hP := qPochhammer_sq_self_ne_zero hq
  have hadd (r n : ℕ) : qPochhammer ((q ^ 2) ^ (r + 1)) (q ^ 2) n =
      qPochhammer (q ^ 2) (q ^ 2) (r + n) / qPochhammer (q ^ 2) (q ^ 2) r := by
    rw [eq_div_iff (hP r), qPochhammer_add, pow_succ', mul_comm]
  have hinv (r n : ℕ) : qPochhammer ((q ^ 2) ^ (r + n))⁻¹ (q ^ 2) n =
      (-1) ^ n * q ^ (n * n) * qPochhammer (q ^ 2) (q ^ 2) (r + n) /
        (q ^ (2 * n * (r + n) + n) * qPochhammer (q ^ 2) (q ^ 2) r) := by
    have h := qPochhammer_inv_pow_mul_pow_mul_qPochhammer_self
      (Units.mk0 (q ^ 2) (pow_ne_zero 2 h0)) r n
    have he : (q ^ 2) ^ (n * (n - 1) / 2) * q ^ n = q ^ (n * n) := by
      rw [← pow_mul, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd, ← pow_add]
      cases n <;> simp [Nat.mul_add_one]
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow] at h
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ h0) (hP r)), ← he]
    linear_combination q ^ n * h
  have hgauss (r n : ℕ) : gaussianBinomial (q ^ 2) (r + n) r = qPochhammer (q ^ 2) (q ^ 2) (r + n) /
      (qPochhammer (q ^ 2) (q ^ 2) r * qPochhammer (q ^ 2) (q ^ 2) n) := by
    have h := gaussianBinomial_mul_qPochhammer_mul_qPochhammer (q ^ 2) (Nat.le_add_right r n)
    rw [Nat.add_sub_cancel_left] at h
    rw [eq_div_iff (mul_ne_zero (hP r) (hP n)), ← mul_assoc, h]
  have hbinom (r n : ℕ) : quantumBinomial q (r + n) r = qPochhammer (q ^ 2) (q ^ 2) (r + n) /
      (q ^ (r * n) * (qPochhammer (q ^ 2) (q ^ 2) r * qPochhammer (q ^ 2) (q ^ 2) n)) := by
    have h := gaussianBinomial_sq h0 (r + n) r
    rw [Nat.add_sub_cancel_left, hgauss] at h
    rw [mul_comm (q ^ _), ← div_div, h, mul_div_cancel_left₀ _ (pow_ne_zero _ h0)]
  have hsign : ((-1 : K) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  have e₁ := hinv 0 (j + s)
  have e₂ := hinv (c + 1 + j) s
  have e₃ := hbinom j c
  have e₄ := hbinom (c + 1 + j) (j + s)
  have e₅ := hbinom (c + 1 + j) s
  have e₆ := hadd (c + 1 + j) s
  have e₇ := hadd (j + s + c + 1) j
  have i₁ : c + 1 + j + (j + s) = j + s + c + 1 + j := by omega
  have i₂ : c + 1 + j + s = j + s + c + 1 := by omega
  have i₃ : c + 1 + (j + s) = j + s + c + 1 := by omega
  have i₄ : c + 1 + j + 1 = c + j + 2 := by omega
  have i₅ : ((q ^ 2) ^ (j + s + c + 1))⁻¹ ^ j = (q ^ (2 * (j + s + c + 1) * j))⁻¹ := by
    rw [inv_pow, ← pow_mul, ← pow_mul, mul_assoc]
  rw [zero_add, qPochhammer_zero, mul_one] at e₁
  rw [i₂] at e₂ e₅ e₆
  rw [i₁] at e₄
  rw [i₄] at e₆
  rw [identityTerm, i₃, e₆, add_comm c j, e₁, e₃, e₄, e₅, hgauss j s,
    hadd c j, e₇, e₂, pow_add (-1 : K) j s, add_comm c j, i₅]
  generalize (-1 : K) ^ j = ε at hsign ⊢
  rcases mul_self_eq_one_iff.mp hsign with rfl | rfl <;> field_simp <;> ring

private theorem sum_identityTerm (hq : IsGenericQuantumParameter q) (c m : ℕ) :
    ∑ j ∈ range (m + 1), identityTerm q c m j = 1 := by
  have h0 := hq.ne_zero
  have hne (i : ℕ) (hi : 0 < i) : (q ^ 2) ^ i ≠ 1 := by
    rw [← pow_mul]
    exact hq.pow_ne_one (by omega)
  have hR : qPochhammer ((q ^ 2) ^ m)⁻¹ (q ^ 2) m * qPochhammer (q ^ 2) (q ^ 2) m ≠ 0 := by
    refine mul_ne_zero ?_ (qPochhammer_sq_self_ne_zero hq m)
    rw [Ne, qPochhammer_eq_zero_iff]
    rintro ⟨i, hi, h⟩
    refine hne (m - i) (by omega) ?_
    rw [inv_mul_eq_one₀ (pow_ne_zero _ (pow_ne_zero _ h0))] at h
    rw [pow_sub₀ _ (pow_ne_zero _ h0) hi.le, h,
      mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ h0))]
  have h := sum_gaussianBinomial_mul_qPochhammer_saalschutz ((q ^ 2) ^ (c + 1))
    ((q ^ 2) ^ (m + c + 2)) ((q ^ 2) ^ (m + c + 1))⁻¹ (q ^ 2) m
  have ha : (q ^ 2) ^ (c + 1) * ((q ^ 2) ^ (m + c + 1))⁻¹ = ((q ^ 2) ^ m)⁻¹ := by
    rw [add_assoc m, pow_add _ m]
    field_simp
  have hb : (q ^ 2) ^ (m + c + 2) * ((q ^ 2) ^ (m + c + 1))⁻¹ = q ^ 2 := by
    rw [pow_succ _ (m + c + 1)]
    field_simp
  have hab (j : ℕ) : (q ^ 2) ^ (c + 1) * (q ^ 2) ^ (m + c + 2) * ((q ^ 2) ^ (m + c + 1))⁻¹ *
      (q ^ 2) ^ j = (q ^ 2) ^ (c + j + 2) := by
    rw [mul_assoc _ ((q ^ 2) ^ (m + c + 2)), hb]
    ring
  simp only [ha, hb, hab] at h
  refine mul_right_cancel₀ hR ?_
  rw [one_mul, sum_mul]
  refine (sum_congr rfl fun j hj => ?_).trans h
  have key := identityTerm_mul hq c j (m - j)
  rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hj))] at key

/-- For `q ≠ 0`,
`∑ (j ≤ m), (-1)^j [c + j choose j] [m + c + 1 + j choose c + 1 + j] [c + 1 + m choose c + 1 + j]`
is `1`. There is no genericity assumption on `q`. -/
theorem sum_neg_one_pow_mul_quantumBinomial_mul_mul_eq_one (hq : q ≠ 0) (c m : ℕ) :
    ∑ j ∈ range (m + 1), (-1) ^ j * quantumBinomial q (c + j) j *
      quantumBinomial q (m + c + 1 + j) (c + 1 + j) *
        quantumBinomial q (c + 1 + m) (c + 1 + j) = 1 := by
  have h : ∑ j ∈ range (m + 1), (-1) ^ j * laurentQuantumBinomial (c + j) j *
      laurentQuantumBinomial (m + c + 1 + j) (c + 1 + j) *
        laurentQuantumBinomial (c + 1 + m) (c + 1 + j) = 1 := by
    apply FaithfulSMul.algebraMap_injective ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
    simpa [algebraMap_laurentQuantumBinomial, identityTerm] using
      sum_identityTerm (isGenericQuantumParameter_laurentParameter (FractionRing ℤ[T;T⁻¹])) c m
  simpa using congrArg (laurentEval (Units.mk0 q hq)) h

end TauCeti
