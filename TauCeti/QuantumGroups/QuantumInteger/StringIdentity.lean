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

/-- The products `(Q^(-n); Q)_k` at `Q = q²`, with the power of `q` written without `k(k-1)/2`. -/
private theorem qPochhammer_sq_inv_pow (hq : IsGenericQuantumParameter q) {n k : ℕ} (h : k ≤ n) :
    qPochhammer ((q ^ 2) ^ n)⁻¹ (q ^ 2) k = (-1) ^ k * q ^ (k * k) * qPochhammer (q ^ 2) (q ^ 2) n /
      (q ^ (2 * k * n + k) * qPochhammer (q ^ 2) (q ^ 2) (n - k)) := by
  have h0 := hq.ne_zero
  have hP := qPochhammer_sq_self_ne_zero hq (n - k)
  have he : q ^ (k * k) = (q ^ 2) ^ (k * (k - 1) / 2) * q ^ k := by
    rw [← pow_mul, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd, ← pow_add]
    cases k <;> simp [Nat.mul_add_one]
  rw [qPochhammer_inv_pow_eq_div (pow_ne_zero 2 h0) h hP, he]
  field_simp
  ring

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
  -- Write every factor as a quotient of products `(Q; Q)_n`.
  simp only [identityTerm,
    quantumBinomial_eq_qPochhammer_div (Nat.le_add_left j c) (hP _) (hP _),
    quantumBinomial_eq_qPochhammer_div (show c + 1 + j ≤ j + s + c + 1 + j by omega) (hP _) (hP _),
    quantumBinomial_eq_qPochhammer_div (show c + 1 + j ≤ c + 1 + (j + s) by omega) (hP _) (hP _),
    gaussianBinomial_eq_qPochhammer_div (Nat.le_add_right j s) (hP _) (hP _),
    qPochhammer_pow_succ_eq_div (hP c), qPochhammer_pow_succ_eq_div (hP (j + s + c + 1)),
    qPochhammer_pow_succ_eq_div (hP (c + j + 1)), qPochhammer_sq_inv_pow hq (le_refl (j + s)),
    qPochhammer_sq_inv_pow hq (show s ≤ j + s + c + 1 by omega)]
  -- Bring the indices to a normal form.
  simp only [Nat.sub_self, qPochhammer_zero, Nat.add_sub_cancel, Nat.add_sub_cancel_left, inv_pow,
    show c + 1 + (j + s) = j + s + c + 1 by omega, show c + j + 1 = c + 1 + j by omega,
    show c + 1 + j + s = j + s + c + 1 by omega, show j + s + c + 1 - s = c + 1 + j by omega,
    show j + s + c + 1 - (c + 1 + j) = s by omega,
    show j + s + c + 1 + j - (c + 1 + j) = j + s by omega]
  -- `ring` does not know that `(-1) ^ j * (-1) ^ j = 1`, so treat the two signs separately.
  rcases neg_one_pow_eq_or K j with hj | hj <;> simp only [pow_add (-1 : K), hj] <;>
    field_simp [hP] <;> ring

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
