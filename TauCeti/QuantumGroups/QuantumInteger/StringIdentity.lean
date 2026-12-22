/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Binomial

import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# An alternating sum of products of three Gaussian binomials

For `q ≠ 0` in a field and natural numbers `c`, `m`,
`∑ (j ≤ m), (-1)^j [c + j choose j] [m + c + 1 + j choose c + 1 + j] [c + 1 + m choose c + 1 + j]`
is equal to `1`. This is the scalar identity behind Kashiwara's formula expressing a vector `u` of
negative weight at `i` through the vectors `Fᵢ^(k) Eᵢ^(k) u`, evaluated on one term `Fᵢ^(n) w` of
the string decomposition of `u`.

For generic `q` the sums for `m + 1` and `m` differ by a multiple of an alternating sum that
telescopes. The identity for every `q ≠ 0`, including roots of unity and `±1`, is the
specialization of the one in `ℤ[v, v⁻¹]`, which is checked in the fraction field.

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

/-- `[j][a + j] + [y + a + j][y - j] = [y + a][y]`. -/
private theorem quantumInteger_mul_add_mul (hq : IsGenericQuantumParameter q) (a j y : ℤ) :
    quantumInteger q j * quantumInteger q (a + j) +
        quantumInteger q (y + a + j) * quantumInteger q (y - j) =
      quantumInteger q (y + a) * quantumInteger q y := by
  have h0 := hq.ne_zero
  simp only [quantumInteger_def, div_mul_div_comm, ← add_div]
  congr 1
  simp only [neg_add, sub_eq_add_neg, neg_neg, zpow_add₀ h0, zpow_neg]
  field_simp
  ring

/-- The summand of the telescoping sum. -/
private noncomputable def stringTerm (q : K) (c m j : ℕ) : K :=
  (-1) ^ j * quantumFactorial q (m + c + 1 + j) * (quantumFactorial q (c + 1 + j))⁻¹ *
    quantumBinomial q (m + 1) j

/-- The alternating sum by which the identities for `m + 1` and `m` differ vanishes. -/
private theorem sum_stringTerm_eq_zero (hq : IsGenericQuantumParameter q) (c m : ℕ) :
    ∑ j ∈ range (m + 2), stringTerm q c m j = 0 := by
  have hc : quantumInteger q (((m + 1 : ℕ) : ℤ) + (c + 1 : ℕ)) *
      quantumInteger q ((m + 1 : ℕ) : ℤ) ≠ 0 :=
    mul_ne_zero (quantumInteger_ne_zero hq (by omega)) (quantumInteger_ne_zero hq (by omega))
  refine (mul_eq_zero.mp ?_).resolve_right hc
  let G : ℕ → K := fun j => stringTerm q c m j *
    (quantumInteger q j * quantumInteger q ((c + 1 : ℕ) + j))
  have hG : ∀ j ∈ range (m + 2), stringTerm q c m j *
      (quantumInteger q (((m + 1 : ℕ) : ℤ) + (c + 1 : ℕ)) * quantumInteger q ((m + 1 : ℕ) : ℤ)) =
        G j - G (j + 1) := by
    intro j hj
    have hj' : j ≤ m + 1 := by have := mem_range.mp hj; omega
    have h1 := quantumInteger_ne_zero hq (r := ((c + 1 + j : ℕ) : ℤ) + 1) (by omega)
    have h2 := quantumFactorial_ne_zero hq (c + 1 + j)
    have hb : quantumBinomial q (m + 1) (j + 1) * quantumInteger q ((j : ℤ) + 1) =
        quantumBinomial q (m + 1) j * quantumInteger q (((m + 1 : ℕ) : ℤ) - j) := by
      rcases hj'.eq_or_lt with rfl | hlt
      · simp [quantumBinomial_eq_zero_of_lt]
      · obtain ⟨s, rfl⟩ : ∃ s, m = j + s := ⟨m - j, by omega⟩
        rw [quantumBinomial_eq_div (quantumFactorial_ne_zero hq _) (by omega),
          quantumBinomial_eq_div (quantumFactorial_ne_zero hq _) hj',
          show j + s + 1 - (j + 1) = s by omega, show j + s + 1 - j = s + 1 by omega,
          show ((j + s + 1 : ℕ) : ℤ) - j = (s : ℤ) + 1 by push_cast; ring,
          quantumFactorial_succ q j, quantumFactorial_succ q s]
        have := quantumFactorial_ne_zero hq j
        have := quantumFactorial_ne_zero hq s
        have := quantumInteger_ne_zero hq (r := (j : ℤ) + 1) (by omega)
        have := quantumInteger_ne_zero hq (r := (s : ℤ) + 1) (by omega)
        field_simp
    have key := quantumInteger_mul_add_mul hq (c + 1 : ℕ) j (m + 1 : ℕ)
    have hs : stringTerm q c m (j + 1) *
        (quantumInteger q ((j : ℤ) + 1) * quantumInteger q (((c + 1 + j : ℕ) : ℤ) + 1)) =
        -(stringTerm q c m j * (quantumInteger q (((m + 1 : ℕ) : ℤ) + (c + 1 : ℕ) + j) *
          quantumInteger q (((m + 1 : ℕ) : ℤ) - j))) := by
      have e1 : ((m + 1 : ℕ) : ℤ) + (c + 1 : ℕ) + j = ((m + c + 1 + j : ℕ) : ℤ) + 1 := by
        push_cast; ring
      simp only [stringTerm]
      rw [← add_assoc, ← add_assoc, quantumFactorial_succ, quantumFactorial_succ, e1, pow_succ]
      field_simp
      linear_combination -quantumInteger q (((m + c + 1 + j : ℕ) : ℤ) + 1) * hb
    have e2 : ((c + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) = ((c + 1 + j : ℕ) : ℤ) + 1 := by
      push_cast; ring
    simp only [G]
    rw [e2, Nat.cast_succ j, hs, ← key]
    ring
  rw [sum_mul, sum_congr rfl hG, sum_range_sub']
  simp [G, stringTerm, quantumBinomial_eq_zero_of_lt]

/-- The summand of the identity. -/
private noncomputable def identityTerm (q : K) (c m j : ℕ) : K :=
  (-1) ^ j * quantumBinomial q (c + j) j * quantumBinomial q (m + c + 1 + j) (c + 1 + j) *
    quantumBinomial q (c + 1 + m) (c + 1 + j)

/-- `[m + c + j + 2][c + m + 2] - [m + 1 - j][m + 1] = [2m + c + 3][c + j + 1]`. -/
private theorem quantumInteger_mul_add_mul_succ (hq : IsGenericQuantumParameter q)
    (c m j : ℕ) :
    quantumInteger q (((m + c + 1 + j : ℕ) : ℤ) + 1) *
          quantumInteger q (((c + 1 + m : ℕ) : ℤ) + 1) -
        quantumInteger q ((m : ℤ) + 1 - j) * quantumInteger q ((m : ℤ) + 1) =
      quantumInteger q ((m + 1 : ℕ) + (m + 1 : ℕ) + (c + 1 : ℕ)) *
        quantumInteger q (((c + j : ℕ) : ℤ) + 1) := by
  have h0 := hq.ne_zero
  push_cast
  simp only [quantumInteger_def, div_mul_div_comm, ← sub_div]
  congr 1
  simp only [neg_add, sub_eq_add_neg, neg_neg, zpow_add₀ h0, zpow_neg]
  field_simp
  ring

/-- The summands for `m + 1` and `m` differ by a multiple of `stringTerm` that is independent
of `j`. -/
private theorem identityTerm_succ_sub (hq : IsGenericQuantumParameter q) (c m : ℕ) {j : ℕ}
    (hj : j ≤ m + 1) :
    identityTerm q c (m + 1) j - identityTerm q c m j =
      quantumInteger q ((m + 1 : ℕ) + (m + 1 : ℕ) + (c + 1 : ℕ)) *
        quantumFactorial q (c + 1 + m) * (quantumFactorial q c * quantumFactorial q m *
          quantumFactorial q (m + 1) * quantumInteger q ((m : ℤ) + 1))⁻¹ *
        stringTerm q c m j := by
  have hF := quantumFactorial_ne_zero hq
  have hj1 := quantumInteger_ne_zero hq (r := ((c + j : ℕ) : ℤ) + 1) (by omega)
  have hm1 := quantumInteger_ne_zero hq (r := (m : ℤ) + 1) (by omega)
  have eF : quantumFactorial q (c + 1 + j) =
      quantumFactorial q (c + j) * quantumInteger q (((c + j : ℕ) : ℤ) + 1) := by
    rw [add_right_comm, quantumFactorial_succ]
  have e0 : quantumBinomial q (c + j) j =
      quantumFactorial q (c + j) / (quantumFactorial q j * quantumFactorial q c) := by
    rw [quantumBinomial_eq_div (hF _) (by omega), Nat.add_sub_cancel]
  have e1 : quantumBinomial q (m + 1 + c + 1 + j) (c + 1 + j) =
      quantumFactorial q (m + c + 1 + j) * quantumInteger q (((m + c + 1 + j : ℕ) : ℤ) + 1) /
        (quantumFactorial q (c + 1 + j) *
          (quantumFactorial q m * quantumInteger q ((m : ℤ) + 1))) := by
    rw [quantumBinomial_eq_div (hF _) (by omega),
      show m + 1 + c + 1 + j - (c + 1 + j) = m + 1 by omega,
      show m + 1 + c + 1 + j = m + c + 1 + j + 1 by omega, quantumFactorial_succ,
      quantumFactorial_succ q m]
  have e2 : quantumBinomial q (c + 1 + (m + 1)) (c + 1 + j) =
      quantumFactorial q (c + 1 + m) * quantumInteger q (((c + 1 + m : ℕ) : ℤ) + 1) /
        (quantumFactorial q (c + 1 + j) * quantumFactorial q (m + 1 - j)) := by
    rw [quantumBinomial_eq_div (hF _) (by omega),
      show c + 1 + (m + 1) - (c + 1 + j) = m + 1 - j by omega, ← add_assoc, quantumFactorial_succ]
  have e3 : quantumBinomial q (m + 1) j = quantumFactorial q m * quantumInteger q ((m : ℤ) + 1) /
      (quantumFactorial q j * quantumFactorial q (m + 1 - j)) := by
    rw [quantumBinomial_eq_div (hF _) hj, quantumFactorial_succ]
  have e4 : quantumBinomial q (m + c + 1 + j) (c + 1 + j) = quantumFactorial q (m + c + 1 + j) /
      (quantumFactorial q (c + 1 + j) * quantumFactorial q m) := by
    rw [quantumBinomial_eq_div (hF _) (by omega), show m + c + 1 + j - (c + 1 + j) = m by omega]
  have e5 : quantumBinomial q (c + 1 + m) (c + 1 + j) = quantumFactorial q (c + 1 + m) *
      quantumInteger q ((m : ℤ) + 1 - j) /
        (quantumFactorial q (c + 1 + j) * quantumFactorial q (m + 1 - j)) := by
    rcases hj.eq_or_lt with rfl | hlt
    · simp [quantumBinomial_eq_zero_of_lt]
    · obtain ⟨s, rfl⟩ : ∃ s, m = j + s := ⟨m - j, by omega⟩
      have hs := quantumInteger_ne_zero hq (r := (s : ℤ) + 1) (by omega)
      have := hF s
      have := hF (c + 1 + j)
      rw [quantumBinomial_eq_div (hF _) (by omega), show c + 1 + (j + s) - (c + 1 + j) = s by omega,
        show j + s + 1 - j = s + 1 by omega, quantumFactorial_succ q s,
        show ((j + s : ℕ) : ℤ) + 1 - j = (s : ℤ) + 1 by push_cast; ring]
      field_simp
  have key := quantumInteger_mul_add_mul_succ hq c m j
  have := hF (c + j)
  have := hF j
  have := hF c
  have := hF m
  have := hF (m + 1 - j)
  simp only [identityTerm, stringTerm]
  rw [e0, e1, e2, e3, e4, e5, eF, quantumFactorial_succ q m]
  field_simp
  linear_combination key

private theorem sum_identityTerm (hq : IsGenericQuantumParameter q) (c m : ℕ) :
    ∑ j ∈ range (m + 1), identityTerm q c m j = 1 := by
  induction m with
  | zero => simp [identityTerm]
  | succ m ih =>
    have h0 : identityTerm q c m (m + 1) = 0 := by
      simp [identityTerm, quantumBinomial_eq_zero_of_lt]
    have h := sum_congr rfl fun j hj =>
      identityTerm_succ_sub hq c m (Nat.lt_succ_iff.mp (mem_range.mp hj))
    rw [← mul_sum, sum_stringTerm_eq_zero hq, mul_zero, sum_sub_distrib, sub_eq_zero] at h
    rw [h, sum_range_succ, h0, add_zero, ih]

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
