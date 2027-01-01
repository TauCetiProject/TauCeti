/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Gaussian and symmetric quantum binomial coefficients

The Gaussian binomial coefficient `TauCeti.gaussianBinomial` is the non-symmetric normalization of
the symmetric quantum binomial coefficient `TauCeti.quantumBinomial`: over a semifield,
`[n k]_(q²) = q^(k (n-k)) [n choose k]_q` for `q ≠ 0`. Unlike the symmetric coefficient, the
Gaussian coefficient needs neither inverses nor a square root of the parameter.

## Main results

* `TauCeti.gaussianBinomial_sq`: the comparison of `TauCeti.gaussianBinomial` with
  `TauCeti.quantumBinomial`.
* `TauCeti.quantumBinomial_mem` and `TauCeti.pow_mul_quantumBinomial_mem`: `[n choose k]_q` lies in
  every subsemiring that contains `q` and `q⁻¹`, and `q^m [n choose k]_q` with `m ≥ k (n-k)` in
  every subsemiring that contains `q`.
* `TauCeti.quantumBinomial_eq_qPochhammer_div`: the quotient formula for
  `TauCeti.quantumBinomial` in terms of the products `(q²; q²)_n`.
* `TauCeti.qPochhammer_sq_self_ne_zero`: these products do not vanish for generic `q`.
-/

public section

namespace TauCeti

/-- The Gaussian binomial coefficient is the non-symmetric normalization of the symmetric quantum
binomial coefficient: `[n k]_(q²) = q^(k (n-k)) [n choose k]_q` for `q ≠ 0` in a semifield. -/
theorem gaussianBinomial_sq {K : Type*} [Semifield K] {q : K} (hq : q ≠ 0) (n k : ℕ) :
    gaussianBinomial (q ^ 2) n k = q ^ (k * (n - k)) * quantumBinomial q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases lt_or_ge n k with hnk | hkn
      · rw [gaussianBinomial_eq_zero_of_lt _ (by omega), quantumBinomial_eq_zero_of_lt _ (by omega),
          mul_zero]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
      rw [gaussianBinomial_succ_succ', quantumBinomial_succ_succ, ih, ih]
      rcases m with _ | m
      · simp
      · simp only [Nat.add_sub_cancel_left, show k + (m + 1) + 1 - (k + 1) = m + 1 by omega,
          show k + (m + 1) - (k + 1) = m by omega]
        rw [inv_pow]
        field_simp
        ring

/-- A subsemiring that contains `q` and `q⁻¹` contains the quantum binomial coefficients. -/
theorem quantumBinomial_mem {K S : Type*} [CommSemiring K] [Inv K] [SetLike S K]
    [SubsemiringClass S K] {R : S} {q : K} (h : q ∈ R) (h' : q⁻¹ ∈ R) (n k : ℕ) :
    quantumBinomial q n k ∈ R := by
  induction n generalizing k with
  | zero => cases k <;> simp [zero_mem, one_mem]
  | succ n ih =>
    cases k with
    | zero => simp [one_mem]
    | succ k =>
      rw [quantumBinomial_succ_succ]
      exact add_mem (mul_mem (pow_mem h _) (ih _)) (mul_mem (pow_mem h' _) (ih _))

/-- A subsemiring of a semifield that contains `q` contains `q^m [n choose k]_q` for
`m ≥ k (n - k)`. It need not contain `q⁻¹`. -/
theorem pow_mul_quantumBinomial_mem {K S : Type*} [Semifield K] [SetLike S K]
    [SubsemiringClass S K] {R : S} {q : K} (h : q ∈ R) {m n k : ℕ} (hm : k * (n - k) ≤ m) :
    q ^ m * quantumBinomial q n k ∈ R := by
  rcases eq_or_ne q 0 with rfl | hq
  · rcases eq_or_ne m 0 with rfl | hm0
    · rcases Nat.mul_eq_zero.1 (Nat.le_zero.1 hm) with rfl | hnk
      · simp [one_mem]
      · rcases (Nat.sub_eq_zero_iff_le.1 hnk).eq_or_lt with rfl | hnk
        · simp [one_mem]
        · simp [hnk, zero_mem]
    · simp [hm0, zero_mem]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [pow_add, mul_assoc, ← gaussianBinomial_sq hq]
    -- The Gaussian binomial coefficient at `q²` is the image of the one in `R`.
    have hmem := (gaussianBinomial (⟨q ^ 2, pow_mem h 2⟩ : R) n k).property
    rw [← SubsemiringClass.coe_subtype, map_gaussianBinomial] at hmem
    exact mul_mem (pow_mem h r) hmem

/-- The products `(q²; q²)_n`, the denominators in `TauCeti.quantumBinomial_eq_qPochhammer_div`, do
not vanish at a generic quantum parameter. -/
@[simp]
theorem qPochhammer_sq_self_ne_zero {K : Type*} [Field K] {q : K}
    (hq : IsGenericQuantumParameter q) (n : ℕ) : qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := by
  rw [Ne, qPochhammer_eq_zero_iff]
  rintro ⟨i, -, hi⟩
  exact hq.pow_ne_one (n := 2 * (i + 1)) (by omega) (by rw [pow_mul, pow_succ', hi])

/-- The quotient formula
`[n choose k]_q = (q²; q²)_n / (q^(k (n-k)) (q²; q²)_k (q²; q²)_(n-k))` over a field, for `k ≤ n`
and whenever `(q²; q²)_k` and `(q²; q²)_(n-k)` do not vanish. For `q = 0` and `0 < k < n` both sides
are `0`. -/
theorem quantumBinomial_eq_qPochhammer_div {K : Type*} [Field K] {q : K} {n k : ℕ} (h : k ≤ n)
    (hk : qPochhammer (q ^ 2) (q ^ 2) k ≠ 0) (hnk : qPochhammer (q ^ 2) (q ^ 2) (n - k) ≠ 0) :
    quantumBinomial q n k = qPochhammer (q ^ 2) (q ^ 2) n / (q ^ (k * (n - k)) *
      (qPochhammer (q ^ 2) (q ^ 2) k * qPochhammer (q ^ 2) (q ^ 2) (n - k))) := by
  have hG := gaussianBinomial_eq_qPochhammer_div h hk hnk
  rcases eq_or_ne (q ^ (k * (n - k))) 0 with h0 | h0
  · obtain ⟨rfl, hkn⟩ := pow_eq_zero_iff'.mp h0
    obtain ⟨hk0, hnk0⟩ := mul_ne_zero_iff.mp hkn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
    rw [h0, zero_mul, div_zero, quantumBinomial_succ_succ, zero_pow (by omega), inv_zero,
      zero_pow k.succ_ne_zero, zero_mul, zero_mul, add_zero]
  · have hsq : gaussianBinomial (q ^ 2) n k = q ^ (k * (n - k)) * quantumBinomial q n k := by
      rcases eq_or_ne q 0 with rfl | hq
      · have he : k * (n - k) = 0 := by_contra fun he => h0 (zero_pow he)
        rcases Nat.mul_eq_zero.mp he with rfl | he
        · simp
        · obtain rfl : k = n := by omega
          simp
      · exact gaussianBinomial_sq hq n k
    rw [mul_comm (q ^ _), ← div_div, ← hG, hsq, mul_div_cancel_left₀ _ h0]

end TauCeti
