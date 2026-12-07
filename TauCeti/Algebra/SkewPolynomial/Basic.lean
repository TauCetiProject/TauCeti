/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewPolynomial.Basic

/-!
# Coefficients and monic division for skew polynomials

Finite sums can be computed coefficientwise, and skew polynomials with bounded support can be
reconstructed from their coefficients. These facts give right division by a monic skew polynomial,
with a remainder of strictly smaller degree.
-/

public section

open Multiplicative

namespace SkewPolynomial

/-- Taking the `j`-th coefficient of a finite sum of skew polynomials commutes with the sum. -/
theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → SkewPolynomial R)
    (j : ℕ) : (∑ x ∈ s, f x).coeff j = ∑ x ∈ s, (f x).coeff j := by
  -- The additive equivalence packages the same coefficient function as a finitely supported map.
  change SkewMonoidAlgebra.coeffAddEquiv (∑ x ∈ s, f x) (ofAdd j) =
    ∑ x ∈ s, SkewMonoidAlgebra.coeffAddEquiv (f x) (ofAdd j)
  rw [map_sum, Finsupp.finsetSum_apply]

/-- The coefficient of a sum of monomials indexed by `Fin n` is the corresponding coefficient
below `n` and zero at all higher degrees. -/
theorem coeff_sum_monomial_fin {R : Type*} [Semiring R] {n : ℕ} (c : Fin n → R) (k : ℕ) :
    (∑ j : Fin n, monomial j.val (c j)).coeff k = if hk : k < n then c ⟨k, hk⟩ else 0 := by
  rw [coeff_finset_sum]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [coeff_monomial]
    · intro j _ hj
      simp [coeff_monomial, Fin.val_ne_of_ne hj]
    · simp
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [coeff_monomial, (j.isLt.trans_le (Nat.le_of_not_gt hk)).ne]

/-- A skew polynomial with coefficients vanishing from degree `n` onward is the sum of its
monomials indexed by `Fin n`. -/
theorem eq_sum_monomial_of_coeff_ge {R : Type*} [Semiring R] {n : ℕ}
    (rem : SkewPolynomial R) (hrem : ∀ k, n ≤ k → rem.coeff k = 0) :
    rem = ∑ j : Fin n, monomial j.val (rem.coeff j.val) := by
  apply ext
  intro k
  rw [coeff_sum_monomial_fin]
  split_ifs with hk
  · rfl
  · exact hrem k (Nat.le_of_not_gt hk)

section MonicDiv

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

/-- The `j`-th coefficient of `monomial m a * p` vanishes below `m` and equals
`a * φ^[m] (p.coeff (j - m))` at `j ≥ m`. -/
theorem coeff_monomial_mul (m : ℕ) (a : R) (p : SkewPolynomial R) (j : ℕ) :
    (monomial m a * p).coeff j =
      if m ≤ j then a * (Multiplicative.ofAdd m • p.coeff (j - m)) else 0 := by
  conv_lhs => rw [← sum_monomial p, sum_def]
  rw [Finset.mul_sum]
  simp_rw [monomial_mul_monomial, φ_iterate_apply]
  rw [coeff_finset_sum]
  simp_rw [coeff_monomial]
  split_ifs with hmj
  · rw [Finset.sum_eq_single (j - m)]
    · simp [Nat.add_sub_cancel' hmj]
    · intro k _ hk
      have hkj : m + k ≠ j := by omega
      simp [hkj]
    · intro hnot
      simp [notMem_support_iff.mp hnot]
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hkj : m + k ≠ j := by omega
    simp [hkj]

private theorem exists_eq_mul_add_of_coeff_eq_one_aux {n : ℕ} {p : SkewPolynomial R}
    (hlead : p.coeff n = 1) (hhi : ∀ k, n < k → p.coeff k = 0) :
    ∀ (N : ℕ) (r : SkewPolynomial R), (∀ k, N ≤ k → r.coeff k = 0) →
      ∃ q rem : SkewPolynomial R, r = q * p + rem ∧ ∀ k, n ≤ k → rem.coeff k = 0
  | 0, r, hr => ⟨0, r, by simp, fun k _ ↦ hr k (Nat.zero_le k)⟩
  | N + 1, r, hr => by
    by_cases hNn : N + 1 ≤ n
    · exact ⟨0, r, by simp, fun k hk ↦ hr k (hNn.trans hk)⟩
    · have hnN : n ≤ N := Nat.le_of_lt_succ (not_le.mp hNn)
      let r' := r - monomial (N - n) (r.coeff N) * p
      have hr' : ∀ k, N ≤ k → r'.coeff k = 0 := by
        intro k hk
        rw [coeff_sub, coeff_monomial_mul, sub_eq_zero]
        split_ifs with hmk
        · rcases hk.eq_or_lt with rfl | hlt
          · rw [Nat.sub_sub_self hnN, hlead, smul_one, mul_one]
          · rw [hr k (by omega), hhi _ (by omega), smul_zero, mul_zero]
        · omega
      obtain ⟨q, rem, hdecomp, hrem⟩ := exists_eq_mul_add_of_coeff_eq_one_aux hlead hhi N r' hr'
      exact ⟨monomial (N - n) (r.coeff N) + q, rem, by
        rw [add_mul, add_assoc, ← hdecomp]; simp [r'], hrem⟩

/-- Right Euclidean division by a monic skew polynomial: any skew polynomial `r` can be written as
`q * p + rem` with all coefficients of `rem` at degree `≥ n` vanishing. -/
theorem exists_eq_mul_add_of_coeff_eq_one {n : ℕ} {p : SkewPolynomial R}
    (hlead : p.coeff n = 1) (hhi : ∀ k, n < k → p.coeff k = 0) (r : SkewPolynomial R) :
    ∃ q rem : SkewPolynomial R, r = q * p + rem ∧ ∀ k, n ≤ k → rem.coeff k = 0 :=
  exists_eq_mul_add_of_coeff_eq_one_aux hlead hhi (r.support.sup id + 1) r fun k hk ↦
    notMem_support_iff.mp fun hmem ↦ by
      have hle : k ≤ r.support.sup id := Finset.le_sup (f := id) hmem
      omega

end MonicDiv

end SkewPolynomial
