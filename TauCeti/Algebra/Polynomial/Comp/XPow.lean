/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Polynomial.Degree.Comp

/-!
# Polynomials whose `n`-th power is a polynomial in `X ^ n`

Over a domain in which `n` is nonzero, a polynomial `B` whose `n`-th power is a polynomial in
`X ^ n` is itself `X ^ r` times a polynomial in `X ^ n`. In the language of decompositions, the
solutions of `G ∘ X ^ n = X ^ n ∘ B` are `G = X ^ r P ^ n`, `B = X ^ r P(X ^ n)`. This is the first
of the two families in Ritt's second theorem.

The hypothesis on `n` is needed: in characteristic `p` every `p`-th power is a polynomial in
`X ^ p`.

## Main results

* `Polynomial.exists_eq_expand_of_pow_eq_expand`: the case `B(0) ≠ 0`, where `r = 0`.
* `Polynomial.exists_eq_X_pow_mul_of_comp_X_pow_eq`: the solutions of `G ∘ X ^ n = X ^ n ∘ B`.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

/-- If `B ^ n` is a polynomial in `X ^ n`, with `n` nonzero in the domain `R` and `B(0) ≠ 0`, then
`B` is a polynomial in `X ^ n`. -/
theorem exists_eq_expand_of_pow_eq_expand {n : ℕ} (hn : (n : R) ≠ 0) {B G : R[X]}
    (hB : B.coeff 0 ≠ 0) (h : B ^ n = expand R n G) : ∃ P, B = expand R n P := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  -- `Q` is the part of `B` in degrees divisible by `n`; we show that `B - Q` vanishes
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = expand R n (contract n B) := ⟨_, rfl⟩
  have hQB (i : ℕ) : Q.coeff (n * i) = B.coeff (n * i) := by
    rw [hQ, coeff_expand_mul' hn0, coeff_contract hn0.ne', mul_comm]
  refine ⟨contract n B, hQ ▸ sub_eq_zero.mp ?_⟩
  by_contra hD
  obtain ⟨E, hE, hE0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hD 0
  rw [C_0, sub_zero, X_dvd_iff] at hE0
  rw [C_0, sub_zero] at hE
  set k := (B - Q).rootMultiplicity 0
  have hkn : ¬n ∣ k := fun ⟨i, hi⟩ ↦ hE0 <| by
    have := congrArg (fun p ↦ p.coeff k) hE
    simpa [hi, hQB, coeff_X_pow_mul'] using this.symm
  have hQ0 : Q.coeff 0 = B.coeff 0 := by simpa using hQB 0
  -- compare the coefficients of `X ^ k` in `(B - Q) (∑ B ^ i Q ^ (n - 1 - i)) = B ^ n - Q ^ n`
  set S := ∑ i ∈ Finset.range n, B ^ i * Q ^ (n - 1 - i)
  have hleft : ((B - Q) * S).coeff k = E.coeff 0 * S.coeff 0 := by
    rw [hE, mul_assoc, ← mul_coeff_zero]
    simpa using coeff_X_pow_mul (E * S) k 0
  have hright : (B ^ n - Q ^ n).coeff k = 0 := by
    have : B ^ n - Q ^ n = expand R n (G - contract n B ^ n) := by rw [map_sub, map_pow, h, hQ]
    rw [this, coeff_expand hn0, ite_eq_right hkn]
  rw [(Commute.all B Q).mul_geom_sum₂ n, hright] at hleft
  refine mul_ne_zero hE0 ?_ hleft.symm
  have (i : ℕ) (hi : i ∈ Finset.range n) :
      (B ^ i * Q ^ (n - 1 - i)).coeff 0 = B.coeff 0 ^ (n - 1) := by
    rw [coeff_zero_eq_eval_zero] at hQ0 ⊢
    rw [eval_mul, eval_pow, eval_pow, hQ0, coeff_zero_eq_eval_zero, ← pow_add]
    congr 1
    have := Finset.mem_range.mp hi
    omega
  rw [finsetSum_coeff, Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_ne_zero hn (pow_ne_zero _ hB)

/-- **The equation `G ∘ X ^ n = X ^ n ∘ B`**, for `n` nonzero in the domain `R`: its solutions are
`G = X ^ r P ^ n` and `B = X ^ r P(X ^ n)`. -/
theorem exists_eq_X_pow_mul_of_comp_X_pow_eq {n : ℕ} (hn : (n : R) ≠ 0) {B G : R[X]}
    (h : G.comp (X ^ n) = (X ^ n).comp B) :
    ∃ (r : ℕ) (P : R[X]), G = X ^ r * P ^ n ∧ B = X ^ r * P.comp (X ^ n) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rw [X_pow_comp] at h
  -- it suffices to find `B`, by right cancellation
  suffices hB : ∃ (r : ℕ) (P : R[X]), B = X ^ r * P.comp (X ^ n) by
    obtain ⟨r, P, rfl⟩ := hB
    refine ⟨r, P, comp_right_cancel (h := X ^ n) ?_ (by simpa using hn0), rfl⟩
    rw [h, mul_comp, pow_comp, pow_comp, X_comp]
    ring
  rcases eq_or_ne B 0 with rfl | hB
  · exact ⟨0, 0, by simp⟩
  obtain ⟨E, hE, hE0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd B hB 0
  rw [C_0, sub_zero, X_dvd_iff] at hE0
  rw [C_0, sub_zero] at hE
  set r := B.rootMultiplicity 0
  -- `E ^ n` is a polynomial in `X ^ n`, since `X ^ (r n) E ^ n` is
  have hEn : E ^ n = expand R n (contract n (E ^ n)) := by
    ext i
    rw [coeff_expand hn0]
    split_ifs with hi
    · rw [coeff_contract hn0.ne', Nat.div_mul_cancel hi]
    · have := congrArg (fun p ↦ p.coeff (i + r * n)) h
      rw [← expand_eq_comp_X_pow, hE, mul_pow, ← pow_mul, coeff_X_pow_mul, coeff_expand hn0,
        ite_eq_right (by rwa [Nat.dvd_add_left (Nat.dvd_mul_left n r)])] at this
      exact this.symm
  obtain ⟨P, hP⟩ := exists_eq_expand_of_pow_eq_expand hn hE0 hEn
  exact ⟨r, P, by rw [← expand_eq_comp_X_pow, ← hP, ← hE]⟩

end Polynomial
