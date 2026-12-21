/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

/-!
# `p`-th powers of polynomials in characteristic `p`

In exponential characteristic `p`, the `p`-th power of a polynomial `f` is `f` with `X` replaced
by `X ^ p` and each coefficient raised to the `p`-th power. This file records the resulting
coefficient formula, and the expansion of `∑ gᵢ ^ p (a + b X ^ p) ^ i` in the monomials
`a ^ m b ^ j` with coefficients that are again `p`-th powers.

The same holds for `f ^ q` with `q = p ^ k`. It pins down the coefficient of `X ^ (q n + q - 1)` in
`u v ^ q` when `u` has degree below `2 q - 1`. For `g` of degree at most `4` and odd `p`, this
shows that the coefficient of `X ^ (p ^ k - 1)` in `g ^ ((p ^ k - 1) / 2)` is a power of the
coefficient of `X ^ (p - 1)` in `g ^ ((p - 1) / 2)`. For `g` the cubic of an elliptic curve
`y² = g(x)` over a field with `p ^ k` elements, these coefficients compute the trace of Frobenius
modulo `p`.

## Main results

* `Polynomial.coeff_pow_char_mul`: the coefficient of `X ^ (p n)` in `f ^ p` is `f.coeff n ^ p`.
* `Polynomial.coeff_pow_expChar_pow_mul` and `Polynomial.coeff_pow_expChar_pow_of_not_dvd`: the
  coefficients of `f ^ p ^ k`.
* `Polynomial.coeff_mul_pow_expChar_pow`: the coefficient of `X ^ (q n + q - 1)` in `u v ^ q`, for
  `q = p ^ k` and `deg u < 2 q - 1`.
* `Polynomial.coeff_pow_pow_sub_one_div_two`: for `deg g ≤ 4` and odd `p`, the coefficient of
  `X ^ (p ^ k - 1)` in `g ^ ((p ^ k - 1) / 2)` is that of `X ^ (p - 1)` in `g ^ ((p - 1) / 2)`,
  raised to the power `1 + p + ⋯ + p ^ (k - 1)`.
* `Polynomial.eval_natCast_X_pow_sub_X`: `X ^ p - X` vanishes at every natural number.
* `TauCeti.sum_pow_mul_C_add_C_mul_X_pow`: `∑_{i < p} gᵢ ^ p (a + b X ^ p) ^ i` written in the
  monomials `a ^ m b ^ j` with `m, j < p`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], proof of V.4.1(a), for
  `Polynomial.coeff_pow_pow_sub_one_div_two`.
-/

public section

open Polynomial Finset

variable {R : Type*} [CommSemiring R] {p : ℕ} [ExpChar R p]

namespace Polynomial

/-- In exponential characteristic `p`, the coefficient of `X ^ (p n)` in `f ^ p` is the `p`-th
power of the coefficient of `X ^ n` in `f`. -/
@[simp]
theorem coeff_pow_char_mul (f : R[X]) (n : ℕ) : (f ^ p).coeff (p * n) = f.coeff n ^ p := by
  rw [← map_frobenius_expand, coeff_map, coeff_expand_mul' (expChar_pos R p), frobenius_def]

/-- In exponential characteristic `p`, the coefficient of `X ^ (p ^ k n)` in `f ^ p ^ k` is the
`p ^ k`-th power of the coefficient of `X ^ n` in `f`. -/
@[simp]
theorem coeff_pow_expChar_pow_mul (f : R[X]) (k n : ℕ) :
    (f ^ p ^ k).coeff (p ^ k * n) = f.coeff n ^ p ^ k := by
  rw [← map_iterateFrobenius_expand, coeff_map, coeff_expand_mul' (expChar_pow_pos R p k),
    iterateFrobenius_def]

/-- In exponential characteristic `p`, the polynomial `f ^ p ^ k` is supported on the multiples
of `p ^ k`. -/
theorem coeff_pow_expChar_pow_of_not_dvd (f : R[X]) {k n : ℕ} (hn : ¬p ^ k ∣ n) :
    (f ^ p ^ k).coeff n = 0 := by
  rw [← map_iterateFrobenius_expand, coeff_map, coeff_expand (expChar_pow_pos R p k),
    ite_eq_right_iff.2 fun h ↦ absurd h hn, map_zero]

/-- In exponential characteristic `p`, write `q = p ^ k`. If `u` has degree below `2 q - 1`, the
coefficient of `X ^ (q n + q - 1)` in `u v ^ q` is `u.coeff (q - 1) * v.coeff n ^ q`: the
power `v ^ q` is supported on the multiples of `q`, and the only multiple `q j` leaving an
exponent of `u` that is at most `2 q - 2` and `≡ -1 (mod q)` is `q n`. -/
theorem coeff_mul_pow_expChar_pow {u : R[X]} {k : ℕ} (hu : u.natDegree < 2 * p ^ k - 1)
    (v : R[X]) (n : ℕ) :
    (u * v ^ p ^ k).coeff (p ^ k * n + (p ^ k - 1)) = u.coeff (p ^ k - 1) * v.coeff n ^ p ^ k := by
  have hq := expChar_pow_pos R p k
  rw [coeff_mul, Finset.sum_eq_single (p ^ k - 1, p ^ k * n)]
  · rw [coeff_pow_expChar_pow_mul]
  · rintro ⟨a, b⟩ hab hne
    rw [mem_antidiagonal] at hab
    by_cases hb : p ^ k ∣ b
    · obtain ⟨j, rfl⟩ := hb
      -- `b = q j` with `j ≠ n`: `j > n` overshoots, and `j < n` leaves `a ≥ 2 q - 1 > deg u`
      rcases lt_trichotomy j n with hj | rfl | hj
      · have : p ^ k * (j + 1) ≤ p ^ k * n := Nat.mul_le_mul_left _ hj
        rw [coeff_eq_zero_of_natDegree_lt (by rw [mul_add] at this; omega), zero_mul]
      · obtain rfl : a = p ^ k - 1 := by omega
        exact absurd rfl hne
      · have : p ^ k * (n + 1) ≤ p ^ k * j := Nat.mul_le_mul_left _ hj
        rw [mul_add] at this
        omega
    · rw [coeff_pow_expChar_pow_of_not_dvd v hb, mul_zero]
  · exact fun h ↦ absurd (mem_antidiagonal.2 (add_comm (p ^ k - 1) (p ^ k * n))) h

/-- **Multiplicativity of the Hasse coefficient.** Let `p` be odd, `g` a polynomial of degree at
most `4` in exponential characteristic `p`, and `A_k` the coefficient of `X ^ (p ^ k - 1)` in
`g ^ ((p ^ k - 1) / 2)`. Then `A_k = A_1 ^ (1 + p + ⋯ + p ^ (k - 1))`; over a finite field with
`p ^ k` elements this is the norm of `A_1`, so `A_k` vanishes exactly when `A_1` does for
`k ≥ 1`. For the cubic `g` of an elliptic curve `y² = g(x)`, `A_1` is its Hasse invariant up to a
unit. The proof is the induction `A_{k+1} = A_k A_1 ^ (p ^ k)` from Silverman's proof of
V.4.1(a). -/
theorem coeff_pow_pow_sub_one_div_two {g : R[X]} (hg : g.natDegree ≤ 4) (hp : Odd p) (k : ℕ) :
    (g ^ ((p ^ k - 1) / 2)).coeff (p ^ k - 1) =
      (g ^ ((p - 1) / 2)).coeff (p - 1) ^ ∑ i ∈ range k, p ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨s, hs⟩ := hp.pow (n := k)
    obtain ⟨r, hr⟩ := hp
    have h1 : (p - 1) / 2 = r := by omega
    have h2 : (p ^ k - 1) / 2 = s := by omega
    have e : p ^ (k + 1) = 2 * (s + p ^ k * r) + 1 := by rw [pow_succ, hs, hr]; ring
    have h3 : (p ^ (k + 1) - 1) / 2 = s + p ^ k * r := by omega
    have h4 : p ^ (k + 1) - 1 = p ^ k * (p - 1) + (p ^ k - 1) := by
      rw [e, hs, hr]
      simp only [Nat.add_sub_cancel]
      ring
    have hdeg : (g ^ s).natDegree < 2 * p ^ k - 1 :=
      (natDegree_pow_le_of_le s hg).trans_lt (by omega)
    rw [h1] at ih ⊢
    rw [h3, h4, pow_add, pow_mul', coeff_mul_pow_expChar_pow hdeg, ← h2, ih, sum_range_succ,
      pow_add]

/-- In exponential characteristic `p` the polynomial `X ^ p - X` vanishes at every natural number:
the image of `ℕ` is that of `ZMod p`, which the Frobenius endomorphism fixes. The ring need not be
commutative. -/
theorem eval_natCast_X_pow_sub_X {S : Type*} [Ring S] (p : ℕ) [hp : ExpChar S p] (k : ℕ) :
    (X ^ p - X : S[X]).eval (k : S) = 0 := by
  rw [eval_sub, eval_X_pow, eval_X, sub_eq_zero]
  rcases hp with _ | ⟨hp⟩
  · rw [pow_one]
  · have := Fact.mk hp
    have h := congrArg (ZMod.castHom (dvd_refl p) S) (map_natCast (frobenius (ZMod p) p) k)
    rwa [frobenius_def, map_pow, map_natCast] at h

end Polynomial

namespace TauCeti

/-- In exponential characteristic `p`, expanding `(a + b X ^ p) ^ i` writes
`∑_{i < p} gᵢ ^ p (a + b X ^ p) ^ i` in the monomials `a ^ m b ^ j`, whose coefficient is
`(binom(m + j, j) g_{m + j} X ^ j) ^ p` for `m + j < p`. -/
theorem sum_pow_mul_C_add_C_mul_X_pow (a b : R) (g : ℕ → R[X]) :
    ∑ i ∈ range p, g i ^ p * (C a + C b * X ^ p) ^ i =
      ∑ m ∈ range p, ∑ j ∈ range p, (if m + j < p then
        ((m + j).choose j : R[X]) * g (m + j) * X ^ j else 0) ^ p * C (a ^ m * b ^ j) := by
  have key : ∀ i ∈ range p, g i ^ p * (C a + C b * X ^ p) ^ i =
      ∑ j ∈ range (i + 1), (((i - j + j).choose j : R[X]) * g (i - j + j) * X ^ j) ^ p *
        C (a ^ (i - j) * b ^ j) := by
    intro i _
    rw [add_comm, add_pow, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hj))]
    have hc : ((i.choose j : ℕ) : R[X]) ^ p = i.choose j := by
      rw [← frobenius_def, map_natCast]
    simp only [mul_pow, hc, map_mul, map_pow]
    ring
  rw [sum_congr rfl key]
  simp only [ite_pow, zero_pow (expChar_ne_zero R p), ite_mul, zero_mul]
  rw [sum_sigma', ← sum_product', ← sum_filter]
  refine sum_nbij' (fun s ↦ (s.1 - s.2, s.2)) (fun q ↦ ⟨q.1 + q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_sigma, mem_range, mem_filter, mem_product]
    omega
  · simp only [mem_sigma, mem_range, mem_filter, mem_product]
    omega
  · rintro ⟨i, j⟩ h
    simp only [mem_sigma, mem_range] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨m, j⟩ _
    simp
  · rintro ⟨i, j⟩ _
    rfl

end TauCeti
