/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Signed Stirling numbers and factorial powers

This file introduces the signed Stirling numbers of the first kind
`s(n, k) = (-1)^(n-k) [n k]`, where `[n k]` is Mathlib's unsigned Stirling number of the first kind
`Nat.stirlingFirst n k`, and relates them and Mathlib's Stirling numbers of the second kind
`S(n, k) = Nat.stirlingSecond n k` to the rising and falling factorials `ascPochhammer` and
`descPochhammer`. The two triangles `(S(n, k))` and `(s(n, k))` are mutually inverse, which gives
the coordinates of a polynomial in the falling-factorial basis and Stirling inversion.

## Main definitions

* `TauCeti.signedStirlingFirst n k`: the signed Stirling number of the first kind `s(n, k)`.

## Main results

* `TauCeti.signedStirlingFirst_succ_succ`: `s(n + 1, k + 1) = s(n, k) - n s(n, k + 1)`.
* `TauCeti.natAbs_signedStirlingFirst`: `|s(n, k)| = [n k]`.
* `TauCeti.coeff_ascPochhammer`: the coefficient of `Xᵏ` in `X^(n↑)` is `[n k]`, over every
  semiring.
* `TauCeti.coeff_descPochhammer`: the coefficient of `Xᵏ` in `X^(n↓)` is `s(n, k)`, over every
  ring.
* `TauCeti.X_pow_eq_sum_stirlingSecond_mul_descPochhammer`: `Xⁿ = ∑ₖ S(n, k) X^(k↓)`.
* `TauCeti.X_pow_eq_sum_stirlingSecond_mul_ascPochhammer`: `Xⁿ = ∑ₖ (-1)^(n-k) S(n, k) X^(k↑)`.
* `TauCeti.sum_stirlingSecond_mul_signedStirlingFirst`,
  `TauCeti.sum_signedStirlingFirst_mul_stirlingSecond`: the orthogonality relations
  `∑ₖ S(n, k) s(k, m) = δₙₘ = ∑ₖ s(n, k) S(k, m)`.
* `TauCeti.eq_sum_coeff_mul_stirlingSecond`: the coordinates of a polynomial in the
  falling-factorial basis.
* `TauCeti.forall_eq_sum_stirlingSecond_iff`: Stirling inversion.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley, 1994,
  equations (6.10)–(6.13), pp. 262–263, and (6.31), p. 266.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Proposition 1.3.7, (1.94d) and Proposition 1.9.1.
* Ch. A. Charalambides, *Enumerative Combinatorics*, Chapman & Hall/CRC, 2002, Theorem 8.7.

The proofs are adapted from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>),
file `COMB/Stirling/Basic.lean`.
-/

public section

open Polynomial Finset

namespace TauCeti

/-! ### Signed Stirling numbers of the first kind -/

/-- The signed Stirling number of the first kind `s(n, k) = (-1)^(n-k) [n k]`, where `[n k]` is
the unsigned Stirling number of the first kind `Nat.stirlingFirst n k`. The truncated exponent
`n - k` matters only for `k > n`, where `[n k] = 0`. -/
def signedStirlingFirst (n k : ℕ) : ℤ :=
  (-1) ^ (n - k) * Nat.stirlingFirst n k

/-- The defining formula `s(n, k) = (-1)^(n-k) [n k]`. -/
theorem signedStirlingFirst_def (n k : ℕ) :
    signedStirlingFirst n k = (-1) ^ (n - k) * Nat.stirlingFirst n k :=
  (rfl)

/-- `s(0, 0) = 1`. This is the case `n = 0` of `TauCeti.signedStirlingFirst_self`, which is the
`simp` lemma. -/
theorem signedStirlingFirst_zero : signedStirlingFirst 0 0 = 1 := by
  simp [signedStirlingFirst_def]

/-- `s(0, k + 1) = 0`. -/
@[simp]
theorem signedStirlingFirst_zero_succ (k : ℕ) : signedStirlingFirst 0 (k + 1) = 0 := by
  simp [signedStirlingFirst_def, Nat.stirlingFirst_zero_succ]

/-- `s(n + 1, 0) = 0`. -/
@[simp]
theorem signedStirlingFirst_succ_zero (n : ℕ) : signedStirlingFirst (n + 1) 0 = 0 := by
  simp [signedStirlingFirst_def, Nat.stirlingFirst_succ_zero]

/-- The recurrence `s(n + 1, k + 1) = s(n, k) - n s(n, k + 1)` (Charalambides, Theorem 8.7,
(8.26)). -/
theorem signedStirlingFirst_succ_succ (n k : ℕ) :
    signedStirlingFirst (n + 1) (k + 1) =
      signedStirlingFirst n k - n * signedStirlingFirst n (k + 1) := by
  rcases lt_or_ge k n with h | h
  · have hnk : n - k = (n - (k + 1)) + 1 := by omega
    simp only [signedStirlingFirst_def, Nat.stirlingFirst_succ_succ, Nat.add_sub_add_right, hnk]
    push_cast
    ring
  · simp [signedStirlingFirst_def, Nat.stirlingFirst_succ_succ,
      Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_of_le h), Nat.sub_eq_zero_of_le h]

/-- `s(n, k) = 0` for `n < k`. -/
theorem signedStirlingFirst_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    signedStirlingFirst n k = 0 := by
  simp [signedStirlingFirst_def, Nat.stirlingFirst_eq_zero_of_lt h]

/-- `s(n, n) = 1`. -/
@[simp]
theorem signedStirlingFirst_self (n : ℕ) : signedStirlingFirst n n = 1 := by
  simp [signedStirlingFirst_def, Nat.stirlingFirst_self]

/-- `|s(n, k)| = [n k]`. -/
@[simp]
theorem natAbs_signedStirlingFirst (n k : ℕ) :
    (signedStirlingFirst n k).natAbs = Nat.stirlingFirst n k := by
  simp [signedStirlingFirst_def, Int.natAbs_mul, Int.natAbs_pow]

/-! ### Coefficients of the factorial powers -/

/-- The coefficient of `Xᵏ` in the rising factorial `X^(n↑) = X (X + 1) ⋯ (X + n - 1)` is the
unsigned Stirling number of the first kind `[n k]`, over every semiring (Graham–Knuth–Patashnik,
(6.11); Stanley, Proposition 1.3.7). -/
theorem coeff_ascPochhammer {R : Type*} [Semiring R] (n k : ℕ) :
    (ascPochhammer R n).coeff k = Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ n ih =>
    cases k with
    | zero => simp [coeff_zero_eq_eval_zero]
    | succ k =>
      rw [ascPochhammer_succ_right, mul_add, coeff_add, coeff_mul_X, ← map_natCast C,
        coeff_mul_C, ih, ih, Nat.stirlingFirst_succ_succ]
      push_cast
      rw [add_comm, Nat.cast_comm]

/-- The coefficient of `Xᵏ` in the falling factorial `X^(n↓) = X (X - 1) ⋯ (X - n + 1)` is the
signed Stirling number of the first kind `s(n, k)`, over every ring (Graham–Knuth–Patashnik,
(6.13); Stanley, p. 76). -/
theorem coeff_descPochhammer {R : Type*} [Ring R] (n k : ℕ) :
    (descPochhammer R n).coeff k = signedStirlingFirst n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [coeff_one]
  | succ n ih =>
    cases k with
    | zero => simp [coeff_zero_eq_eval_zero]
    | succ k =>
      rw [descPochhammer_succ_right, ← map_natCast C, coeff_mul_X_sub_C, ih, ih,
        signedStirlingFirst_succ_succ]
      push_cast
      rw [(Nat.cast_commute n _).eq]

/-! ### Powers in factorial powers -/

/-- **Powers in falling factorials**: `Xⁿ = ∑_{k ≤ n} S(n, k) X^(k↓)` as polynomials over every
ring (Graham–Knuth–Patashnik, (6.10); Stanley, (1.94d)). Evaluated at an element this is
`TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval`. -/
theorem X_pow_eq_sum_stirlingSecond_mul_descPochhammer {R : Type*} [Ring R] (n : ℕ) :
    (X ^ n : R[X]) =
      ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : R[X]) * descPochhammer R k := by
  have h := pow_eq_sum_stirlingSecond_mul_descPochhammer_eval (R := R[X]) n X
  simpa only [← descPochhammer_map C, eval_map, eval₂_C_X] using h

/-- The falling factorial at `-X` is the signed rising factorial: `(-X)^(n↓) = (-1)ⁿ X^(n↑)`, as
polynomials over every ring. -/
theorem descPochhammer_eval_neg_X {R : Type*} [Ring R] (n : ℕ) :
    (descPochhammer R[X] n).eval (-X) = (-1) ^ n * ascPochhammer R n := by
  have := ascPochhammer_eval_neg_eq_descPochhammer (R := R[X]) (-X) n
  rw [neg_neg, ← ascPochhammer_map C, eval_map, eval₂_C_X] at this
  rw [this, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Powers in rising factorials**: `Xⁿ = ∑_{k ≤ n} (-1)^(n-k) S(n, k) X^(k↑)` as polynomials
over every ring (Graham–Knuth–Patashnik, (6.12)). -/
theorem X_pow_eq_sum_stirlingSecond_mul_ascPochhammer {R : Type*} [Ring R] (n : ℕ) :
    (X ^ n : R[X]) = ∑ k ∈ range (n + 1),
      ((-1) ^ (n - k) * (Nat.stirlingSecond n k : R[X])) * ascPochhammer R k := by
  have h := pow_eq_sum_stirlingSecond_mul_descPochhammer_eval (R := R[X]) n (-X)
  simp only [descPochhammer_eval_neg_X] at h
  rw [neg_pow] at h
  calc (X ^ n : R[X]) = (-1) ^ n * ((-1) ^ n * X ^ n) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = _ := by
      rw [h, mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))
      rw [Nat.add_sub_cancel_left, ← mul_assoc (Nat.stirlingSecond (k + m) k : R[X]),
        ← ((Commute.neg_one_left _).pow_left k).eq, ← mul_assoc, ← mul_assoc, ← pow_add,
        show k + m + k = 2 * k + m by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ### Orthogonality and inversion -/

/-- **Stirling orthogonality**: `∑_{k ≤ n} S(n, k) s(k, m) = δₙₘ` (Stanley, Proposition 1.9.1(a);
Graham–Knuth–Patashnik, (6.31)). -/
theorem sum_stirlingSecond_mul_signedStirlingFirst (n m : ℕ) :
    ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : ℤ) * signedStirlingFirst k m =
      if n = m then 1 else 0 := by
  have h := congrArg (fun p : ℤ[X] ↦ p.coeff m)
    (X_pow_eq_sum_stirlingSecond_mul_descPochhammer (R := ℤ) n)
  simp only [coeff_X_pow, finsetSum_coeff, ← map_natCast C, coeff_C_mul,
    coeff_descPochhammer, Int.cast_id] at h
  rw [← h]
  simp only [eq_comm]

/-- A sum over `range (n + 1)` of a sequence vanishing beyond `n` is its sum over `Fin N` for any
`N > n`. -/
private theorem sum_range_eq_sum_fin {N n : ℕ} (hn : n < N) (f : ℕ → ℤ)
    (hf : ∀ k, n < k → f k = 0) :
    ∑ k ∈ range (n + 1), f k = ∑ k : Fin N, f k := by
  rw [Fin.sum_univ_eq_sum_range f N]
  exact sum_subset (range_subset_range.mpr hn) fun k _ hk ↦
    hf k (by simpa [Nat.lt_succ_iff] using hk)

/-- The truncated triangles `(S(i, j))` and `(s(i, j))` over `Fin N` are mutually inverse. -/
private theorem signedStirlingFirst_matrix_mul_stirlingSecond_matrix (N : ℕ) :
    (Matrix.of fun i j : Fin N ↦ signedStirlingFirst i j) *
      (Matrix.of fun i j : Fin N ↦ (Nat.stirlingSecond i j : ℤ)) = 1 := by
  refine mul_eq_one_comm.mp (Matrix.ext fun i j ↦ ?_)
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  rw [← sum_range_eq_sum_fin (f := fun k ↦ (Nat.stirlingSecond i k : ℤ) * signedStirlingFirst k j)
      i.isLt fun k hk ↦ by simp [Nat.stirlingSecond_eq_zero_of_lt hk],
    sum_stirlingSecond_mul_signedStirlingFirst]
  exact if_congr Fin.val_inj rfl rfl

/-- **Stirling orthogonality**: `∑_{k ≤ n} s(n, k) S(k, m) = δₙₘ` (Stanley, Proposition 1.9.1(a);
Graham–Knuth–Patashnik, (6.31)). -/
theorem sum_signedStirlingFirst_mul_stirlingSecond (n m : ℕ) :
    ∑ k ∈ range (n + 1), signedStirlingFirst n k * Nat.stirlingSecond k m =
      if n = m then 1 else 0 := by
  have h := congrFun (congrFun (signedStirlingFirst_matrix_mul_stirlingSecond_matrix
    (max n m + 1)) ⟨n, by omega⟩) ⟨m, by omega⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Matrix.of_apply, Fin.mk.injEq] at h
  rw [← h, sum_range_eq_sum_fin (N := max n m + 1)
    (f := fun k ↦ signedStirlingFirst n k * Nat.stirlingSecond k m) (by omega)
    fun k hk ↦ by simp [signedStirlingFirst_eq_zero_of_lt hk]]

/-- The orthogonality relation `∑ₖ s(n, k) S(k, m) = δₙₘ` cast to a ring, with the sum over any
range containing `n`. -/
private theorem sum_signedStirlingFirst_mul_stirlingSecond_cast {R : Type*} [Ring R] {n N : ℕ}
    (hn : n ≤ N) (m : ℕ) :
    ∑ j ∈ range (N + 1), (signedStirlingFirst n j : R) * Nat.stirlingSecond j m =
      if n = m then 1 else 0 := by
  have := congrArg (Int.cast : ℤ → R) (sum_signedStirlingFirst_mul_stirlingSecond n m)
  push_cast at this
  rw [← this]
  refine (sum_subset (range_subset_range.mpr (by omega)) fun j _ hj ↦ ?_).symm
  simp only [mem_range, not_lt] at hj
  simp [signedStirlingFirst_eq_zero_of_lt (by omega : n < j)]

/-- **Coordinates in the falling-factorial basis**: over every ring, if
`f = ∑_{k ≤ N} c k · X^(k↓)`, then `c m = ∑_{j ≤ N} [Xʲ] f · S(j, m)` for every `m ≤ N`. In
particular the coordinates of a polynomial in the falling-factorial basis are unique. -/
theorem eq_sum_coeff_mul_stirlingSecond {R : Type*} [Ring R] {N : ℕ} {c : ℕ → R} {f : R[X]}
    (hf : f = ∑ k ∈ range (N + 1), C (c k) * descPochhammer R k) {m : ℕ} (hm : m ≤ N) :
    c m = ∑ j ∈ range (N + 1), f.coeff j * Nat.stirlingSecond j m := by
  simp_rw [hf, finsetSum_coeff, coeff_C_mul, coeff_descPochhammer, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum]
  rw [sum_congr rfl fun k hk ↦ by
    rw [sum_signedStirlingFirst_mul_stirlingSecond_cast (by simpa [Nat.lt_succ_iff] using hk)]]
  simp [hm]

/-- Inversion for a pair of triangles: if `∑_{k ≤ n} u(n, k) v(k, m) = δₙₘ` for `m ≤ n` and
`v(k, j) = 0` for `k < j`, then `bₙ = ∑ₖ v(n, k) aₖ` for all `n` gives
`aₙ = ∑ₖ u(n, k) bₖ` for all `n`. -/
private theorem eq_sum_of_eq_sum_of_triangle {R : Type*} [Ring R] {u v : ℕ → ℕ → R}
    (hv : ∀ k j, k < j → v k j = 0)
    (huv : ∀ n m, m ≤ n → ∑ k ∈ range (n + 1), u n k * v k m = if n = m then 1 else 0)
    {a b : ℕ → R} (h : ∀ n, b n = ∑ k ∈ range (n + 1), v n k * a k) (n : ℕ) :
    a n = ∑ k ∈ range (n + 1), u n k * b k := by
  have hext (k : ℕ) (hk : k ∈ range (n + 1)) :
      ∑ j ∈ range (k + 1), v k j * a j = ∑ j ∈ range (n + 1), v k j * a j := by
    refine sum_subset (range_subset_range.mpr (by simpa using hk)) fun j _ hj ↦ ?_
    rw [hv k j (by simpa using hj), zero_mul]
  simp_rw [h]
  rw [sum_congr rfl fun k hk ↦ by rw [hext k hk]]
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [sum_congr rfl fun j hj ↦ by rw [huv n j (by simpa [Nat.lt_succ_iff] using hj)]]
  simp

/-- **Stirling inversion**: for sequences `a, b` in a ring, `bₙ = ∑ₖ S(n, k) aₖ` for all `n` if
and only if `aₙ = ∑ₖ s(n, k) bₖ` for all `n` (Stanley, Proposition 1.9.1(b), there over a
field). -/
theorem forall_eq_sum_stirlingSecond_iff {R : Type*} [Ring R] (a b : ℕ → R) :
    (∀ n, b n = ∑ k ∈ range (n + 1), (Nat.stirlingSecond n k : R) * a k) ↔
      ∀ n, a n = ∑ k ∈ range (n + 1), (signedStirlingFirst n k : R) * b k := by
  refine ⟨fun h ↦ eq_sum_of_eq_sum_of_triangle (fun k j hkj ↦ ?_) (fun n m _ ↦ ?_) h,
    fun h ↦ eq_sum_of_eq_sum_of_triangle (fun k j hkj ↦ ?_) (fun n m _ ↦ ?_) h⟩
  · rw [Nat.stirlingSecond_eq_zero_of_lt hkj, Nat.cast_zero]
  · exact sum_signedStirlingFirst_mul_stirlingSecond_cast le_rfl m
  · rw [signedStirlingFirst_eq_zero_of_lt hkj, Int.cast_zero]
  · have := congrArg (Int.cast : ℤ → R) (sum_stirlingSecond_mul_signedStirlingFirst n m)
    push_cast at this
    exact this

end TauCeti
