/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Squarefree
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.RingTheory.Polynomial.Monic.Count

/-!
# Quadratic character sums over squarefree polynomials

Let `K` be a finite field with `q` elements and quadratic character `χ`. This file evaluates the
sums of `χ(d(x))`, of `χ(d(x)) ^ 2` and of `χ(d(x)) χ(d(y))` over the monic squarefree polynomials
`d` of a given degree, at points `x ≠ y` of `K`:

* `∑_{deg d = n} χ(d(x))` is `1 - q` for even `n ≥ 2` and `0` for odd `n`;
* `∑_{deg d = n + 2} χ(d(x)) ^ 2 + ∑_{deg d = n + 1} χ(d(x)) ^ 2 = q ^ (n + 2) - q ^ (n + 1)`,
  in every characteristic;
* `∑_{deg d = 2k} χ(d(x)) χ(d(y)) = k + 1 - qk` and
  `∑_{deg d = 2k + 1} χ(d(x)) χ(d(y)) = qk - (k + 1)`.

These are the correlations of the values of a squarefree binary form at the points of `ℙ¹(K)`
which the moments of the Frobenius traces of hyperelliptic curves are made of
(`TauCeti.sum_hyperellipticTrace_sq`).

Each weight `w(d)` above is multiplicative in `d`. Sorting the monic polynomials of degree `n` as
`e ^ 2 * d` with `d` squarefree (`Polynomial.sum_monic_natDegree_eq_sum_mul_sum_squarefree`) gives
`A_n = ∑_{j ≤ n/2} B_j S_{n - 2j}`, where `S`, `A` and `B` sum `w` over the squarefree monic and
over all monic polynomials, and `w ^ 2` over all monic polynomials. The sums `A_n` and `B_j` are
explicit, because the values of a monic polynomial of degree `n` at one point (`n ≥ 1`) or at two
points (`n ≥ 2`) are equidistributed (`Polynomial.sum_monic_natDegree_eq_comp_eval`,
`Polynomial.sum_monic_natDegree_eq_comp_eval_eval`). Since `B` is geometric with ratio `q` from a
small index on, `A_{n+2} - q A_n` involves only two or three values of `S`, which gives a short
recursion for `S`. In the language of generating functions, `∑ S_n u ^ n` is
`(1 - q u²) / (1 - u²)` for the first sum and `(1 - q u²) / ((1 + u) (1 - u²))` for the third.

## Main results

* `Polynomial.sum_quadraticChar_eval_monicSquarefree_of_even`,
  `Polynomial.sum_quadraticChar_eval_monicSquarefree_of_odd`: the sums of `χ(d(x))`.
* `Polynomial.sum_quadraticChar_eval_sq_monicSquarefree_add`: the sums of `χ(d(x)) ^ 2`.
* `Polynomial.sum_quadraticChar_eval_mul_eval_monicSquarefree_two_mul`,
  `Polynomial.sum_quadraticChar_eval_mul_eval_monicSquarefree_two_mul_add_one`: the sums of
  `χ(d(x)) χ(d(y))`.

## References

* J. Bergström, C. Faber, S. Payne, *Polynomial point counts and odd cohomology vanishing on
  moduli spaces of stable curves*, Ann. of Math. 199 (2024), proof of Lemma 5.2.
-/

public section

open Finset

namespace Polynomial

/-- Inverting the weighted square times squarefree decomposition two degrees at a time. If
`A n = ∑_{j ≤ n/2} B j * S (n - 2j)` for all `n` and `B` is geometric with ratio `q` from the index
`m` on, then `A (n + 2) - q A n` only involves `S` in the degrees `n + 2, n, …, n + 2 - 2m`. -/
private theorem sub_mul_eq_of_eq_sum {R : Type*} [CommRing R] {A B S : ℕ → R} {q : R} {m : ℕ}
    (hA : ∀ n, A n = ∑ j ∈ range (n / 2 + 1), B j * S (n - 2 * j))
    (hB : ∀ j, m ≤ j → B (j + 1) = q * B j) {n : ℕ} (hn : 2 * m ≤ n + 2) :
    A (n + 2) - q * A n =
      B 0 * S (n + 2) + ∑ j ∈ range m, (B (j + 1) - q * B j) * S (n - 2 * j) := by
  rw [hA, hA, show (n + 2) / 2 + 1 = n / 2 + 1 + 1 by omega, sum_range_succ', mul_sum,
    Nat.mul_zero, Nat.sub_zero, add_sub_right_comm, ← sum_sub_distrib, add_comm]
  congr 1
  refine (sum_subset (range_subset_range.2 (by omega)) fun j _ hjm ↦ ?_).symm.trans
    (sum_congr rfl fun j _ ↦ ?_)
  · rw [hB j (by simpa using hjm), show n + 2 - 2 * (j + 1) = n - 2 * j by omega]
    ring
  · rw [show n + 2 - 2 * (j + 1) = n - 2 * j by omega]
    ring

section Finite

variable {K : Type*} [Field K] [Finite K] {M : Type*} [AddCommMonoid M]

/-- The only monic polynomial of degree `0` is `1`. -/
private theorem sum_monic_natDegree_zero (φ : K[X] → M) :
    ∑ g ∈ (finite_setOf_monic_natDegree_eq K 0).toFinset, φ g = φ 1 := by
  rw [show (finite_setOf_monic_natDegree_eq K 0).toFinset = {1} by
    ext g
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_singleton]
    exact ⟨fun h ↦ h.1.natDegree_eq_zero.1 h.2, by rintro rfl; simp⟩, sum_singleton]

/-- The only monic squarefree polynomial of degree `0` is `1`. -/
private theorem sum_monicSquarefree_zero (φ : K[X] → M) :
    ∑ d ∈ (finite_monicSquarefreePolysOfDegree K 0).toFinset, φ d = φ 1 := by
  rw [show (finite_monicSquarefreePolysOfDegree K 0).toFinset = {1} by ext; simp, sum_singleton]

end Finite

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The multiplicative weight `g ↦ χ(g(x))` on `K[X]`, for `χ` the quadratic character. -/
private noncomputable def quadraticCharEval (x : K) : K[X] →* ℤ :=
  (quadraticChar K).toMonoidHom.comp (evalRingHom x).toMonoidHom

private theorem quadraticCharEval_apply (x : K) (g : K[X]) :
    quadraticCharEval x g = quadraticChar K (g.eval x) := (rfl)

/-- The sums of `χ(d(x))` over the monic squarefree polynomials of degrees `2k + 1` and
`2k + 2`. -/
private theorem sum_quadraticChar_eval_monicSquarefree_aux (hK : ringChar K ≠ 2) (x : K)
    (k : ℕ) :
    ∑ d ∈ (finite_monicSquarefreePolysOfDegree K (2 * k + 1)).toFinset,
        quadraticChar K (d.eval x) = 0 ∧
      ∑ d ∈ (finite_monicSquarefreePolysOfDegree K (2 * k + 2)).toFinset,
        quadraticChar K (d.eval x) = 1 - Fintype.card K := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℤ, ∀ n, ∑ d ∈ (finite_monicSquarefreePolysOfDegree K n).toFinset,
      quadraticChar K (d.eval x) = S n := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℤ, ∀ n, ∑ g ∈ (finite_setOf_monic_natDegree_eq K n).toFinset,
      quadraticChar K (g.eval x) = A n := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℤ, ∀ n, ∑ g ∈ (finite_setOf_monic_natDegree_eq K n).toFinset,
      quadraticChar K (g.eval x) ^ 2 = B n := ⟨_, fun _ ↦ rfl⟩
  have hdec (n : ℕ) : A n = ∑ j ∈ range (n / 2 + 1), B j * S (n - 2 * j) := by
    simpa only [quadraticCharEval_apply, hA, hB, hS] using
      sum_monic_natDegree_eq_sum_mul_sum_squarefree (quadraticCharEval x) n
  have hA0 : A 0 = 1 := by rw [← hA, sum_monic_natDegree_zero, eval_one, map_one]
  have hA1 (n : ℕ) : A (n + 1) = 0 := by
    rw [← hA, sum_monic_natDegree_eq_comp_eval (by omega) x (quadraticChar K ·),
      quadraticChar_sum_zero hK, smul_zero]
  have hB0 : B 0 = 1 := by rw [← hB, sum_monic_natDegree_zero, eval_one, map_one, one_pow]
  have hB1 (n : ℕ) : B (n + 1) = Fintype.card K ^ n * (Fintype.card K - 1) := by
    rw [← hB, sum_monic_natDegree_eq_comp_eval (by omega) x (quadraticChar K · ^ 2),
      TauCeti.sum_quadraticChar_sq, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow]
  -- `B` is geometric from the index `1` on, so `S (n + 2) - S n = A (n + 2) - q A n`.
  have hrec (n : ℕ) : S (n + 2) = S n + A (n + 2) - Fintype.card K * A n := by
    have h := sub_mul_eq_of_eq_sum (q := (Fintype.card K : ℤ)) (m := 1) hdec (fun j hj ↦ by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [hB1, hB1]
      ring) (n := n) (by omega)
    rw [sum_range_one, hB0, hB1] at h
    simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul] at h
    linear_combination -h
  have hS0 : S 0 = 1 := by rw [← hS, sum_monicSquarefree_zero, eval_one, map_one]
  have hS1 : S 1 = 0 := by simpa [hA1, hB0] using (hdec 1).symm
  rw [hS, hS]
  induction k with
  | zero => exact ⟨hS1, by rw [hrec, hS0, hA1, hA0]; ring⟩
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by ring,
      hrec, hrec, ih.1, ih.2, hA1, hA1, hA1, hA1]
    exact ⟨by ring, by ring⟩

/-- **Sum of `χ(d(x))` over squarefree polynomials of even degree.** Over a finite field `K` of odd
characteristic with `q` elements, the quadratic character of the value at `x` sums to `1 - q` over
the monic squarefree polynomials of each even degree `n ≥ 2`. -/
theorem sum_quadraticChar_eval_monicSquarefree_of_even (hK : ringChar K ≠ 2) (x : K) {n : ℕ}
    (hn : Even n) (hn0 : n ≠ 0) :
    ∑ d ∈ (finite_monicSquarefreePolysOfDegree K n).toFinset, quadraticChar K (d.eval x) =
      1 - Fintype.card K := by
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.2 (by omega : k ≠ 0))
  rw [show k + 1 + (k + 1) = 2 * k + 2 by ring]
  exact (sum_quadraticChar_eval_monicSquarefree_aux hK x k).2

/-- **Sum of `χ(d(x))` over squarefree polynomials of odd degree.** Over a finite field `K` of odd
characteristic, the quadratic character of the value at `x` sums to `0` over the monic squarefree
polynomials of each odd degree. -/
theorem sum_quadraticChar_eval_monicSquarefree_of_odd (hK : ringChar K ≠ 2) (x : K) {n : ℕ}
    (hn : Odd n) :
    ∑ d ∈ (finite_monicSquarefreePolysOfDegree K n).toFinset, quadraticChar K (d.eval x) = 0 := by
  obtain ⟨k, rfl⟩ := hn
  exact (sum_quadraticChar_eval_monicSquarefree_aux hK x k).1

/-- **Squarefree polynomials not vanishing at a point.** Over a finite field `K` with `q`
elements, for `x : K`, the sums of `χ(d(x)) ^ 2`, which is `1` when `d(x) ≠ 0` and `0` otherwise,
over the monic squarefree polynomials `d` of degrees `n + 2` and `n + 1` add up to
`q ^ (n + 2) - q ^ (n + 1)`, the number of monic squarefree polynomials of degree `n + 2`. -/
theorem sum_quadraticChar_eval_sq_monicSquarefree_add (x : K) (n : ℕ) :
    ∑ d ∈ (finite_monicSquarefreePolysOfDegree K (n + 2)).toFinset,
        quadraticChar K (d.eval x) ^ 2 +
      ∑ d ∈ (finite_monicSquarefreePolysOfDegree K (n + 1)).toFinset,
        quadraticChar K (d.eval x) ^ 2 =
      (Fintype.card K : ℤ) ^ (n + 2) - Fintype.card K ^ (n + 1) := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℤ, ∀ n, ∑ d ∈ (finite_monicSquarefreePolysOfDegree K n).toFinset,
      quadraticChar K (d.eval x) ^ 2 = S n := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℤ, ∀ n, ∑ g ∈ (finite_setOf_monic_natDegree_eq K n).toFinset,
      quadraticChar K (g.eval x) ^ 2 = A n := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℤ, ∀ n, ∑ g ∈ (finite_setOf_monic_natDegree_eq K n).toFinset,
      (quadraticChar K (g.eval x) ^ 2) ^ 2 = B n := ⟨_, fun _ ↦ rfl⟩
  have hdec (n : ℕ) : A n = ∑ j ∈ range (n / 2 + 1), B j * S (n - 2 * j) := by
    have h :=
      sum_monic_natDegree_eq_sum_mul_sum_squarefree (quadraticCharEval x * quadraticCharEval x) n
    simp only [MonoidHom.mul_apply, quadraticCharEval_apply] at h
    simpa only [← sq, hA, hB, hS] using h
  have hA0 : A 0 = 1 := by rw [← hA, sum_monic_natDegree_zero, eval_one, map_one, one_pow]
  have hA1 (n : ℕ) : A (n + 1) = Fintype.card K ^ n * (Fintype.card K - 1) := by
    rw [← hA, sum_monic_natDegree_eq_comp_eval (by omega) x (quadraticChar K · ^ 2),
      TauCeti.sum_quadraticChar_sq, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow]
  have hB0 : B 0 = 1 := by rw [← hB, sum_monic_natDegree_zero, eval_one, map_one]; norm_num
  have hB1 (n : ℕ) : B (n + 1) = Fintype.card K ^ n * (Fintype.card K - 1) := by
    rw [← hB, sum_monic_natDegree_eq_comp_eval (by omega) x fun s ↦ (quadraticChar K s ^ 2) ^ 2]
    -- `χ(s) ^ 2` is `0` or `1`, so it is idempotent.
    simp_rw [fun s : K ↦ show (quadraticChar K s ^ 2) ^ 2 = quadraticChar K s ^ 2 by
      rcases eq_or_ne s 0 with rfl | hs
      · simp
      · rw [quadraticChar_sq_one hs, one_pow]]
    rw [TauCeti.sum_quadraticChar_sq, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow]
  -- As for the sums of `χ(d(x))`, `S (n + 2) - S n = A (n + 2) - q A n`.
  have hrec (n : ℕ) : S (n + 2) = S n + A (n + 2) - Fintype.card K * A n := by
    have h := sub_mul_eq_of_eq_sum (q := (Fintype.card K : ℤ)) (m := 1) hdec (fun j hj ↦ by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [hB1, hB1]
      ring) (n := n) (by omega)
    rw [sum_range_one, hB0, hB1] at h
    simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul] at h
    linear_combination -h
  have hS0 : S 0 = 1 := by rw [← hS, sum_monicSquarefree_zero, eval_one, map_one, one_pow]
  have hS1 : S 1 = Fintype.card K - 1 := by simpa [hA1, hB0] using (hdec 1).symm
  rw [hS, hS]
  -- Induct on `n` two degrees at a time.
  suffices h : ∀ n, S (n + 2) + S (n + 1) = (Fintype.card K : ℤ) ^ (n + 2) -
      Fintype.card K ^ (n + 1) ∧ S (n + 3) + S (n + 2) = (Fintype.card K : ℤ) ^ (n + 3) -
        Fintype.card K ^ (n + 2) from (h n).1
  intro n
  induction n with
  | zero =>
    rw [hrec 1, hrec 0, hS1, hS0, hA1, hA1, hA1, hA0]
    exact ⟨by ring, by ring⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [hrec (n + 2), hrec (n + 1), hA1, hA1, hA1, hA1]
    linear_combination ih.1

/-- The sum of `(χ(s) χ(s + c)) ^ 2` over `s`, which counts the `s ∉ {0, -c}`, is `q - 2` for
`c ≠ 0`. -/
private theorem sum_sq_quadraticChar_mul_quadraticChar_add {c : K} (hc : c ≠ 0) :
    ∑ s : K, (quadraticChar K s * quadraticChar K (s + c)) ^ 2 = Fintype.card K - 2 := by
  have h (s : K) : (quadraticChar K s * quadraticChar K (s + c)) ^ 2 =
      1 - (if s = 0 then 1 else 0) - (if s = -c then 1 else 0) := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp [hc]
    rcases eq_or_ne s (-c) with rfl | hs'
    · simp [hc]
    rw [mul_pow, quadraticChar_sq_one hs,
      quadraticChar_sq_one (by rwa [ne_eq, add_eq_zero_iff_eq_neg])]
    simp [hs, hs']
  simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  simp only [ite_true]
  ring

omit [DecidableEq K] in
/-- A monic linear polynomial takes at `y` its value at `x` plus `y - x`, and its value at `x` runs
once through `K`. -/
private theorem sum_monic_natDegree_one_comp_eval_eval {M : Type*} [AddCommMonoid M] (x y : K)
    (φ : K → K → M) :
    ∑ g ∈ (finite_setOf_monic_natDegree_eq K 1).toFinset, φ (g.eval x) (g.eval y) =
      ∑ s, φ s (s + (y - x)) := by
  rw [← one_smul ℕ (∑ s, φ s (s + (y - x))), ← pow_zero (Fintype.card K),
    ← sum_monic_natDegree_eq_comp_eval le_rfl x fun s ↦ φ s (s + (y - x))]
  refine sum_congr rfl fun g hg ↦ ?_
  obtain ⟨hm, hd⟩ := (Set.Finite.mem_toFinset _).1 hg
  rw [hm.eq_X_add_C hd]
  simp only [eval_add, eval_X, eval_C]
  ring_nf

/-- The solution of `S (n + 4) = 2 S (n + 2) - S n` with initial values `1, -1, 2 - q, q - 2`:
`S (2k) = k + 1 - qk` and `S (2k + 1) = qk - (k + 1)`. -/
private theorem eq_of_add_four_eq {S : ℕ → ℤ} {q : ℤ} (h0 : S 0 = 1) (h1 : S 1 = -1)
    (h2 : S 2 = 2 - q) (h3 : S 3 = q - 2) (hrec : ∀ n, S (n + 4) = 2 * S (n + 2) - S n) (k : ℕ) :
    S (2 * k) = k + 1 - q * k ∧ S (2 * k + 1) = q * k - (k + 1) := by
  -- Induct on `k`, carrying the closed forms in degrees `2k, …, 2k + 3`.
  suffices h : ∀ k : ℕ, (S (2 * k) = k + 1 - q * k ∧ S (2 * k + 1) = q * k - (k + 1)) ∧
      S (2 * k + 2) = k + 2 - q * (k + 1) ∧ S (2 * k + 3) = q * (k + 1) - (k + 2) from (h k).1
  intro k
  induction k with
  | zero => simp [h0, h1, h2, h3]
  | succ k ih =>
    refine ⟨by push_cast; exact ⟨by linear_combination ih.2.1, by linear_combination ih.2.2⟩, ?_⟩
    rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring, show 2 * (k + 1) + 3 = 2 * k + 1 + 4 by ring,
      hrec, hrec, show 2 * k + 1 + 2 = 2 * k + 3 by ring, ih.1.1, ih.1.2, ih.2.1, ih.2.2]
    push_cast
    exact ⟨by ring, by ring⟩

/-- The closed forms of the sums of `χ(d(x)) χ(d(y))` over the monic squarefree polynomials of
degrees `2k` and `2k + 1`. -/
private theorem sum_quadraticChar_eval_mul_eval_monicSquarefree_aux (hK : ringChar K ≠ 2)
    {x y : K} (hxy : x ≠ y) (k : ℕ) :
    ∑ d ∈ (finite_monicSquarefreePolysOfDegree K (2 * k)).toFinset,
        quadraticChar K (d.eval x) * quadraticChar K (d.eval y) =
        k + 1 - Fintype.card K * k ∧
      ∑ d ∈ (finite_monicSquarefreePolysOfDegree K (2 * k + 1)).toFinset,
        quadraticChar K (d.eval x) * quadraticChar K (d.eval y) =
        Fintype.card K * k - (k + 1) := by
  set q : ℤ := (Fintype.card K : ℤ) with hq
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℤ, ∀ n, ∑ d ∈ (finite_monicSquarefreePolysOfDegree K n).toFinset,
      quadraticChar K (d.eval x) * quadraticChar K (d.eval y) = S n := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℤ, ∀ n, ∑ g ∈ (finite_setOf_monic_natDegree_eq K n).toFinset,
      quadraticChar K (g.eval x) * quadraticChar K (g.eval y) = A n := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℤ, ∀ n, ∑ g ∈ (finite_setOf_monic_natDegree_eq K n).toFinset,
      (quadraticChar K (g.eval x) * quadraticChar K (g.eval y)) ^ 2 = B n := ⟨_, fun _ ↦ rfl⟩
  have hdec (n : ℕ) : A n = ∑ j ∈ range (n / 2 + 1), B j * S (n - 2 * j) := by
    simpa only [MonoidHom.mul_apply, quadraticCharEval_apply, hA, hB, hS] using
      sum_monic_natDegree_eq_sum_mul_sum_squarefree (quadraticCharEval x * quadraticCharEval y) n
  have hA1 : A 1 = -1 := by
    rw [← hA, sum_monic_natDegree_one_comp_eval_eval x y
      fun s t ↦ quadraticChar K s * quadraticChar K t]
    simpa [sub_eq_zero, eq_comm, hxy] using TauCeti.sum_quadraticChar_add_mul_add hK 0 (y - x)
  have hA2 (n : ℕ) : A (n + 2) = 0 := by
    rw [← hA, sum_monic_natDegree_eq_comp_eval_eval (by omega) hxy
      fun s t ↦ quadraticChar K s * quadraticChar K t]
    simp only [← mul_sum, ← sum_mul, quadraticChar_sum_zero hK, zero_mul, smul_zero]
  have hB0 : B 0 = 1 := by rw [← hB, sum_monic_natDegree_zero, eval_one, map_one]; norm_num
  have hB1 : B 1 = q - 2 := by
    rw [← hB, sum_monic_natDegree_one_comp_eval_eval x y
      fun s t ↦ (quadraticChar K s * quadraticChar K t) ^ 2]
    exact sum_sq_quadraticChar_mul_quadraticChar_add (sub_ne_zero.2 hxy.symm)
  have hB2 (n : ℕ) : B (n + 2) = q ^ n * (q - 1) ^ 2 := by
    rw [← hB, sum_monic_natDegree_eq_comp_eval_eval (by omega) hxy
      fun s t ↦ (quadraticChar K s * quadraticChar K t) ^ 2]
    simp only [mul_pow, ← mul_sum, ← sum_mul, TauCeti.sum_quadraticChar_sq, Nat.add_sub_cancel,
      nsmul_eq_mul, Nat.cast_pow, hq]
    ring
  -- `B` is geometric from the index `2` on, so `S (n + 4) - 2 S (n + 2) + S n` vanishes.
  have hrec (n : ℕ) : S (n + 4) = 2 * S (n + 2) - S n := by
    have h := sub_mul_eq_of_eq_sum (q := q) (m := 2) hdec (fun j hj ↦ by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [show i + 2 + 1 = i + 1 + 2 by ring, hB2, hB2]
      ring) (n := n + 2) (by omega)
    rw [hA2, hA2, sum_range_succ, sum_range_one, hB0, zero_add, hB1, show 1 + 1 = 0 + 2 from rfl,
      hB2] at h
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.mul_one, Nat.add_sub_cancel] at h
    linear_combination -h
  have hS0 : S 0 = 1 := by rw [← hS, sum_monicSquarefree_zero]; simp
  have hS1 : S 1 = -1 := by simpa [hA1, hB0] using (hdec 1).symm
  have hS2 : S 2 = 2 - q := by
    have h : 0 = S 2 + (q - 2) := by
      simpa [sum_range_succ, hB0, hB1, hS0] using (hA2 0).symm.trans (hdec 2)
    linear_combination -h
  have hS3 : S 3 = q - 2 := by
    have h : 0 = S 3 + (q - 2) * -1 := by
      simpa [sum_range_succ, hB0, hB1, hS1] using (hA2 1).symm.trans (hdec 3)
    linear_combination -h
  simpa only [hS] using eq_of_add_four_eq hS0 hS1 hS2 hS3 hrec k

/-- **Correlation of `χ(d(x))` and `χ(d(y))` in even degree.** Over a finite field `K` of odd
characteristic with `q` elements, for `x ≠ y`, the products `χ(d(x)) χ(d(y))` sum to `k + 1 - qk`
over the monic squarefree polynomials `d` of degree `2k`. -/
theorem sum_quadraticChar_eval_mul_eval_monicSquarefree_two_mul (hK : ringChar K ≠ 2) {x y : K}
    (hxy : x ≠ y) (k : ℕ) :
    ∑ d ∈ (finite_monicSquarefreePolysOfDegree K (2 * k)).toFinset,
        quadraticChar K (d.eval x) * quadraticChar K (d.eval y) =
      k + 1 - Fintype.card K * k :=
  (sum_quadraticChar_eval_mul_eval_monicSquarefree_aux hK hxy k).1

/-- **Correlation of `χ(d(x))` and `χ(d(y))` in odd degree.** Over a finite field `K` of odd
characteristic with `q` elements, for `x ≠ y`, the products `χ(d(x)) χ(d(y))` sum to `qk - (k + 1)`
over the monic squarefree polynomials `d` of degree `2k + 1`. -/
theorem sum_quadraticChar_eval_mul_eval_monicSquarefree_two_mul_add_one (hK : ringChar K ≠ 2)
    {x y : K} (hxy : x ≠ y) (k : ℕ) :
    ∑ d ∈ (finite_monicSquarefreePolysOfDegree K (2 * k + 1)).toFinset,
        quadraticChar K (d.eval x) * quadraticChar K (d.eval y) =
      Fintype.card K * k - (k + 1) :=
  (sum_quadraticChar_eval_mul_eval_monicSquarefree_aux hK hxy k).2

end Polynomial
