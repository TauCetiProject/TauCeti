/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Factorial.Basic

/-!
# Coefficients of polynomials with a degree bound

Multiplication by `X ^ l` shifts a polynomial's coefficients by `l`. When its degree is
bounded by `n`, the shifted coefficients vanish outside the window from `l` to `l + n`.
This identity identifies bounded coefficient rows with coefficients of shifted polynomials.
Such a polynomial is determined by its coefficients indexed by `Fin (n + 1)`:
`Polynomial.eq_of_natDegree_le_of_coeff_fin_eq`. An integer polynomial is also determined by
intervals, in any preordered type with integer casts, that contain its coefficients and no other
integers: `Polynomial.eq_of_coeff_mem_Icc`.

If `p` has smaller degree than `q`, then the largest degree at which the coefficients of `p` and
`q` differ is the degree of `q`, where `p` has coefficient `0`.
`Polynomial.exists_coeff_iff_of_degree_lt` records this in the form in which it decides a
lexicographic comparison of coefficient sequences, starting from the top degree.

For `p > 0`, multiplying `(B * X ^ (p * m)).coeff j` or `(B * (X ^ p + C p * A) ^ h).coeff j` by
`j!` produces a multiple of `p ^ m` or `p ^ h` (`Polynomial.pow_dvd_factorial_mul_coeff_mul_X_pow`
and `Polynomial.pow_dvd_factorial_mul_coeff_mul_X_pow_add_C_mul`).

Over an ordered semiring, products of polynomials with nonnegative coefficients retain
nonnegative coefficients (`Polynomial.coeff_mul_nonneg`), and multiplying on the right by a
polynomial with nonnegative coefficients and constant term at least `1` does not decrease any
coefficient (`Polynomial.coeff_le_coeff_mul`).

For a bivariate polynomial `P : R[X][X]`, every coefficient `(P.coeff j).coeff i` is either zero
or lies in the finite union `P.support.biUnion fun j ↦ (P.coeff j).coeffs`
(`Polynomial.coeff_eq_zero_or_mem_biUnion_coeffs`).

We also record basic nonvanishing facts for coefficients: a polynomial with a nonzero coefficient is
nonzero (`Polynomial.ne_zero_of_coeff_ne_zero`), and any divisor of a polynomial with nonzero
constant term has nonzero constant term (`Polynomial.coeff_zero_ne_zero_of_dvd`). The coefficients
of a nonzero integer polynomial have sum of squares at least `1`
(`Polynomial.one_le_sum_coeff_sq`).

A nonzero coefficient of a bilinear sum `∑ x, ∑ y, c x * d y * coef x y`, over the supports of
polynomial-valued finitely supported functions `c` and `d`, comes from nonzero coefficients of
`c x`, `d y` and `coef x y` whose degrees add up
(`Polynomial.exists_coeff_ne_zero_of_coeff_finsuppSum_finsuppSum_mul_ne_zero`).

Comparing the coefficients of `X³` and `X²` shows that the polynomials
`X⁴ + a X³ + b X² - a X + 1` are distinct for distinct `(a, b)`
(`TauCeti.injective_X_pow_four_add_C_mul_X_pow_three_add_C_mul_X_sq_sub_C_mul_X_add_one`).
-/

public section

namespace Polynomial

/-- The coefficients of the quadratic `X² - b X + c`. -/
theorem coeff_X_sq_sub_C_mul_X_add_C {R : Type*} [Ring R] (b c : R) (i : ℕ) :
    (X ^ 2 - C b * X + C c : R[X]).coeff i =
      if i = 0 then c else if i = 1 then -b else if i = 2 then 1 else 0 := by
  rw [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
  rcases i with _ | _ | _ | i <;> simp

/-- The quadratic `X² - b X + c` is monic. -/
theorem monic_X_sq_sub_C_mul_X_add_C {R : Type*} [Ring R] (b c : R) :
    (X ^ 2 - C b * X + C c : R[X]).Monic := by
  monicity!

/-- The quadratic `X² - b X - c` is monic. -/
theorem monic_X_sq_sub_C_mul_X_sub_C {R : Type*} [Ring R] (b c : R) :
    (X ^ 2 - C b * X - C c : R[X]).Monic := by
  monicity!

/-- Over a nontrivial ring, the quadratic `X² - b X - c` has degree two. -/
theorem natDegree_X_sq_sub_C_mul_X_sub_C {R : Type*} [Ring R] [Nontrivial R] (b c : R) :
    (X ^ 2 - C b * X - C c : R[X]).natDegree = 2 := by
  compute_degree!

/-- The coefficients of `X ^ l * p` vanish outside the window from `l` to `l + n`
when `p.natDegree ≤ n`. -/
theorem coeff_X_pow_mul_of_natDegree_le {R : Type*} [Semiring R]
    {p : R[X]} {n : ℕ} (hp : p.natDegree ≤ n) (l d : ℕ) :
    (X ^ l * p).coeff d = if l ≤ d ∧ d ≤ l + n then p.coeff (d - l) else 0 := by
  grind [coeff_X_pow_mul', coeff_eq_zero_of_natDegree_lt]

/-- Two polynomials of degree at most `n` are equal once their coefficients agree at every
index `i : Fin (n + 1)`. -/
theorem eq_of_natDegree_le_of_coeff_fin_eq {R : Type*} [Semiring R] {p q : R[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (h : ∀ i : Fin (n + 1), p.coeff i = q.coeff i) :
    p = q :=
  (ext_iff_natDegree_le hp hq).2 fun k hk => h ⟨k, Nat.lt_succ_of_le hk⟩

/-- **Recovery from coefficient intervals.** Let `P` and `Q` be integer polynomials and, for each
`k ≤ max P.natDegree Q.natDegree`, let `[l k, u k]` be an interval (in a preordered type with
integer casts) that contains `Q.coeff k` and contains no integer other than `P.coeff k`. Then
`P = Q`.

The hypothesis is on the exact coefficient `Q.coeff k`, not on an approximation to it; the width
of the intervals plays no role beyond the uniqueness of the integer they contain. -/
theorem eq_of_coeff_mem_Icc {α : Type*} [IntCast α] [Preorder α] {P Q : ℤ[X]} {l u : ℕ → α}
    (hQ : ∀ k ≤ max P.natDegree Q.natDegree, (Q.coeff k : α) ∈ Set.Icc (l k) (u k))
    (hP : ∀ k ≤ max P.natDegree Q.natDegree, ∀ m : ℤ, (m : α) ∈ Set.Icc (l k) (u k) →
      m = P.coeff k) :
    P = Q :=
  (ext_iff_natDegree_le (le_max_left _ _) (le_max_right _ _)).2 fun k hk ↦
    (hP k hk _ (hQ k hk)).symm

/-- If `p` has smaller degree than `q`, then the largest degree at which `p` and `q` differ is the
degree of `q`, where `p` has coefficient `0`. So for an irreflexive relation `r`, there is a
degree `i` above which `p` and `q` agree and with `r (p.coeff i) (q.coeff i)` exactly when
`r 0 q.leadingCoeff`. -/
theorem exists_coeff_iff_of_degree_lt {R : Type*} [Semiring R] {r : R → R → Prop}
    (hr : ∀ a, ¬ r a a) {p q : R[X]} (h : p.degree < q.degree) :
    (∃ i, (∀ j, i < j → p.coeff j = q.coeff j) ∧ r (p.coeff i) (q.coeff i)) ↔
      r 0 q.leadingCoeff := by
  have hp := coeff_natDegree_eq_zero_of_degree_lt h
  have hpq (j : ℕ) (hj : q.natDegree < j) : p.coeff j = q.coeff j := by
    rw [coeff_eq_zero_of_natDegree_lt hj, coeff_eq_zero_of_degree_lt
      (h.trans_le (degree_le_natDegree.trans (by exact_mod_cast hj.le)))]
  refine ⟨fun ⟨i, hi, hpqi⟩ ↦ ?_, fun hq ↦ ⟨_, hpq, by rwa [hp, coeff_natDegree]⟩⟩
  rcases lt_trichotomy i q.natDegree with hlt | rfl | hgt
  · -- Otherwise `p` and `q` agree at the degree of `q`, where `p` vanishes and `q` does not.
    exact absurd (by rw [← coeff_natDegree, ← hi _ hlt, hp])
      (leadingCoeff_ne_zero.2 (ne_zero_of_degree_gt h))
  · rwa [hp, coeff_natDegree] at hpqi
  · rw [hpq i hgt] at hpqi
    exact absurd hpqi (hr _)

/-- If `0 < p`, then `(p : R) ^ m` divides `(j.factorial : R) * (B * X ^ (p * m)).coeff j`
over any semiring `R`. -/
theorem pow_dvd_factorial_mul_coeff_mul_X_pow {R : Type*} [Semiring R]
    {p : ℕ} (hp : 0 < p) (m j : ℕ) (B : R[X]) :
    (p : R) ^ m ∣ (j.factorial : R) * (B * X ^ (p * m)).coeff j := by
  rcases lt_or_ge j (p * m) with hlt | hge
  · simp only [coeff_mul_X_pow', not_le.mpr hlt, ↓reduceIte, mul_zero, dvd_zero]
  · obtain ⟨q_fac, hq_fac⟩ := Nat.pow_dvd_factorial_of_mul_le hp hge
    have hcast : (j.factorial : R) = (p : R) ^ m * (q_fac : R) := by
      rw [hq_fac, Nat.cast_mul, Nat.cast_pow]
    rw [hcast, mul_assoc]
    exact dvd_mul_right _ _

/-- If `0 < p`, then `(p : R) ^ h` divides
`(j.factorial : R) * (B * (X ^ p + C (p : R) * A) ^ h).coeff j` over any commutative semiring
`R`. -/
theorem pow_dvd_factorial_mul_coeff_mul_X_pow_add_C_mul {R : Type*} [CommSemiring R]
    {p : ℕ} (hp : 0 < p) (h j : ℕ) (B A : R[X]) :
    (p : R) ^ h ∣ (j.factorial : R) * (B * (X ^ p + C (p : R) * A) ^ h).coeff j := by
  rw [(Commute.all (X ^ p : R[X]) (C (p : R) * A)).add_pow h, Finset.mul_sum,
    finsetSum_coeff, Finset.mul_sum]
  refine Finset.dvd_sum fun m hm ↦ ?_
  have hm_le : m ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  set B' : R[X] := B * A ^ (h - m) * (h.choose m : R[X])
  have hterm : B * ((X ^ p) ^ m * (C (p : R) * A) ^ (h - m) * (h.choose m : R[X])) =
      C ((p : R) ^ (h - m)) * (B' * X ^ (p * m)) := by
    rw [mul_pow, ← C_pow, ← pow_mul]
    dsimp only [B']
    ring
  rw [hterm, coeff_C_mul, mul_left_comm]
  conv_lhs => rw [← Nat.sub_add_cancel hm_le, pow_add]
  exact mul_dvd_mul_left _ (pow_dvd_factorial_mul_coeff_mul_X_pow hp m j B')

/-- The product of two polynomials with nonnegative coefficients has nonnegative coefficients. -/
theorem coeff_mul_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {p q : R[X]} (hp : ∀ d, 0 ≤ p.coeff d) (hq : ∀ d, 0 ≤ q.coeff d) (d : ℕ) :
    0 ≤ (p * q).coeff d := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hp _) (hq _)

/-- Multiplying a polynomial with nonnegative coefficients on the right by a polynomial with
nonnegative coefficients and constant term at least `1` does not decrease any coefficient. -/
theorem coeff_le_coeff_mul {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {p q : R[X]} (hp : ∀ d, 0 ≤ p.coeff d) (hq : ∀ d, 0 ≤ q.coeff d) (hq0 : 1 ≤ q.coeff 0)
    (d : ℕ) : p.coeff d ≤ (p * q).coeff d := by
  rw [coeff_mul]
  calc p.coeff d ≤ p.coeff d * q.coeff 0 := le_mul_of_one_le_right (hp d) hq0
    _ ≤ ∑ x ∈ Finset.antidiagonal d, p.coeff x.1 * q.coeff x.2 :=
      Finset.single_le_sum (f := fun x : ℕ × ℕ ↦ p.coeff x.1 * q.coeff x.2)
        (a := (d, 0)) (fun x _ ↦ mul_nonneg (hp x.1) (hq x.2))
        (Finset.mem_antidiagonal.mpr (add_zero d))

/-- Every coefficient `(P.coeff j).coeff i` of a bivariate polynomial `P : R[X][X]` is either `0`
or belongs to the finite set `P.support.biUnion fun j ↦ (P.coeff j).coeffs`. -/
theorem coeff_eq_zero_or_mem_biUnion_coeffs {R : Type*} [Semiring R] [DecidableEq R]
    (P : R[X][X]) (j i : ℕ) :
    (P.coeff j).coeff i = 0 ∨
      (P.coeff j).coeff i ∈ P.support.biUnion fun j ↦ (P.coeff j).coeffs := by
  by_cases hj : j ∈ P.support
  · by_cases hi : (P.coeff j).coeff i = 0
    · exact Or.inl hi
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨j, hj, Polynomial.coeff_mem_coeffs hi⟩)
  · simp [Polynomial.notMem_support_iff.mp hj]

/-- A polynomial with a nonzero coefficient is nonzero. -/
theorem ne_zero_of_coeff_ne_zero {R : Type*} [Semiring R] {p : R[X]} {n : ℕ}
    (h : p.coeff n ≠ 0) : p ≠ 0 :=
  support_nonempty.mp ⟨n, mem_support_iff.mpr h⟩

/-- Any divisor of a polynomial with nonzero constant term has nonzero constant term. -/
theorem coeff_zero_ne_zero_of_dvd {R : Type*} [Semiring R] {p q : R[X]}
    (hdvd : p ∣ q) (hq : q.coeff 0 ≠ 0) : p.coeff 0 ≠ 0 := by
  obtain ⟨r, rfl⟩ := hdvd
  exact left_ne_zero_of_mul (by rwa [← mul_coeff_zero])

/-- A nonzero integer polynomial `f` has `∑ᵢ fᵢ² ≥ 1`. -/
theorem one_le_sum_coeff_sq {f : ℤ[X]} (hf : f ≠ 0) :
    1 ≤ ∑ i ∈ f.support, f.coeff i ^ 2 :=
  Int.add_one_le_iff.2 <| Finset.sum_pos
    (fun _ hi ↦ sq_pos_of_ne_zero (mem_support_iff.1 hi)) (support_nonempty.2 hf)

/-- A nonzero coefficient of `X ^ m` in the bilinear sum `∑ x, ∑ y, c x * d y * coef x y`, over the
supports of polynomial-valued finitely supported functions `c` and `d`, with matrix coefficients
`coef x y` comes from nonzero coefficients of `X ^ i` in `c x`, `X ^ j` in `d y` and `X ^ l` in
`coef x y` with `i + j + l = m`. -/
theorem exists_coeff_ne_zero_of_coeff_finsuppSum_finsuppSum_mul_ne_zero {R α β : Type*}
    [Semiring R] {coef : α → β → R[X]} {c : α →₀ R[X]} {d : β →₀ R[X]} {m : ℕ}
    (h : (c.sum fun x a => d.sum fun y b => a * b * coef x y).coeff m ≠ 0) :
    ∃ x y i j l, (c x).coeff i ≠ 0 ∧ (d y).coeff j ≠ 0 ∧ (coef x y).coeff l ≠ 0 ∧
      i + j + l = m := by
  rw [Finsupp.sum, finsetSum_coeff] at h
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.sum, finsetSum_coeff] at hx
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  rw [coeff_mul] at hy
  obtain ⟨⟨k, l⟩, hkl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rw [coeff_mul] at hne
  obtain ⟨⟨i, j⟩, hij, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hne)
  rw [Finset.mem_antidiagonal] at hkl hij
  exact ⟨x, y, i, j, l, left_ne_zero_of_mul hne', right_ne_zero_of_mul hne',
    right_ne_zero_of_mul hne, by omega⟩

end Polynomial

namespace TauCeti

open Polynomial

/-- The polynomials `X⁴ + a X³ + b X² - a X + 1` over a ring `R` are distinct for distinct
`(a, b)`: the polynomial determines `a` and `b` as its coefficients of `X³` and `X²`. -/
theorem injective_X_pow_four_add_C_mul_X_pow_three_add_C_mul_X_sq_sub_C_mul_X_add_one
    {R : Type*} [Ring R] :
    Function.Injective fun ab : R × R ↦
      (X ^ 4 + C ab.1 * X ^ 3 + C ab.2 * X ^ 2 - C ab.1 * X + 1 : R[X]) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h₃ := congrArg (fun p : R[X] ↦ p.coeff 3) h
  have h₂ := congrArg (fun p : R[X] ↦ p.coeff 2) h
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one] at h₃ h₂
  simp_all

end TauCeti
