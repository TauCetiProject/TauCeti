/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Floor.Semifield
public import TauCeti.Algebra.Polynomial.Roots
public import TauCeti.Algebra.Polynomial.Taylor

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Int.Interval
import TauCeti.Data.Int.Interval
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Univariate Hasse jets: ordinary jets and nonvanishing on finite sets

The `k`-th ordinary derivative is `k!` times the `k`-th Hasse derivative
(Mathlib `Polynomial.factorial_smul_hasseDeriv`), so evaluating `D^k f` multiplies `D^[k] f (a)`
by `k!` (`Polynomial.eval_iterate_derivative_eq_factorial_mul`) and whenever `k!` is a unit an
ordinary jet vanishes exactly when the corresponding Hasse jet does. In a ring of prime
characteristic `p` this holds for `k < p` (Mathlib `IsUnit.natCast_factorial_iff_of_charP`) and
fails at `k = p`, where `D^p` kills every polynomial while `D^[p] X^p = 1`.

Over an integral domain, the root multiplicity of a nonzero polynomial `P` at `a` is the order of
its first nonvanishing Hasse derivative at `a`
(`Polynomial.le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero`), and the sum of its root
multiplicities over any finite set `S` is at most `P.natDegree`
(`Polynomial.sum_rootMultiplicity_le_natDegree`). Therefore, whenever `P.natDegree < #S * (k + 1)`,
some Hasse derivative of `P` of order at most `k` does not vanish at some point of `S`.

In characteristic zero, applying this bound to the image in `R` of the integer interval
`[-⌊B⌋₊, ⌊B⌋₊]` (of cardinality `2 * ⌊B⌋₊ + 1`) with `k = ⌊s / B⌋₊` yields the one-variable case
of Evertse's integer-grid nonvanishing lemma: for every `B > 0` and every nonzero `P` with
`P.natDegree ≤ s`, there exist `z : ℤ` with `|z| ≤ B` and `i : ℕ` with `i ≤ s / B` such that
`(hasseDeriv i P).eval (z : R) ≠ 0`.

## Main results

* `Polynomial.eval_iterate_derivative_eq_factorial_mul`: `(derivative^[k] f).eval a` is `k!` times
  `(hasseDeriv k f).eval a`.
* `Polynomial.iterate_derivative_eq_zero_iff_hasseDeriv_eq_zero`,
  `Polynomial.eval_iterate_derivative_eq_zero_iff_eval_hasseDeriv_eq_zero`: if `k!` is a unit, the
  ordinary derivative (or jet at a point) of order `k` vanishes if and only if the Hasse one does;
  `Polynomial.eval_iterate_derivative_eq_zero_iff_eval_hasseDeriv_eq_zero_of_lt` specialises this
  to `k < p` in characteristic `p`.
* `Polynomial.X_sub_C_pow_dvd_iff_forall_eval_iterate_derivative_eq_zero`: over a commutative ring
  in which the factorials `i !` for `i < n` are left regular, `(X - C r) ^ n` divides `p` if and
  only if the ordinary derivatives of `p` of order less than `n` vanish at `r`.
* `Polynomial.X_sub_C_pow_succ_dvd_iff`: over an additively torsion-free ring,
  `(X - C r) ^ (n + 1)` divides `p` if and only if `p (r) = 0` and `(X - C r) ^ n` divides `p'`.
* `Polynomial.eval_eq_sum_range_iterate_derivative_eval`: Taylor's formula
  `p(x) = ∑_{k < N} p⁽ᵏ⁾(r) / k! (x - r) ^ k` over a field of characteristic zero.
* `Polynomial.mul_card_le_natDegree_of_forall_eval_hasseDeriv_eq_zero`: over an integral domain,
  if `P ≠ 0` and the Hasse derivatives of `P` of order less than `n` vanish at every point of a
  finite set `S`, then `n * #S ≤ P.natDegree`.
* `Polynomial.exists_eval_hasseDeriv_ne_zero_of_natDegree_lt`: over an integral domain, if `P ≠ 0`
  and `P.natDegree < #S * (k + 1)`, some Hasse derivative of `P` of order `≤ k` is nonzero on `S`.
* `Polynomial.exists_int_eval_hasseDeriv_ne_zero`: over a domain of characteristic zero, if `P ≠ 0`,
  `P.natDegree ≤ s`, and `0 < B`, some Hasse derivative of `P` of order `≤ s / B` is nonzero at an
  integer `z` with `z.natAbs ≤ B`.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53 (2004),
  §11.6, pp. 282–283: ordinary and Hasse derivatives in characteristic `p`.
* J.-H. Evertse, *An improvement of the quantitative subspace theorem*, Compositio Math. 101
  (1996), §7, Lemma 25.
-/

public section

open Finset

namespace Polynomial

section Factorial

open Nat

variable {R : Type*} [Semiring R] {k : ℕ}

/-- Evaluating `derivative^[k] f` at `a` gives `k!` times `(hasseDeriv k f).eval a`. -/
theorem eval_iterate_derivative_eq_factorial_mul (k : ℕ) (f : R[X]) (a : R) :
    (derivative^[k] f).eval a = (k ! : R) * (hasseDeriv k f).eval a := by
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul]

/-- If `k!` is a unit, the `k`-th ordinary derivative of `f` vanishes exactly when the `k`-th
Hasse derivative does. -/
theorem iterate_derivative_eq_zero_iff_hasseDeriv_eq_zero (hk : IsUnit (k ! : R)) (f : R[X]) :
    derivative^[k] f = 0 ↔ hasseDeriv k f = 0 := by
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul R,
    hk.smul_eq_zero]

/-- If `k!` is a unit, the ordinary jet `D^k f (a)` vanishes exactly when the Hasse jet
`D^[k] f (a)` does. -/
theorem eval_iterate_derivative_eq_zero_iff_eval_hasseDeriv_eq_zero (hk : IsUnit (k ! : R))
    (f : R[X]) (a : R) : (derivative^[k] f).eval a = 0 ↔ (hasseDeriv k f).eval a = 0 := by
  rw [eval_iterate_derivative_eq_factorial_mul, hk.mul_right_eq_zero]

/-- In characteristic `p`, for `k < p` the ordinary jet `D^k f (a)` vanishes exactly when the Hasse
jet `D^[k] f (a)` does. -/
theorem eval_iterate_derivative_eq_zero_iff_eval_hasseDeriv_eq_zero_of_lt {R : Type*} [Ring R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hk : k < p) (f : R[X]) (a : R) :
    (derivative^[k] f).eval a = 0 ↔ (hasseDeriv k f).eval a = 0 :=
  eval_iterate_derivative_eq_zero_iff_eval_hasseDeriv_eq_zero
    ((IsUnit.natCast_factorial_iff_of_charP p).2 hk) f a

end Factorial

/-- Over a commutative ring, if every factorial `(i ! : R)` for `i < n` is left regular, then
`(X - C r) ^ n` divides `p` if and only if every ordinary derivative of `p` of order less than `n`
vanishes at `r`. -/
theorem X_sub_C_pow_dvd_iff_forall_eval_iterate_derivative_eq_zero {R : Type*} [CommRing R]
    {p : R[X]} {r : R} {n : ℕ} (hreg : ∀ i < n, IsLeftRegular (i.factorial : R)) :
    (X - C r) ^ n ∣ p ↔ ∀ i < n, (derivative^[i] p).eval r = 0 := by
  rw [X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero]
  exact forall₂_congr fun i hi ↦ by
    rw [eval_iterate_derivative_eq_factorial_mul, (hreg i hi).mul_left_eq_zero_iff]

/-- Over an additively torsion-free ring, `(X - C r) ^ (n + 1)` divides `p` exactly when
`r` is a root of `p` and `(X - C r) ^ n` divides the derivative of `p`. -/
theorem X_sub_C_pow_succ_dvd_iff {R : Type*} [CommRing R] [IsAddTorsionFree R]
    {p : R[X]} {r : R} {n : ℕ} :
    (X - C r) ^ (n + 1) ∣ p ↔ p.IsRoot r ∧ (X - C r) ^ n ∣ derivative p := by
  have hreg (i : ℕ) : IsLeftRegular (i.factorial : R) := fun _ _ h =>
    eq_of_nsmul_eq_nsmul_of_addCommute i.factorial_ne_zero (add_comm _ _)
      (by simpa only [nsmul_eq_mul] using h)
  rw [X_sub_C_pow_dvd_iff_forall_eval_iterate_derivative_eq_zero fun i _ => hreg i,
    X_sub_C_pow_dvd_iff_forall_eval_iterate_derivative_eq_zero fun i _ => hreg i,
    Nat.forall_lt_succ_left]
  simp only [Function.iterate_zero, id_eq, IsRoot.def, Function.iterate_succ_apply]

/-- **Taylor's formula for polynomials.** Over a field of characteristic zero, a polynomial of
degree less than `N` is `p(x) = ∑_{k < N} p⁽ᵏ⁾(r) / k! (x - r) ^ k` for all `r` and `x`. -/
theorem eval_eq_sum_range_iterate_derivative_eval {K : Type*} [Field K] [CharZero K] {p : K[X]}
    {N : ℕ} (hN : p.natDegree < N) (r x : K) :
    p.eval x =
      ∑ k ∈ Finset.range N, (derivative^[k] p).eval r / k.factorial * (x - r) ^ k := by
  have h := taylor_eval r p (x - r)
  rw [sub_add_cancel] at h
  rw [← h, eval_eq_sum_range' (by rwa [natDegree_taylor]) (x - r)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hkf : (k.factorial : K) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [taylor_coeff, eval_iterate_derivative_eq_factorial_mul k p r]
  field_simp

/-- **The root-count inequality for Hasse derivatives.** Over an integral domain, if `P ≠ 0` and
the Hasse derivatives of `P` of order less than `n` vanish at every point of a finite set `S`,
then `n * #S ≤ P.natDegree`. -/
theorem mul_card_le_natDegree_of_forall_eval_hasseDeriv_eq_zero {R : Type*} [CommRing R]
    [IsDomain R] {P : R[X]} (hP : P ≠ 0) {S : Finset R} {n : ℕ}
    (h : ∀ a ∈ S, ∀ i < n, (hasseDeriv i P).eval a = 0) : n * #S ≤ P.natDegree :=
  mul_card_le_natDegree_of_le_rootMultiplicity fun a ha ↦
    (le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero hP).2 (h a ha)

/-- Over an integral domain, if `P ≠ 0` has degree strictly less than `#S * (k + 1)`, then some
Hasse derivative of `P` of order at most `k` does not vanish at some point of `S`. -/
theorem exists_eval_hasseDeriv_ne_zero_of_natDegree_lt {R : Type*} [CommRing R] [IsDomain R]
    {P : R[X]} (hP : P ≠ 0) {S : Finset R} {k : ℕ} (hdeg : P.natDegree < #S * (k + 1)) :
    ∃ a ∈ S, ∃ i ≤ k, (hasseDeriv i P).eval a ≠ 0 := by
  by_contra! h
  have hle := mul_card_le_natDegree_of_forall_eval_hasseDeriv_eq_zero (n := k + 1) hP
    fun a ha i hi ↦ h a ha i (Nat.lt_succ_iff.1 hi)
  exact (mul_comm (k + 1) #S ▸ hle).not_gt hdeg

/-- **Univariate Hasse-jet nonvanishing on a bounded integer interval** (the one-variable case of
Evertse, Lemma 25). Over a domain of characteristic zero, any nonzero polynomial `P` of degree at
most `s` has a nonzero Hasse derivative of order at most `s / B` at some integer `z` with
`z.natAbs ≤ B`, for every `B > 0` (including `s = 0` and `B < 1`). -/
theorem exists_int_eval_hasseDeriv_ne_zero {R K : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [DivisionSemiring K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
    {P : R[X]} (hP : P ≠ 0) {s : ℕ} (hs : P.natDegree ≤ s) {B : K} (hB : 0 < B) :
    ∃ (z : ℤ) (i : ℕ), (z.natAbs : K) ≤ B ∧ (i : K) ≤ (s : K) / B ∧
      (hasseDeriv i P).eval (z : R) ≠ 0 := by
  classical
  set a := ⌊B⌋₊
  set b := ⌊(s : K) / B⌋₊
  set I : Finset ℤ := Finset.Icc (-(a : ℤ)) (a : ℤ)
  have hcardI : #I = 2 * a + 1 := Int.card_Icc_neg_natCast_natCast a
  set S : Finset R := I.image Int.cast
  have hcardS : #S = 2 * a + 1 := by
    rw [Finset.card_image_of_injective _ Int.cast_injective, hcardI]
  have hdeg : P.natDegree < #S * (b + 1) := by
    rw [hcardS]
    exact hs.trans_lt (TauCeti.lt_two_mul_floor_add_one_mul_floor_div_add_one hB s)
  obtain ⟨x, hx, i, hi, hne⟩ := exists_eval_hasseDeriv_ne_zero_of_natDegree_lt hP hdeg
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  rw [Finset.mem_Icc] at hz
  have hza : z.natAbs ≤ a := by omega
  exact ⟨z, i, (Nat.cast_le.2 hza).trans (Nat.floor_le hB.le),
    (Nat.cast_le.2 hi).trans (Nat.floor_le (div_nonneg (Nat.cast_nonneg s) hB.le)), hne⟩

/-- Point values alone do not suffice: `X * (X - 1) * (X + 1)` over `ℚ` vanishes on the entire
`B = 1` integer grid `{-1, 0, 1}`, whereas its first Hasse derivative at `0` is `-1`. -/
example : (∀ z ∈ ({-1, 0, 1} : Finset ℤ),
    (X * (X - 1) * (X + 1) : ℚ[X]).eval (z : ℚ) = 0) ∧
    (hasseDeriv 1 (X * (X - 1) * (X + 1) : ℚ[X])).eval 0 = -1 := by
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · fin_cases hz <;> norm_num
  · have h : (X * (X - 1) * (X + 1) : ℚ[X]) = (X - C 0) ^ 3 - (X - C 0) ^ 1 := by simp; ring
    rw [h, map_sub, eval_sub, eval_hasseDeriv_X_sub_C_pow, eval_hasseDeriv_X_sub_C_pow]
    norm_num

/-- When `B < 1`, the integer grid collapses to `{0}` and higher-order Hasse jets are required:
for `X ^ 3` with `B = 1 / 2`, all jets of order `< 3` vanish at `0`, while order `3 ≤ 3 / (1 / 2)`
evaluates to `1`. -/
example : (∀ i < 3, (hasseDeriv i (X ^ 3 : ℚ[X])).eval 0 = 0) ∧
    (hasseDeriv 3 (X ^ 3 : ℚ[X])).eval 0 = 1 ∧
    (3 : ℚ) ≤ (3 : ℚ) / (1 / 2) := by
  refine ⟨fun i hi ↦ ?_, ?_, by norm_num⟩
  · simpa [hi.ne] using eval_hasseDeriv_X_sub_C_pow (0 : ℚ) i 3
  · simpa using eval_hasseDeriv_X_sub_C_pow (0 : ℚ) 3 3

/-- Characteristic zero cannot be omitted in `exists_int_eval_hasseDeriv_ne_zero`: over `ZMod 2`,
`X ^ 2 - X` is nonzero of degree `2`, yet for `B = 3` every derivative order `i ≤ 2 / 3` has
`i = 0` and `(X ^ 2 - X).eval (z : ZMod 2) = 0` for every `z : ℤ`. -/
example : (X ^ 2 - X : (ZMod 2)[X]) ≠ 0 ∧
    (X ^ 2 - X : (ZMod 2)[X]).natDegree ≤ 2 ∧
    ∀ (z : ℤ) (i : ℕ), (i : ℚ) ≤ (2 : ℚ) / 3 →
      (hasseDeriv i (X ^ 2 - X : (ZMod 2)[X])).eval (z : ZMod 2) = 0 := by
  refine ⟨?_, (natDegree_sub_le _ _).trans
    (max_le (natDegree_X_pow_le 2) (natDegree_X_le.trans (by omega))), fun z i hi ↦ ?_⟩
  · intro h
    have h1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) h
    norm_num [coeff_X_pow, coeff_X] at h1
  · have hi0 : i = 0 := by
      have h1 : (i : ℚ) < 1 := hi.trans_lt (by norm_num)
      have h2 : i < 1 := by exact_mod_cast h1
      omega
    subst hi0
    simp only [hasseDeriv_zero, LinearMap.id_apply, eval_sub, eval_pow, eval_X]
    generalize (z : ZMod 2) = x
    fin_cases x <;> decide

/-- `p = 3`, `k = 2`, `f = X²`, `a = 0`: `D² f = 2` and `D^[2] f = 1`, both nonzero. -/
example : (derivative^[2] (X ^ 2 : (ZMod 3)[X])).eval 0 = 2 ∧
    (hasseDeriv 2 (X ^ 2 : (ZMod 3)[X])).eval 0 = 1 := by
  constructor
  · simp [iterate_derivative_X_pow_eq_smul, eval_smul]
  · simp [X_pow_eq_monomial, hasseDeriv_monomial]

/-- `p = 3`, `k = 3`: `D³ (X³) = 6 = 0` while `D^[3] (X³) = 1`, so the comparison fails exactly
at `k = p`, where `3!` is not a unit. -/
example : derivative^[3] (X ^ 3 : (ZMod 3)[X]) = 0 ∧ hasseDeriv 3 (X ^ 3 : (ZMod 3)[X]) = 1 ∧
    ¬ IsUnit ((Nat.factorial 3 : ℕ) : ZMod 3) := by
  refine ⟨?_, by simp [X_pow_eq_monomial, hasseDeriv_monomial], ?_⟩
  · rw [iterate_derivative_X_pow_eq_smul,
      show ((Nat.descFactorial 3 3 : ℕ) : ZMod 3) = 0 by decide, zero_smul]
  · rw [IsUnit.natCast_factorial_iff_of_charP 3]
    decide

/-- `p = 2`, `k = 1`: `1! = 1` is a unit and `D f = D^[1] f` for every `f`. -/
example (f : (ZMod 2)[X]) : IsUnit ((Nat.factorial 1 : ℕ) : ZMod 2) ∧
    derivative f = hasseDeriv 1 f :=
  ⟨by simp, (hasseDeriv_one' f).symm⟩

end Polynomial
