/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Group.Pow
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The integral cyclic dilogarithm

At a primitive `n`-th root of unity `ζ`, `cyclicDilog n ζ x` is the cyclic dilogarithm
`D_ζ(x) = ∏ k ∈ Finset.range n, (1 - ζ ^ k * x) ^ k` of Calegari–Garoufalidis–Zagier.
It enters the Kashaev–Mangazeev–Stroganov identity and the study of finite regulators, which are
built from the quotients `D_ζ(x) / D_ζ(1)` taken modulo `n`-th powers.

The product and its polynomial form `cyclicDilogPolynomial` are defined for arbitrary `ζ`
in a commutative ring. They commute with coefficient maps (`map_cyclicDilog` and
`Polynomial.map_cyclicDilogPolynomial`) and evaluation (`Polynomial.eval_cyclicDilogPolynomial`).

In a ring without zero divisors, `D_ζ(x)` at an `n`-th root of unity `ζ` vanishes only where
`x ^ n = 1`. For a primitive `n`-th root of unity `ζ` in a domain, quasi-periodicity compares the
values at `x` and at `ζ ^ s * x`; it is stated with denominators cleared, so it also holds where
`x ^ n = 1`. At such `ζ` the value at one is nonzero, its square is
`(-1) ^ (n (n - 1) / 2) * ζ ^ (n (n - 1) (2 n - 1) / 6) * n ^ n`, and its twelfth power is
`n ^ (6 n)`. For odd `n` and any `n`-th root of unity `ζ`, `D_ζ(1)` is an `n`-th power up to the
factor `ζ ^ (n / 3)`, which occurs only when `3 ∣ n`.

Two further laws hold at any `n`-th root of unity `ζ`. The inversion law computes
`x ^ (n (n - 1) / 2) * D_ζ(x) * D_ζ(x⁻¹)` as the same sign and power of `ζ` as `D_ζ(1) ^ 2` times
an `n`-th power; its cleared form holds in every commutative ring. Replacing `ζ` by `ζ ^ a` with
`a * b ≡ 1 [MOD n]` changes `D_ζ(x) ^ b` by an `n`-th power. These are the inversion and
cyclotomic laws of the Kummer values in `TauCeti.Algebra.Ring.CyclicDilog.KummerValue`.

## Main definitions

* `TauCeti.cyclicDilog`: the finite product `∏ k ∈ Finset.range n, (1 - ζ ^ k * x) ^ k`.
* `TauCeti.cyclicDilogPolynomial`: the same product as a polynomial in `X`.
* `TauCeti.cyclicDilogHomogenized`: the homogeneous form
  `∏ k ∈ Finset.range n, (u - ζ ^ k * v) ^ k`.

## Main results

* `TauCeti.cyclicDilogHomogenized_eq_pow_mul_cyclicDilog`: over a field and for `u ≠ 0`, the
  homogeneous form is `u ^ (n (n - 1) / 2) * D_ζ(v / u)`.
* `TauCeti.cyclicDilogHomogenized_eq_mul_prod_sub_pow_mul`: when `ζ ^ n = 1`, exchanging the two
  terms of each factor writes the homogeneous form as a sign and a power of `ζ` times
  `∏ k ∈ Finset.range n, (v - ζ ^ (n - k) * u) ^ k`.
* `IsPrimitiveRoot.pow_sub_pow_mul_cyclicDilogHomogenized_mul`: for a primitive `n`-th root of
  unity `ζ` in a domain and `0 < n`, the homogeneous form `H` satisfies
  `(u ^ n - v ^ n) * H(u, ζ * v) = H(u, v) * (u - v) ^ n`.
* `TauCeti.cyclicDilogHomogenized_ne_zero`, `TauCeti.cyclicDilog_ne_zero`: when `ζ ^ n = 1` in a
  ring without zero divisors, `H(u, v) ≠ 0` for `u ^ n ≠ v ^ n`, and `D_ζ(x) ≠ 0` for `x ^ n ≠ 1`.
* `IsPrimitiveRoot.one_sub_pow_mul_cyclicDilog_mul`: for a primitive `n`-th root `ζ` and `0 < n`,
  `(1 - x ^ n) * D_ζ(ζ * x) = D_ζ(x) * (1 - x) ^ n`.
* `TauCeti.cyclicDilog_quasiPeriodicity`: for a primitive `n`-th root `ζ` and every `s`,
  `(1 - x ^ n) ^ s * D_ζ(ζ ^ s * x) = D_ζ(x) * (∏ k ∈ Finset.range s, (1 - ζ ^ k * x)) ^ n`.
* `TauCeti.cyclicDilog_mul_prod_sub_pow_pow`, `TauCeti.cyclicDilog_mul_cyclicDilog_inv`: the
  inversion law, with denominators cleared and over a field.
* `TauCeti.exists_cyclicDilog_pow_eq_mul_pow`: changing the root of unity `ζ` to `ζ ^ a`.
* `TauCeti.exists_cyclicDilog_mul_eq_mul_pow`: in a domain, if `ζ ^ m` is a primitive `k`-th root of
  unity with `0 < k`, then modulo `m`-th powers the cyclic dilogarithm of order `m * k` at `(ζ, x)`
  is the one of order `m` at `(ζ ^ k, x ^ k)`.
* `TauCeti.cyclicDilog_one_ne_zero`: `D_ζ(1) ≠ 0` for a primitive `n`-th root of unity `ζ`;
  `TauCeti.cyclicDilog_one_eq_zero`: `D_ζ(1) = 0` at the other `n`-th roots of unity, for `0 < n`.
* `TauCeti.cyclicDilog_one_sq`: the signed value of `D_ζ(1) ^ 2`, at every order `n`.
* `TauCeti.cyclicDilog_one_pow_twelve`, `TauCeti.cyclicDilog_one_pow_twentyFour`:
  `D_ζ(1) ^ 12 = n ^ (6 * n)` and `D_ζ(1) ^ 24 = n ^ (12 * n)`.
* `TauCeti.exists_cyclicDilog_one_eq_pow`, `TauCeti.exists_cyclicDilog_one_eq_pow_mul_pow`: the
  class of `D_ζ(1)` modulo `n`-th powers for odd `n`.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, equation (8), and §2.2,
  Lemma 2.4 with equations (21) and (23); the distribution law is in the proof of Lemma 2.7.
-/

public section

open scoped BigOperators

namespace TauCeti

open Polynomial

variable {R : Type*} [CommRing R]

/-- The integral cyclic dilogarithm as a polynomial in `X`, with coefficients generated by `ζ`.
At `n = 0` the product is empty and equals `1`. -/
noncomputable def cyclicDilogPolynomial (n : ℕ) (ζ : R) : R[X] :=
  ∏ k ∈ Finset.range n, (1 - C (ζ ^ k) * X) ^ k

/-- The integral cyclic dilogarithm `∏ k ∈ Finset.range n, (1 - ζ ^ k * x) ^ k`.
The product is `1` at `n = 0` and does not require `ζ` to be a root of unity. -/
def cyclicDilog (n : ℕ) (ζ x : R) : R :=
  ∏ k ∈ Finset.range n, (1 - ζ ^ k * x) ^ k

/-- The factors of `cyclicDilogPolynomial` are `(1 - C (ζ ^ k) * X) ^ k` for `k < n`. -/
theorem cyclicDilogPolynomial_eq_prod (n : ℕ) (ζ : R) :
    cyclicDilogPolynomial n ζ = ∏ k ∈ Finset.range n, (1 - C (ζ ^ k) * X) ^ k := by
  rfl

/-- At index zero, `cyclicDilogPolynomial` is the empty product. -/
@[simp] theorem cyclicDilogPolynomial_zero (ζ : R) : cyclicDilogPolynomial 0 ζ = 1 := by
  simp only [cyclicDilogPolynomial_eq_prod, Finset.range_zero, Finset.prod_empty]

/-- Increasing the index appends the factor `(1 - C (ζ ^ n) * X) ^ n`. -/
theorem cyclicDilogPolynomial_succ (n : ℕ) (ζ : R) :
    cyclicDilogPolynomial (n + 1) ζ = cyclicDilogPolynomial n ζ * (1 - C (ζ ^ n) * X) ^ n := by
  simp only [cyclicDilogPolynomial_eq_prod, Finset.prod_range_succ]

/-- At index one, the only factor in `cyclicDilogPolynomial` has exponent zero. -/
@[simp] theorem cyclicDilogPolynomial_one (ζ : R) : cyclicDilogPolynomial 1 ζ = 1 := by
  simp only [cyclicDilogPolynomial_succ, cyclicDilogPolynomial_zero, pow_zero, mul_one]

/-- Over a ring without zero divisors and for `ζ ≠ 0`, the degree of `cyclicDilogPolynomial n ζ` is
`n (n - 1) / 2`. -/
theorem natDegree_cyclicDilogPolynomial [NoZeroDivisors R] (n : ℕ) {ζ : R} (hζ : ζ ≠ 0) :
    (cyclicDilogPolynomial n ζ).natDegree = n * (n - 1) / 2 := by
  have : Nontrivial R := nontrivial_of_ne _ _ hζ
  have h (k : ℕ) : (1 - C (ζ ^ k) * X).natDegree = 1 := by
    rw [← natDegree_neg, neg_sub, ← C_1, natDegree_sub_C, natDegree_C_mul_X _ (pow_ne_zero k hζ)]
  have h0 (k : ℕ) : 1 - C (ζ ^ k) * X ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [h]; omega)
  rw [cyclicDilogPolynomial_eq_prod, natDegree_prod _ _ fun k _ ↦ pow_ne_zero k (h0 k)]
  simp only [natDegree_pow, h, mul_one, Finset.sum_range_id]

/-- The factors of `cyclicDilog` are `(1 - ζ ^ k * x) ^ k` for `k < n`. -/
theorem cyclicDilog_eq_prod (n : ℕ) (ζ x : R) :
    cyclicDilog n ζ x = ∏ k ∈ Finset.range n, (1 - ζ ^ k * x) ^ k := by
  rfl

/-- At index zero, `cyclicDilog` is the empty product. -/
@[simp] theorem cyclicDilog_zero (ζ x : R) : cyclicDilog 0 ζ x = 1 := by
  simp only [cyclicDilog_eq_prod, Finset.range_zero, Finset.prod_empty]

/-- Increasing the index appends the factor `(1 - ζ ^ n * x) ^ n`. -/
theorem cyclicDilog_succ (n : ℕ) (ζ x : R) :
    cyclicDilog (n + 1) ζ x = cyclicDilog n ζ x * (1 - ζ ^ n * x) ^ n := by
  simp only [cyclicDilog_eq_prod, Finset.prod_range_succ]

/-- At index one, the only factor in `cyclicDilog` has exponent zero. -/
@[simp] theorem cyclicDilog_one (ζ x : R) : cyclicDilog 1 ζ x = 1 := by
  simp only [cyclicDilog_succ, cyclicDilog_zero, pow_zero, mul_one]

/-- Mapping the coefficients of `cyclicDilogPolynomial` sends the parameter `ζ` to `f ζ`. -/
@[simp] theorem _root_.Polynomial.map_cyclicDilogPolynomial {S : Type*} [CommRing S]
    (f : R →+* S) (n : ℕ) (ζ : R) :
    (cyclicDilogPolynomial n ζ).map f = cyclicDilogPolynomial n (f ζ) := by
  simp only [cyclicDilogPolynomial_eq_prod, Polynomial.map_prod, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_pow, map_X]

/-- A ring homomorphism sends `cyclicDilog` to the product with both arguments mapped. -/
@[simp] theorem _root_.map_cyclicDilog {S F : Type*} [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (n : ℕ) (ζ x : R) :
    f (cyclicDilog n ζ x) = cyclicDilog n (f ζ) (f x) := by
  simp only [cyclicDilog_eq_prod, map_prod, map_pow, map_sub, map_one, map_mul]

/-- Evaluating `cyclicDilogPolynomial` at `x` gives the finite product `cyclicDilog`. -/
@[simp] theorem _root_.Polynomial.eval_cyclicDilogPolynomial (n : ℕ) (ζ x : R) :
    (cyclicDilogPolynomial n ζ).eval x = cyclicDilog n ζ x := by
  simp only [cyclicDilogPolynomial_eq_prod, cyclicDilog_eq_prod, eval_prod, eval_pow, eval_sub,
    eval_one, eval_mul, eval_C, eval_X]

section Homogeneous

/-- The homogeneous form `∏ k ∈ Finset.range n, (u - ζ ^ k * v) ^ k` of the cyclic dilogarithm, of
degree `n (n - 1) / 2` in `(u, v)`. It is `D_ζ(v)` at `u = 1`, and it expresses the values
`D_ζ(v / u)` without division. -/
def cyclicDilogHomogenized (n : ℕ) (ζ u v : R) : R :=
  ∏ k ∈ Finset.range n, (u - ζ ^ k * v) ^ k

/-- The factors of `cyclicDilogHomogenized` are `(u - ζ ^ k * v) ^ k` for `k < n`. -/
theorem cyclicDilogHomogenized_eq_prod (n : ℕ) (ζ u v : R) :
    cyclicDilogHomogenized n ζ u v = ∏ k ∈ Finset.range n, (u - ζ ^ k * v) ^ k :=
  (rfl)

/-- At index zero, `cyclicDilogHomogenized` is the empty product. -/
@[simp] theorem cyclicDilogHomogenized_zero (ζ u v : R) : cyclicDilogHomogenized 0 ζ u v = 1 := by
  simp only [cyclicDilogHomogenized_eq_prod, Finset.range_zero, Finset.prod_empty]

/-- Increasing the index appends the factor `(u - ζ ^ n * v) ^ n`. -/
theorem cyclicDilogHomogenized_succ (n : ℕ) (ζ u v : R) :
    cyclicDilogHomogenized (n + 1) ζ u v =
      cyclicDilogHomogenized n ζ u v * (u - ζ ^ n * v) ^ n := by
  simp only [cyclicDilogHomogenized_eq_prod, Finset.prod_range_succ]

/-- At index one, the only factor in `cyclicDilogHomogenized` has exponent zero. -/
@[simp] theorem cyclicDilogHomogenized_one (ζ u v : R) : cyclicDilogHomogenized 1 ζ u v = 1 := by
  simp only [cyclicDilogHomogenized_succ, cyclicDilogHomogenized_zero, pow_zero, mul_one]

/-- At `u = 1` the homogeneous form is the cyclic dilogarithm. -/
@[simp] theorem cyclicDilogHomogenized_one_left (n : ℕ) (ζ v : R) :
    cyclicDilogHomogenized n ζ 1 v = cyclicDilog n ζ v := by
  rw [cyclicDilogHomogenized_eq_prod, cyclicDilog_eq_prod]

/-- At `v = 1` the homogeneous form is the product `∏ k ∈ Finset.range n, (u - ζ ^ k) ^ k`. -/
theorem cyclicDilogHomogenized_one_right (n : ℕ) (ζ u : R) :
    cyclicDilogHomogenized n ζ u 1 = ∏ k ∈ Finset.range n, (u - ζ ^ k) ^ k := by
  simp only [cyclicDilogHomogenized_eq_prod, mul_one]

/-- A ring homomorphism sends `cyclicDilogHomogenized` to the product with all arguments mapped. -/
@[simp] theorem _root_.map_cyclicDilogHomogenized {S F : Type*} [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (n : ℕ) (ζ u v : R) :
    f (cyclicDilogHomogenized n ζ u v) = cyclicDilogHomogenized n (f ζ) (f u) (f v) := by
  simp only [cyclicDilogHomogenized_eq_prod, map_prod, map_pow, map_sub, map_mul]

/-- `cyclicDilogHomogenized` is homogeneous of degree `n (n - 1) / 2` in `(u, v)`. -/
theorem cyclicDilogHomogenized_mul_mul (n : ℕ) (ζ c u v : R) :
    cyclicDilogHomogenized n ζ (c * u) (c * v) =
      c ^ (n * (n - 1) / 2) * cyclicDilogHomogenized n ζ u v := by
  rw [cyclicDilogHomogenized_eq_prod, cyclicDilogHomogenized_eq_prod, ← Finset.sum_range_id,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [← mul_pow]; ring

/-- Over a field and for `u ≠ 0`, the homogeneous form is `u ^ (n (n - 1) / 2) * D_ζ(v / u)`. -/
theorem cyclicDilogHomogenized_eq_pow_mul_cyclicDilog {K : Type*} [Field K] (n : ℕ) (ζ : K) {u : K}
    (hu : u ≠ 0) (v : K) :
    cyclicDilogHomogenized n ζ u v = u ^ (n * (n - 1) / 2) * cyclicDilog n ζ (v / u) := by
  rw [← cyclicDilogHomogenized_one_left, ← cyclicDilogHomogenized_mul_mul, mul_one,
    mul_div_cancel₀ _ hu]

end Homogeneous

section RootOfUnity

open Finset

variable {n : ℕ} {ζ : R}

/-- At an `n`-th root of unity `ζ`, in a ring without zero divisors, the homogeneous form
`∏ k < n, (u - ζ ^ k * v) ^ k` has no zero `(u, v)` with `u ^ n ≠ v ^ n`. -/
theorem cyclicDilogHomogenized_ne_zero [NoZeroDivisors R] {u v : R} (hζ : ζ ^ n = 1)
    (h : u ^ n ≠ v ^ n) : cyclicDilogHomogenized n ζ u v ≠ 0 := by
  have : Nontrivial R := nontrivial_of_ne _ _ h
  rw [cyclicDilogHomogenized_eq_prod]
  refine prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ fun h0 ↦ h ?_
  rw [sub_eq_zero.mp h0, pow_mul_pow_eq_pow_of_pow_eq_one hζ]

/-- At an `n`-th root of unity `ζ`, the cyclic dilogarithm has no zero `x` with `x ^ n ≠ 1` in a
ring without zero divisors. -/
theorem cyclicDilog_ne_zero [NoZeroDivisors R] {x : R} (hζ : ζ ^ n = 1) (hx : x ^ n ≠ 1) :
    cyclicDilog n ζ x ≠ 0 := by
  rw [← cyclicDilogHomogenized_one_left]
  exact cyclicDilogHomogenized_ne_zero hζ (by rwa [one_pow, ne_comm])

/-- **Exchanging the terms of each factor of the homogeneous form.** If `ζ ^ n = 1`, then
`∏ k < n, (u - ζ ^ k * v) ^ k` is `∏ k < n, (v - ζ ^ (n - k) * u) ^ k` up to the factor
`(-1) ^ (n (n - 1) / 2) * ζ ^ (n (n - 1) (2 n - 1) / 6)`, since
`u - ζ ^ k * v = -ζ ^ k * (v - ζ ^ (n - k) * u)`. -/
theorem cyclicDilogHomogenized_eq_mul_prod_sub_pow_mul (hζ : ζ ^ n = 1) (u v : R) :
    cyclicDilogHomogenized n ζ u v =
      (-1) ^ (n * (n - 1) / 2) * ζ ^ (n * (n - 1) * (2 * n - 1) / 6) *
        ∏ k ∈ range n, (v - ζ ^ (n - k) * u) ^ k := by
  rw [cyclicDilogHomogenized_eq_prod, ← sum_range_id, ← sum_range_id_sq, ← prod_pow_eq_pow_sum,
    ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun k hk ↦ ?_
  have hk' : ζ ^ k * ζ ^ (n - k) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' (mem_range.mp hk).le, hζ]
  rw [sq, pow_mul, ← mul_pow, ← mul_pow]
  congr 1
  linear_combination -u * hk'

/-- **Quasi-periodicity of the homogeneous form.** For `0 < n` and a primitive `n`-th root of unity
`ζ` in a domain, `(u ^ n - v ^ n) * H(u, ζ v) = H(u, v) * (u - v) ^ n` for the homogeneous form
`H(u, v) = ∏ k < n, (u - ζ ^ k * v) ^ k` of the cyclic dilogarithm. -/
theorem _root_.IsPrimitiveRoot.pow_sub_pow_mul_cyclicDilogHomogenized_mul [IsDomain R]
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (u v : R) :
    (u ^ n - v ^ n) * cyclicDilogHomogenized n ζ u (ζ * v) =
      cyclicDilogHomogenized n ζ u v * (u - v) ^ n := by
  -- Shifting the index by one in `∏ k < n + 1, (u - ζ ^ k * v) ^ k` raises each exponent by one.
  have h := prod_range_succ (fun k ↦ (u - ζ ^ k * v) ^ k) n
  have hshift : ∏ k ∈ range n, (u - ζ ^ (k + 1) * v) = u ^ n - v ^ n := by
    simpa only [pow_succ, mul_assoc, mul_pow, hζ.pow_eq_one, one_mul] using
      hζ.prod_sub_pow_mul hn u (ζ * v)
  simp only [prod_range_succ', pow_zero, mul_one, hζ.pow_eq_one, one_mul, pow_succ (u - _),
    prod_mul_distrib, hshift] at h
  rw [cyclicDilogHomogenized_eq_prod, cyclicDilogHomogenized_eq_prod, ← h, mul_comm]
  simp only [pow_succ, mul_assoc]

/-- **One step of the quasi-periodicity of the cyclic dilogarithm.** For `0 < n` and a primitive
`n`-th root of unity `ζ` in a domain, `(1 - x ^ n) * D_ζ(ζ * x) = D_ζ(x) * (1 - x) ^ n`. -/
theorem _root_.IsPrimitiveRoot.one_sub_pow_mul_cyclicDilog_mul [IsDomain R]
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (x : R) :
    (1 - x ^ n) * cyclicDilog n ζ (ζ * x) = cyclicDilog n ζ x * (1 - x) ^ n := by
  simpa using hζ.pow_sub_pow_mul_cyclicDilogHomogenized_mul hn 1 x

/-- **Quasi-periodicity of the cyclic dilogarithm.** For a primitive `n`-th root of unity `ζ` in a
domain and every `s`, `(1 - x ^ n) ^ s * D_ζ(ζ ^ s * x) = D_ζ(x) * (∏ k < s, (1 - ζ ^ k * x)) ^ n`.
The identity has no denominators, so it also holds where `x ^ n = 1`. -/
theorem cyclicDilog_quasiPeriodicity [IsDomain R] (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (s : ℕ) (x : R) :
    (1 - x ^ n) ^ s * cyclicDilog n ζ (ζ ^ s * x) =
      cyclicDilog n ζ x * (∏ k ∈ range s, (1 - ζ ^ k * x)) ^ n := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h := hζ.one_sub_pow_mul_cyclicDilog_mul hn (ζ ^ s * x)
    rw [pow_mul_pow_eq_pow_of_pow_eq_one hζ.pow_eq_one, ← mul_assoc, ← pow_succ'] at h
    calc (1 - x ^ n) ^ (s + 1) * cyclicDilog n ζ (ζ ^ (s + 1) * x)
        = (1 - x ^ n) ^ s * ((1 - x ^ n) * cyclicDilog n ζ (ζ ^ (s + 1) * x)) := by ring
      _ = (1 - x ^ n) ^ s * cyclicDilog n ζ (ζ ^ s * x) * (1 - ζ ^ s * x) ^ n := by
        rw [h, mul_assoc]
      _ = cyclicDilog n ζ x * (∏ k ∈ range (s + 1), (1 - ζ ^ k * x)) ^ n := by
        rw [ih, prod_range_succ, mul_pow, mul_assoc]

/-- At order `m + 1`, the value at one is the product of its factors at `1, …, m`. -/
private theorem cyclicDilog_succ_one (m : ℕ) :
    cyclicDilog (m + 1) ζ 1 = ∏ k ∈ range m, (1 - ζ ^ (k + 1)) ^ (k + 1) := by
  rw [cyclicDilog_eq_prod, prod_range_succ']
  simp

/-- Pairing the factor `(x - ζ ^ (k + 1)) ^ (k + 1)` with `(1 - ζ ^ (c - k) * x) ^ (c - k)`, for
`k < h ≤ c`, when `ζ ^ (c + 1) = 1`. At `x = 1` these are the factors of `D_ζ(1)` at `k + 1` and at
`c - k`. -/
private theorem prod_sub_pow_pow_mul_one_sub_pow_mul_pow {c h : ℕ} (hζ : ζ ^ (c + 1) = 1)
    (hh : h ≤ c) (x : R) :
    ∏ k ∈ range h, (x - ζ ^ (k + 1)) ^ (k + 1) * (1 - ζ ^ (c - k) * x) ^ (c - k) =
      (-1) ^ (∑ i ∈ range (h + 1), i) * ζ ^ (∑ i ∈ range (h + 1), i ^ 2) *
        (∏ k ∈ range h, (1 - ζ ^ (c - k) * x)) ^ (c + 1) := by
  have hpair : ∀ k ∈ range h, (x - ζ ^ (k + 1)) ^ (k + 1) * (1 - ζ ^ (c - k) * x) ^ (c - k) =
      (-1) ^ (k + 1) * ζ ^ ((k + 1) ^ 2) * (1 - ζ ^ (c - k) * x) ^ (c + 1) := by
    intro k hk
    have hkc : k + 1 + (c - k) = c + 1 := by have := mem_range.mp hk; omega
    have hζk : ζ ^ (k + 1) * ζ ^ (c - k) = 1 := by rw [← pow_add, hkc, hζ]
    have h' : x - ζ ^ (k + 1) = -ζ ^ (k + 1) * (1 - ζ ^ (c - k) * x) := by
      linear_combination -x * hζk
    rw [h', mul_pow, mul_assoc, ← pow_add, hkc, neg_pow, ← pow_mul, sq]
  rw [prod_congr rfl hpair, prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum, prod_pow, sum_range_succ' _ h, sum_range_succ' (fun i ↦ i ^ 2) h]
  simp

/-- **The inversion law of the cyclic dilogarithm**, with denominators cleared. If `ζ ^ n = 1`,
then `D_ζ(x) * ∏ k < n, (x - ζ ^ k) ^ k` is
`(-1) ^ (n (n - 1) / 2) * ζ ^ (n (n - 1) (2 n - 1) / 6) * (∏ k < n - 1, (1 - ζ ^ (k + 1) * x)) ^ n`.
For invertible `x` the second factor on the left is `x ^ (n (n - 1) / 2) * D_ζ(x⁻¹)`, which gives
`TauCeti.cyclicDilog_mul_cyclicDilog_inv`; at `x = 1` it is `D_ζ(1)`. -/
theorem cyclicDilog_mul_prod_sub_pow_pow (hζ : ζ ^ n = 1) (x : R) :
    cyclicDilog n ζ x * ∏ k ∈ range n, (x - ζ ^ k) ^ k =
      (-1) ^ (n * (n - 1) / 2) * ζ ^ (n * (n - 1) * (2 * n - 1) / 6) *
        (∏ k ∈ range (n - 1), (1 - ζ ^ (k + 1) * x)) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrev := prod_range_add_sub_eq (fun k ↦ (1 - ζ ^ k * x) ^ k) 0 m
  have hrev' := prod_range_add_sub_eq (fun k ↦ 1 - ζ ^ k * x) 0 m
  simp only [zero_add] at hrev hrev'
  rw [cyclicDilog_eq_prod, prod_range_succ', prod_range_succ' (fun k ↦ (x - ζ ^ k) ^ k), ← hrev]
  simp only [pow_zero, mul_one]
  rw [mul_comm (∏ k ∈ range m, (1 - ζ ^ (m - k) * x) ^ (m - k)), ← prod_mul_distrib,
    prod_sub_pow_pow_mul_one_sub_pow_mul_pow hζ le_rfl, hrev', ← sum_range_id_sq, ← sum_range_id]
  simp

/-- **The inversion law of the cyclic dilogarithm.** If `ζ ^ n = 1` in a field and `x ≠ 0`, then
`x ^ (n (n - 1) / 2) * D_ζ(x) * D_ζ(x⁻¹)` is
`(-1) ^ (n (n - 1) / 2) * ζ ^ (n (n - 1) (2 n - 1) / 6) * (∏ k < n - 1, (1 - ζ ^ (k + 1) * x)) ^ n`.
At `x = 1` this is `TauCeti.cyclicDilog_one_sq` before the product is evaluated. -/
theorem cyclicDilog_mul_cyclicDilog_inv {K : Type*} [Field K] {ζ x : K} (hζ : ζ ^ n = 1)
    (hx : x ≠ 0) :
    x ^ (n * (n - 1) / 2) * cyclicDilog n ζ x * cyclicDilog n ζ x⁻¹ =
      (-1) ^ (n * (n - 1) / 2) * ζ ^ (n * (n - 1) * (2 * n - 1) / 6) *
        (∏ k ∈ range (n - 1), (1 - ζ ^ (k + 1) * x)) ^ n := by
  rw [← cyclicDilog_mul_prod_sub_pow_pow hζ, ← cyclicDilogHomogenized_one_right,
    cyclicDilogHomogenized_eq_pow_mul_cyclicDilog n ζ hx, one_div]
  ring

/-- **Changing the root of unity.** If `ζ ^ n = 1` and `a * b ≡ 1 [MOD n]`, then `D_ζ(x) ^ b` is
`D_{ζ ^ a}(x)` times an `n`-th power. Thus modulo `n`-th powers, replacing `ζ` by `ζ ^ a` raises
the cyclic dilogarithm to the power inverse to `a` modulo `n`. -/
theorem exists_cyclicDilog_pow_eq_mul_pow (hζ : ζ ^ n = 1) {a b : ℕ} (hab : a * b ≡ 1 [MOD n])
    (x : R) : ∃ v : R, cyclicDilog n ζ x ^ b = cyclicDilog n (ζ ^ a) x * v ^ n := by
  -- `k ↦ a * k % n` permutes `range n` with inverse `j ↦ b * j % n`, and it carries the exponent
  -- `k` of `D_{ζ ^ a}` to an exponent `j` of `D_ζ` with `j * b ≡ k [MOD n]`.
  have hmod {k l c : ℕ} (hkl : k * l ≡ 1 [MOD n]) (hc : c < n) : c * k % n * l % n = c := by
    have : c * k % n * l ≡ c [MOD n] :=
      calc c * k % n * l ≡ c * k * l [MOD n] := (Nat.mod_modEq _ _).mul_right _
        _ = c * (k * l) := mul_assoc _ _ _
        _ ≡ c * 1 [MOD n] := hkl.mul_left _
        _ = c := mul_one c
    rw [this, Nat.mod_eq_of_lt hc]
  have hab' : b * a ≡ 1 [MOD n] := by rwa [mul_comm]
  refine ⟨∏ k ∈ range n, (1 - ζ ^ (a * k) * x) ^ (k * a % n * b / n), ?_⟩
  rw [cyclicDilog_eq_prod, cyclicDilog_eq_prod, ← prod_pow, ← prod_pow, ← prod_mul_distrib]
  symm
  refine prod_nbij' (fun k ↦ k * a % n) (fun j ↦ j * b % n) (fun k hk ↦ ?_) (fun j hj ↦ ?_)
    (fun k hk ↦ hmod hab (mem_range.mp hk)) (fun j hj ↦ hmod hab' (mem_range.mp hj))
    (fun k hk ↦ ?_)
  · exact mem_range.mpr (Nat.mod_lt _ (pos_of_ne_zero (ne_zero_of_lt (mem_range.mp hk))))
  · exact mem_range.mpr (Nat.mod_lt _ (pos_of_ne_zero (ne_zero_of_lt (mem_range.mp hj))))
  · have hexp : k * a % n * b = k + n * (k * a % n * b / n) := by
      conv_lhs => rw [← Nat.mod_add_div (k * a % n * b) n, hmod hab (mem_range.mp hk)]
    conv_rhs => rw [← pow_eq_pow_mod _ hζ, ← pow_mul, hexp, pow_add, pow_mul]
    ring

/-- **Distribution of the cyclic dilogarithm.** If `ζ ^ m` is a primitive `k`-th root of unity in a
domain, with `0 < k`, then modulo `m`-th powers the cyclic dilogarithm of order `m * k` at `(ζ, x)`
is the one of order `m` at `(ζ ^ k, x ^ k)`. For `0 < m` this applies to every primitive
`(m * k)`-th root of unity `ζ`. -/
theorem exists_cyclicDilog_mul_eq_mul_pow [IsDomain R] {m k : ℕ} (hk : 0 < k)
    (hζ : IsPrimitiveRoot (ζ ^ m) k) (x : R) :
    ∃ v : R, cyclicDilog (m * k) ζ x = cyclicDilog m (ζ ^ k) (x ^ k) * v ^ m := by
  -- The factor at `m * j + i` has exponent `i` up to a multiple of `m`, and for fixed `i` the
  -- factors multiply to `1 - (ζ ^ k) ^ i * x ^ k`.
  have hfac (i : ℕ) : 1 - (ζ ^ k) ^ i * x ^ k = ∏ j ∈ range k, (1 - ζ ^ (m * j + i) * x) := by
    rw [pow_right_comm, ← mul_pow, ← hζ.prod_one_sub_pow_mul hk]
    exact prod_congr rfl fun j _ ↦ by rw [pow_add, pow_mul, mul_assoc]
  refine ⟨∏ j ∈ range k, ∏ i ∈ range m, (1 - ζ ^ (m * j + i) * x) ^ j, ?_⟩
  simp only [cyclicDilog_eq_prod, prod_range_mul_eq_prod_prod, hfac, ← prod_pow]
  rw [prod_comm (s := range m), ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_add, mul_comm j m, add_comm]

/-- `D_ζ(1)` does not vanish at a primitive `n`-th root of unity `ζ` in a domain. -/
theorem cyclicDilog_one_ne_zero [IsDomain R] (hζ : IsPrimitiveRoot ζ n) :
    cyclicDilog n ζ 1 ≠ 0 := by
  rw [cyclicDilog_eq_prod]
  refine prod_ne_zero_iff.mpr fun k hk ↦ ?_
  rcases k.eq_zero_or_pos with rfl | hk0
  · simp
  · refine pow_ne_zero _ (sub_ne_zero.mpr ?_)
    rw [mul_one]
    exact (hζ.pow_ne_one_of_pos_of_lt hk0.ne' (mem_range.mp hk)).symm

/-- At an `n`-th root of unity `ζ` that is not primitive, with `0 < n`, `D_ζ(1) = 0`: some factor
`1 - ζ ^ k` with `0 < k < n` vanishes. -/
theorem cyclicDilog_one_eq_zero (hζ : ζ ^ n = 1) (hn : 0 < n) (h : ¬IsPrimitiveRoot ζ n) :
    cyclicDilog n ζ 1 = 0 := by
  obtain ⟨k, hk0, hkn, hk⟩ : ∃ k, 0 < k ∧ k < n ∧ ζ ^ k = 1 := by
    by_contra! h'
    exact h (IsPrimitiveRoot.mk_of_lt ζ hn hζ h')
  rw [cyclicDilog_eq_prod]
  exact prod_eq_zero (mem_range.mpr hkn) (by rw [mul_one, hk, sub_self, zero_pow hk0.ne'])

/-- **The square of the cyclic dilogarithm at one.** For a primitive `n`-th root of unity `ζ` in
a domain, `D_ζ(1) ^ 2 = (-1) ^ (n (n - 1) / 2) * ζ ^ (n (n - 1) (2 n - 1) / 6) * n ^ n`. -/
theorem cyclicDilog_one_sq [IsDomain R] (hζ : IsPrimitiveRoot ζ n) :
    cyclicDilog n ζ 1 ^ 2 =
      (-1) ^ (n * (n - 1) / 2) * ζ ^ (n * (n - 1) * (2 * n - 1) / 6) * (n : R) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := cyclicDilog_mul_prod_sub_pow_pow hζ.pow_eq_one (1 : R)
  have hD : ∏ k ∈ range (m + 1), (1 - ζ ^ k) ^ k = cyclicDilog (m + 1) ζ 1 := by
    simp [cyclicDilog_eq_prod]
  simp only [mul_one] at h
  rw [hD] at h
  rw [sq, h, Nat.add_sub_cancel, hζ.prod_one_sub_pow_eq_order]
  push_cast
  ring

/-- **The twelfth power of the cyclic dilogarithm at one.** For a primitive `n`-th root of unity
`ζ` in a domain, `D_ζ(1) ^ 12 = n ^ (6 * n)`. -/
theorem cyclicDilog_one_pow_twelve [IsDomain R] (hζ : IsPrimitiveRoot ζ n) :
    cyclicDilog n ζ 1 ^ 12 = (n : R) ^ (6 * n) := by
  have hsign : ((-1 : R) ^ (n * (n - 1) / 2)) ^ 6 = 1 := by
    rw [← pow_mul, Even.neg_one_pow ⟨n * (n - 1) / 2 * 3, by ring⟩]
  have hphase : (ζ ^ (n * (n - 1) * (2 * n - 1) / 6)) ^ 6 = 1 := by
    rw [← pow_mul, ← sum_range_id_sq, sum_range_id_sq_mul_six, mul_assoc, pow_mul,
      hζ.pow_eq_one, one_pow]
  rw [(by norm_num : (12 : ℕ) = 2 * 6), pow_mul, cyclicDilog_one_sq hζ, mul_pow, mul_pow, hsign,
    hphase, one_mul, one_mul, ← pow_mul, mul_comm n 6]

/-- The twenty-fourth power of the cyclic dilogarithm at one: `D_ζ(1) ^ 24 = n ^ (12 * n)` for a
primitive `n`-th root of unity `ζ` in a domain. -/
theorem cyclicDilog_one_pow_twentyFour [IsDomain R] (hζ : IsPrimitiveRoot ζ n) :
    cyclicDilog n ζ 1 ^ 24 = (n : R) ^ (12 * n) := by
  rw [(by norm_num : (24 : ℕ) = 12 * 2), pow_mul, cyclicDilog_one_pow_twelve hζ, ← pow_mul]
  ring

/-- At odd order `2 h + 1`, `D_ζ(1)` is `ζ ^ (∑ i ≤ h, i ^ 2)` times a `(2 h + 1)`-th power. -/
private theorem exists_cyclicDilog_two_mul_add_one_one_eq {h : ℕ} (hζ : ζ ^ (2 * h + 1) = 1) :
    ∃ u : R, cyclicDilog (2 * h + 1) ζ 1 =
      ζ ^ (∑ i ∈ range (h + 1), i ^ 2) * u ^ (2 * h + 1) := by
  refine ⟨(-1) ^ (∑ i ∈ range (h + 1), i) * ∏ k ∈ range h, (1 - ζ ^ (2 * h - k)), ?_⟩
  have hrev := prod_range_add_sub_eq (fun k ↦ (1 - ζ ^ k) ^ k) h h
  have hsplit : ∏ k ∈ range (2 * h), (1 - ζ ^ (k + 1)) ^ (k + 1) =
      ∏ k ∈ range h, (1 - ζ ^ (k + 1)) ^ (k + 1) * (1 - ζ ^ (2 * h - k)) ^ (2 * h - k) := by
    rw [prod_mul_distrib, two_mul, prod_range_add, hrev]
  have hpair := prod_sub_pow_pow_mul_one_sub_pow_mul_pow hζ (by omega : h ≤ 2 * h) (1 : R)
  simp only [mul_one] at hpair
  rw [cyclicDilog_succ_one, hsplit, hpair,
    mul_pow, ← pow_mul, mul_comm _ (2 * h + 1), pow_mul,
    (Odd.neg_one_pow ⟨h, rfl⟩ : (-1 : R) ^ (2 * h + 1) = -1)]
  ring

/-- **The class of `D_ζ(1)` at odd orders prime to `3`.** If `ζ ^ n = 1` with `n` odd and not
divisible by `3`, then `D_ζ(1)` is an `n`-th power. -/
theorem exists_cyclicDilog_one_eq_pow (hζ : ζ ^ n = 1) (hn : Odd n) (h3 : ¬3 ∣ n) :
    ∃ u : R, cyclicDilog n ζ 1 = u ^ n := by
  obtain ⟨h, rfl⟩ := hn
  obtain ⟨u, hu⟩ := exists_cyclicDilog_two_mul_add_one_one_eq hζ
  have hcop : Nat.Coprime (2 * h + 1) 6 :=
    Nat.Coprime.mul_right (Nat.coprime_two_right.mpr ⟨h, rfl⟩)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
  obtain ⟨q, hq⟩ : 2 * h + 1 ∣ ∑ i ∈ range (h + 1), i ^ 2 := by
    refine hcop.dvd_of_dvd_mul_right ⟨(h + 1) * h, ?_⟩
    rw [sum_range_id_sq_mul_six, Nat.add_sub_cancel, (by omega : 2 * (h + 1) - 1 = 2 * h + 1)]
    ring
  exact ⟨u, by rw [hu, hq, pow_mul, hζ, one_pow, one_mul]⟩

/-- **The class of `D_ζ(1)` at odd orders divisible by `3`.** If `ζ ^ n = 1` with `n` odd and
divisible by `3`, then `D_ζ(1)` is `ζ ^ (n / 3)` times an `n`-th power. -/
theorem exists_cyclicDilog_one_eq_pow_mul_pow (hζ : ζ ^ n = 1) (hn : Odd n) (h3 : 3 ∣ n) :
    ∃ u : R, cyclicDilog n ζ 1 = ζ ^ (n / 3) * u ^ n := by
  obtain ⟨h, rfl⟩ := hn
  obtain ⟨u, hu⟩ := exists_cyclicDilog_two_mul_add_one_one_eq hζ
  obtain ⟨t, rfl⟩ : ∃ t, h = 3 * t + 1 := ⟨h / 3, by omega⟩
  obtain ⟨w, hw⟩ := Nat.even_mul_succ_self t
  have hS : ∑ i ∈ range (3 * t + 1 + 1), i ^ 2 =
      (2 * (3 * t + 1) + 1) / 3 + (2 * (3 * t + 1) + 1) * (3 * w) := by
    refine Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 6) ?_
    rw [sum_range_id_sq_mul_six, (by omega : (2 * (3 * t + 1) + 1) / 3 = 2 * t + 1),
      (by omega : 3 * t + 1 + 1 - 1 = 3 * t + 1),
      (by omega : 2 * (3 * t + 1 + 1) - 1 = 2 * (3 * t + 1) + 1)]
    calc (3 * t + 1 + 1) * (3 * t + 1) * (2 * (3 * t + 1) + 1)
        = 6 * (2 * t + 1) + 9 * (6 * t + 3) * (t * (t + 1)) := by ring
      _ = (2 * t + 1 + (2 * (3 * t + 1) + 1) * (3 * w)) * 6 := by rw [hw]; ring
  exact ⟨u, by rw [hu, hS, pow_add, pow_mul, hζ, one_pow, mul_one]⟩

end RootOfUnity

end TauCeti
