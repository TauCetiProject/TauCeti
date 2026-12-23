/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.CyclicDilog.Basic
public import TauCeti.Algebra.Ring.QPochhammer.CyclicHypergeom
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.RingTheory.Polynomial.Primitive
import TauCeti.RingTheory.RootsOfUnity.PolynomialNorm
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The Kashaev–Mangazeev–Stroganov identity

Let `ζ` be a primitive `n`-th root of unity in a field, `D_ζ` the cyclic dilogarithm
`TauCeti.cyclicDilog` and `f` the cyclic hypergeometric sum `TauCeti.cyclicHypergeom`. This file
proves the identity of Kashaev, Mangazeev and Stroganov

`f(x, y | z) ^ n * D_ζ(x⁻¹) * D_ζ(ζ y) * D_ζ(ζ / z) =
  (ζ y) ^ (n (n - 1) / 2) * D_ζ(1) * D_ζ(ζ y / x) * D_ζ(x / (y z))`

at the points of the hypersurface `(1 - y ^ n) z ^ n = 1 - x ^ n` with `x, y ≠ 0` and `x ^ n ≠ 1`,
over every field, in any characteristic. It is the source of the five-term relation for the classes
of `D_ζ(x) / D_ζ(1)` modulo `n`-th powers.

## The proof

Garoufalidis and Zagier derive the identity from the asymptotics of a `q`-series identity at a root
of unity. The proof here is algebraic. Let `N = TauCeti.cyclicHypergeomNumerator`, which is `f`
times its full denominator, and let `H(u, v) = TauCeti.cyclicDilogHomogenized n ζ u v` be the
homogeneous form of `D_ζ(v / u)`.

* The difference equation of `f` in `z` expresses the product of `N(x, y, ζ ^ j z)` over `j < n`
  through `N(x, y, z) ^ n`.
* For fixed `y`, this product is a polynomial in `x` on the hypersurface. A second difference
  equation, for `x ↦ ζ x`, shows that its quotient by `(1 - x) ^ n * D_ζ(x) * H(x, ζ y)` is a
  function of `x ^ n`. By the position of the zeros the quotient is a polynomial, and by the degrees
  it is a constant. Its value is found at `x = 1`, `z = 0`.

The identity is also equivalent to an equation between polynomials in `ζ, x, y, z` with integer
coefficients, which makes sense in every commutative ring.

## Main results

* `TauCeti.kms`: the Kashaev–Mangazeev–Stroganov identity.
* `TauCeti.kms_iff_cleared`: the identity is equivalent to its form with denominators cleared, at
  all points with `x, y, z ≠ 0` and `x ^ n ≠ 1`, on the hypersurface or not, and for every `n`-th
  root of unity `ζ`.

## References

* R. M. Kashaev, V. V. Mangazeev and Yu. G. Stroganov, *Star-square and tetrahedron equations in
  the Baxter–Bazhanov model*, Internat. J. Modern Phys. A 8 (1993), 1399–1409.
* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238, Appendix A, Proposition 8.1.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] {n : ℕ} {ζ x y z : K}

/-- **Clearing denominators in the Kashaev–Mangazeev–Stroganov identity.** For an `n`-th root of
unity `ζ` and nonzero `x, y, z` with `x ^ n ≠ 1`, the identity is equivalent to an equation between
polynomials in `ζ, x, y, z` with integer coefficients. -/
theorem kms_iff_cleared (hζ : ζ ^ n = 1) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxn : x ^ n ≠ 1) :
    cyclicHypergeom n ζ x y z ^ n * cyclicDilog n ζ x⁻¹ * cyclicDilog n ζ (ζ * y) *
          cyclicDilog n ζ (ζ / z) =
        (ζ * y) ^ (n * (n - 1) / 2) * cyclicDilog n ζ 1 * cyclicDilog n ζ (ζ * y / x) *
          cyclicDilog n ζ (x / (y * z)) ↔
      cyclicHypergeomNumerator n ζ x y z ^ n * cyclicDilogHomogenized n ζ x 1 *
          cyclicDilog n ζ (ζ * y) * cyclicDilogHomogenized n ζ z ζ =
        ζ ^ (n * (n - 1) / 2) * (1 - x ^ n) ^ n * cyclicDilog n ζ 1 *
          cyclicDilogHomogenized n ζ x (ζ * y) * cyclicDilogHomogenized n ζ (y * z) x := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ hxn (by rw [h, pow_zero])
  have hζxn : (ζ * x) ^ n = x ^ n := by rw [mul_pow, hζ, one_mul]
  have hq := qPochhammer_ne_zero_of_pow_ne_one hζ (hζxn ▸ hxn)
  -- Both sides of the cleared equation carry the common factor `c`.
  have hc : qPochhammer (ζ * x) ζ n ^ n * x ^ (n * (n - 1) / 2) * z ^ (n * (n - 1) / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hq n)) (pow_ne_zero _ hx)) (pow_ne_zero _ hz)
  -- The two full denominators agree for primitive `ζ`; otherwise `D_ζ(1) = 0`.
  have hD : (1 - x ^ n) ^ n * cyclicDilog n ζ 1 =
      qPochhammer (ζ * x) ζ n ^ n * cyclicDilog n ζ 1 := by
    by_cases hp : IsPrimitiveRoot ζ n
    · rw [hp.qPochhammer_eq_one_sub_pow hn, hζxn]
    · rw [cyclicDilog_one_eq_zero hζ hn hp, mul_zero, mul_zero]
  rw [mul_assoc (ζ ^ _) ((1 - x ^ n) ^ n), hD,
    cyclicHypergeomNumerator_eq_mul_cyclicHypergeom fun k _ ↦ hq k,
    cyclicDilogHomogenized_eq_pow_mul_cyclicDilog n ζ hx,
    cyclicDilogHomogenized_eq_pow_mul_cyclicDilog n ζ hx,
    cyclicDilogHomogenized_eq_pow_mul_cyclicDilog n ζ hz,
    cyclicDilogHomogenized_eq_pow_mul_cyclicDilog n ζ (mul_ne_zero hy hz), one_div,
    ← mul_right_inj' hc]
  simp only [mul_pow]
  constructor <;> intro h <;> linear_combination h

section Shift

open Finset

variable {R : Type*} [CommRing R] {n : ℕ} {ζ x y z : R}

/-- The numerator of the cyclic hypergeometric sum without its factor `1 - x`
(`cyclicHypergeomNumerator_eq_one_sub_mul`). -/
private def reducedNumerator (n : ℕ) (ζ x y z : R) : R :=
  ∑ k ∈ range n, qPochhammer (ζ * y) ζ k * qPochhammer (ζ ^ (k + 1) * x) ζ (n - 1 - k) * z ^ k

private theorem map_reducedNumerator {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ)
    (ζ x y z : R) :
    f (reducedNumerator n ζ x y z) = reducedNumerator n (f ζ) (f x) (f y) (f z) := by
  simp [reducedNumerator, map_qPochhammer]

private theorem cyclicHypergeomNumerator_eq_one_sub_mul (hζ : ζ ^ n = 1) (x y z : R) :
    cyclicHypergeomNumerator n ζ x y z = (1 - x) * reducedNumerator n ζ x y z := by
  rw [cyclicHypergeomNumerator_def, reducedNumerator, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.mp hk
  have h : ζ ^ (k + 1) * x * ζ ^ (n - 1 - k) = x := by
    rw [mul_right_comm, ← pow_add, show k + 1 + (n - 1 - k) = n by omega, hζ, one_mul]
  rw [show n - k = n - 1 - k + 1 by omega, qPochhammer_succ, h]
  ring

/-- **The difference equation in `x`.** On the hypersurface,
`z (x - y) G(ζ x, y, z) = (x - y z) N(x, y, z)` for the reduced numerator `G` and the numerator
`N` of the cyclic hypergeometric sum. -/
private theorem mul_reducedNumerator_mul_left [IsDomain R] (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    z * (x - y) * reducedNumerator n ζ (ζ * x) y z =
      (x - y * z) * cyclicHypergeomNumerator n ζ x y z := by
  have hper (a : R) : qPochhammer (ζ * a) ζ n = 1 - a ^ n := by
    rw [hζ.qPochhammer_eq_one_sub_pow hn, mul_pow, hζ.pow_eq_one, one_mul]
  -- `b k` are the terms of `G(ζ x, y, z)`, and `c k` those of `N(x, y, z)`, extended to `k = n`.
  set b : ℕ → R := fun k ↦
    qPochhammer (ζ * y) ζ k * qPochhammer (ζ ^ (k + 1) * (ζ * x)) ζ (n - 1 - k) * z ^ k with hb
  set c : ℕ → R := fun k ↦
    qPochhammer (ζ * y) ζ k * qPochhammer (ζ ^ (k + 1) * x) ζ (n - k) * z ^ k with hc
  have h1 : cyclicHypergeomNumerator n ζ x y z = ∑ k ∈ range n, (1 - ζ ^ (k + 1) * x) * b k := by
    rw [cyclicHypergeomNumerator_def]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_range.mp hk
    simp only [hb]
    rw [show n - k = n - 1 - k + 1 by omega, qPochhammer_succ',
      show ζ ^ (k + 1) * x * ζ = ζ ^ (k + 1) * (ζ * x) by ring]
    ring
  have h2 : cyclicHypergeomNumerator n ζ x y z =
      z * ∑ k ∈ range n, (1 - ζ ^ (k + 1) * y) * b k := by
    have hends : c 0 = c n := by simp [hc, hper, hrel]
    have h := (sum_range_succ c n).symm.trans (sum_range_succ' c n)
    rw [hends] at h
    rw [cyclicHypergeomNumerator_def, add_right_cancel h, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [hb, hc]
    rw [qPochhammer_succ, show n - (k + 1) = n - 1 - k by omega,
      show ζ ^ (k + 1 + 1) * x = ζ ^ (k + 1) * (ζ * x) by ring]
    ring
  have hsplit (a : R) : ∑ k ∈ range n, (1 - ζ ^ (k + 1) * a) * b k =
      reducedNumerator n ζ (ζ * x) y z - a * ∑ k ∈ range n, ζ ^ (k + 1) * b k := by
    rw [reducedNumerator, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by simp only [hb]; ring
  rw [hsplit] at h1 h2
  linear_combination y * z * h1 - x * h2

/-- Along a sequence with `(1 - ζ ^ j z) f_j = (x - ζ ^ (j + 1) y z) f_(j + 1)`, the product of
`f_j` over a period is `f_0 ^ n`, up to explicit factors. -/
private theorem pow_mul_cyclicDilogHomogenized_eq (hζ : ζ ^ n = 1) {f : ℕ → R}
    (hf : ∀ j, (1 - ζ ^ j * z) * f j = (x - ζ ^ (j + 1) * (y * z)) * f (j + 1)) :
    f 0 ^ n * cyclicDilogHomogenized n ζ z ζ =
      ζ ^ (n * (n - 1) / 2) * (∏ j ∈ range n, f j) * cyclicDilogHomogenized n ζ (y * z) x := by
  have h (j : ℕ) : f 0 * ∏ i ∈ range j, (1 - ζ ^ i * z) =
      f j * ∏ i ∈ range j, (x - ζ ^ (i + 1) * (y * z)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [prod_range_succ, prod_range_succ]
      linear_combination (1 - ζ ^ j * z) * ih +
        (∏ i ∈ range j, (x - ζ ^ (i + 1) * (y * z))) * hf j
  -- The factor `i` occurs for `i < j < n`, that is, `n - 1 - i` times.
  have hcount (g : ℕ → R) :
      ∏ j ∈ range n, ∏ i ∈ range j, g i = ∏ k ∈ range n, g (n - 1 - k) ^ k := by
    rw [prod_comm' (t' := range n) (s' := fun i ↦ Ico (i + 1) n)
      fun j i ↦ by simp only [mem_range, mem_Ico]; omega, ← prod_range_reflect]
    refine prod_congr rfl fun k hk ↦ ?_
    rw [prod_const, Nat.card_Ico]
    congr 1
    have := mem_range.mp hk
    omega
  have hprod := prod_congr (rfl : range n = range n) fun j _ ↦ h j
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_range, hcount, hcount] at hprod
  have hz : cyclicDilogHomogenized n ζ z ζ =
      ζ ^ (n * (n - 1) / 2) * (∏ k ∈ range n, (-ζ ^ k) ^ k) *
        ∏ k ∈ range n, (1 - ζ ^ (n - 1 - k) * z) ^ k := by
    rw [cyclicDilogHomogenized_eq_prod, ← sum_range_id, ← prod_pow_eq_pow_sum,
      ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk ↦ ?_
    have hk' := mem_range.mp hk
    have hk1 : ζ ^ k * ζ ^ (n - 1 - k) * ζ = 1 := by
      rw [← pow_add, ← pow_succ, show k + (n - 1 - k) + 1 = n by omega, hζ]
    rw [← mul_pow, ← mul_pow]
    congr 1
    linear_combination -z * hk1
  have hyz : cyclicDilogHomogenized n ζ (y * z) x =
      (∏ k ∈ range n, (-ζ ^ k) ^ k) *
        ∏ k ∈ range n, (x - ζ ^ (n - 1 - k + 1) * (y * z)) ^ k := by
    rw [cyclicDilogHomogenized_eq_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk ↦ ?_
    have hk' := mem_range.mp hk
    have hk1 : ζ ^ k * ζ ^ (n - 1 - k + 1) = 1 := by
      rw [← pow_add, show k + (n - 1 - k + 1) = n by omega, hζ]
    rw [← mul_pow]
    congr 1
    linear_combination -(y * z) * hk1
  rw [hz, hyz]
  linear_combination ζ ^ (n * (n - 1) / 2) * (∏ k ∈ range n, (-ζ ^ k) ^ k) * hprod

end Shift

section Norm

open Finset Polynomial

/-- The polynomial `D_ζ(x) * H(x, ζ y)` in `x`, where `H` is the homogeneous form of `D_ζ`. -/
private noncomputable def normPolynomial (n : ℕ) (ζ y : K) : K[X] :=
  cyclicDilogPolynomial n ζ * cyclicDilogHomogenized n (C ζ) X (C (ζ * y))

private theorem eval_normPolynomial (n : ℕ) (ζ y x : K) : (normPolynomial n ζ y).eval x =
    cyclicDilog n ζ x * cyclicDilogHomogenized n ζ x (ζ * y) := by
  rw [normPolynomial, eval_mul, eval_cyclicDilogPolynomial, ← coe_evalRingHom,
    map_cyclicDilogHomogenized]
  simp

private theorem natDegree_normPolynomial (n : ℕ) (hζ : ζ ≠ 0) (y : K) :
    (normPolynomial n ζ y).natDegree = n * (n - 1) := by
  have h (k : ℕ) : (X - C ζ ^ k * C (ζ * y)).Monic := by
    rw [← C_pow, ← C_mul]
    exact monic_X_sub_C _
  have hH : (cyclicDilogHomogenized n (C ζ) X (C (ζ * y))).Monic := by
    rw [cyclicDilogHomogenized_eq_prod]
    exact monic_prod_of_monic _ _ fun k _ ↦ (h k).pow k
  have hdeg : (cyclicDilogHomogenized n (C ζ) X (C (ζ * y))).natDegree = n * (n - 1) / 2 := by
    rw [cyclicDilogHomogenized_eq_prod, natDegree_prod_of_monic _ _ fun k _ ↦ (h k).pow k,
      ← sum_range_id]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [(h k).natDegree_pow, ← C_pow, ← C_mul, natDegree_X_sub_C, mul_one]
  have h0 : cyclicDilogPolynomial n ζ ≠ 0 := fun h0 ↦ by
    simpa [cyclicDilog_eq_prod] using congrArg (eval 0) h0
  rw [normPolynomial, mul_comm, hH.natDegree_mul' h0, hdeg, natDegree_cyclicDilogPolynomial n hζ,
    ← two_mul, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

/-- Every orbit of multiplication by `ζ` contains a point at which `normPolynomial` does not
vanish: the zeros `a` satisfy `a ^ n = 1` or `a ^ n = y ^ n`, and neither `1` nor `ζ y` is one. -/
private theorem exists_eval_normPolynomial_ne_zero (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (hy : y ≠ 0) (hyn : y ^ n ≠ 1) (a : K) : ∃ s : ℕ, (normPolynomial n ζ y).eval (ζ ^ s * a) ≠ 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hζy : ζ * y ≠ 0 := mul_ne_zero (hζ.ne_zero hn.ne') hy
  have hD : cyclicDilog n ζ (ζ * y) ≠ 0 :=
    cyclicDilog_ne_zero hζ.pow_eq_one (by rwa [mul_pow, hζ.pow_eq_one, one_mul])
  have hD1 := cyclicDilog_one_ne_zero hζ
  have horb (b : K) (hb : b ≠ 0) (hab : a ^ n = b ^ n) : ∃ s : ℕ, ζ ^ s * a = b := by
    have ha : a ≠ 0 := by
      rintro rfl
      exact pow_ne_zero n hb (by rw [← hab, zero_pow hn.ne'])
    obtain ⟨s, -, hs⟩ := hζ.eq_pow_of_pow_eq_one (ξ := b / a)
      (by rw [div_pow, hab, div_self (pow_ne_zero _ hb)])
    exact ⟨s, by rw [hs, div_mul_cancel₀ _ ha]⟩
  simp only [eval_normPolynomial]
  by_cases ha1 : a ^ n = 1
  · obtain ⟨s, hs⟩ := horb 1 one_ne_zero (by rw [ha1, one_pow])
    exact ⟨s, by rw [hs, cyclicDilogHomogenized_one_left]; exact mul_ne_zero hD1 hD⟩
  by_cases hay : a ^ n = y ^ n
  · obtain ⟨s, hs⟩ := horb (ζ * y) hζy (by rw [mul_pow, hζ.pow_eq_one, one_mul, hay])
    refine ⟨s, ?_⟩
    rw [hs, cyclicDilogHomogenized_eq_pow_mul_cyclicDilog n ζ hζy, div_self hζy]
    exact mul_ne_zero hD (mul_ne_zero (pow_ne_zero _ hζy) hD1)
  · refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, cyclicDilogHomogenized_eq_prod]
    refine mul_ne_zero (cyclicDilog_ne_zero hζ.pow_eq_one ha1)
      (prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ fun h ↦ hay ?_)
    rw [sub_eq_zero.mp h, mul_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul, hζ.pow_eq_one, one_pow,
      one_mul, one_mul]

/-- The difference equation of `normPolynomial` under `x ↦ ζ x`. -/
private theorem mul_eval_normPolynomial_mul (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (x y : K) :
    (1 - x ^ n) * (x - y) ^ n * (normPolynomial n ζ y).eval (ζ * x) =
      ζ ^ (n * (n - 1) / 2) * ((1 - x) ^ n * (x ^ n - y ^ n)) *
        (normPolynomial n ζ y).eval x := by
  have h1 := pow_sub_pow_mul_cyclicDilogHomogenized_mul hζ hn 1 x
  have h2 := pow_sub_pow_mul_cyclicDilogHomogenized_mul hζ hn x y
  rw [cyclicDilogHomogenized_one_left, cyclicDilogHomogenized_one_left, one_pow] at h1
  rw [eval_normPolynomial, eval_normPolynomial, cyclicDilogHomogenized_mul_mul]
  linear_combination
    ζ ^ (n * (n - 1) / 2) * (x - y) ^ n * cyclicDilogHomogenized n ζ x y * h1 -
      ζ ^ (n * (n - 1) / 2) * (1 - x) ^ n * cyclicDilog n ζ x * h2

/-- The difference equation under `x ↦ ζ x` of the product of the reduced numerators at
`(x, y, ζ ^ j z)`. The factor `ζ ^ (n (n - 1) / 2)` is its own inverse, so this is the equation
`mul_eval_normPolynomial_mul`. -/
private theorem mul_prod_reducedNumerator_mul_left (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    ζ ^ (n * (n - 1) / 2) * ((1 - x ^ n) * (x - y) ^ n) *
        ∏ j ∈ range n, reducedNumerator n ζ (ζ * x) y (ζ ^ j * z) =
      (1 - x) ^ n * (x ^ n - y ^ n) * ∏ j ∈ range n, reducedNumerator n ζ x y (ζ ^ j * z) := by
  have hzn (j : ℕ) : (ζ ^ j * z) ^ n = z ^ n := by
    rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have h := prod_congr (rfl : range n = range n) fun j _ ↦
    mul_reducedNumerator_mul_left (x := x) (y := y) (z := ζ ^ j * z) hζ hn (by rw [hzn, hrel])
  have hprod : ∏ j ∈ range n, (x - y * (ζ ^ j * z)) = x ^ n - (y * z) ^ n := by
    rw [← hζ.prod_sub_pow_mul hn]
    exact prod_congr rfl fun j _ ↦ by ring
  simp only [cyclicHypergeomNumerator_eq_one_sub_mul hζ.pow_eq_one, prod_mul_distrib, prod_const,
    card_range, hprod] at h
  rw [prod_pow_eq_pow_sum, sum_range_id] at h
  set A := ∏ j ∈ range n, reducedNumerator n ζ (ζ * x) y (ζ ^ j * z)
  set B := ∏ j ∈ range n, reducedNumerator n ζ x y (ζ ^ j * z)
  linear_combination (1 - y ^ n) * h - ζ ^ (n * (n - 1) / 2) * (x - y) ^ n * A * hrel -
    y ^ n * (1 - x) ^ n * B * hrel

/-- The total degree of the reduced numerator, as a polynomial in `x` and `z`, is less than `n`. -/
private theorem degree_coeff_reducedNumerator_add_le (n : ℕ) (ζ y : K) (k : ℕ) :
    ((reducedNumerator n (C (C ζ)) (C X) (C (C y)) (X : K[X][X])).coeff k).degree + k ≤
      (n - 1 : ℕ) := by
  -- The coefficient of `z ^ i` is a product of `n - 1 - i` linear polynomials in `x`.
  let q (i : ℕ) : K[X] :=
    qPochhammer (C ζ * C y) (C ζ) i * qPochhammer (C ζ ^ (i + 1) * X) (C ζ) (n - 1 - i)
  have hq (i : ℕ) : (q i).natDegree ≤ n - 1 - i := by
    have h1 : (qPochhammer (C ζ * C y) (C ζ) i).natDegree = 0 := by
      rw [← C_mul, ← map_qPochhammer (C : K →+* K[X]), natDegree_C]
    refine natDegree_mul_le.trans ?_
    rw [h1, zero_add, qPochhammer_def]
    refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun j _ ↦ ?_).trans (by simp))
    rw [mul_right_comm, ← pow_add, ← C_pow]
    exact natDegree_one_sub_C_mul_X_le _
  have hsum : reducedNumerator n (C (C ζ)) (C X) (C (C y)) (X : K[X][X]) =
      ∑ i ∈ range n, C (q i) * X ^ i := by
    simp [reducedNumerator, q, map_qPochhammer (C : K[X] →+* K[X][X])]
  rw [hsum, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split_ifs with hk
  · calc (q k).degree + k ≤ (n - 1 - k : ℕ) + (k : WithBot ℕ) := by
          gcongr
          exact degree_le_of_natDegree_le (hq k)
      _ = (n - 1 : ℕ) := by exact_mod_cast (by omega : n - 1 - k + k = n - 1)
  · simp

/-- At `x = 1` and `z = 0` the reduced numerator is `n`. -/
private theorem reducedNumerator_one_zero (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (y : K) :
    reducedNumerator n ζ 1 y 0 = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [reducedNumerator, sum_range_succ', sum_eq_zero fun k _ ↦ by rw [zero_pow k.succ_ne_zero, mul_zero]]
  simp [qPochhammer_self, hζ.prod_one_sub_pow_eq_order]

/-- `prod_reducedNumerator` over an algebraically closed field. -/
private theorem prod_reducedNumerator_of_isAlgClosed [IsAlgClosed K] (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (hy : y ≠ 0) (hyn : y ^ n ≠ 1) (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    cyclicDilog n ζ 1 * cyclicDilog n ζ (ζ * y) *
        ∏ j ∈ range n, reducedNumerator n ζ x y (ζ ^ j * z) =
      (n : K) ^ n * (cyclicDilog n ζ x * cyclicDilogHomogenized n ζ x (ζ * y)) := by
  have hY : 1 - y ^ n ≠ 0 := sub_ne_zero.mpr hyn.symm
  set w : K[X] := C (1 - y ^ n)⁻¹ * (1 - X ^ n) with hw
  have hwx (x z : K) : z ^ n = w.eval x ↔ (1 - y ^ n) * z ^ n = 1 - x ^ n := by
    simp [hw, eq_inv_mul_iff_mul_eq₀ hY]
  -- On the hypersurface the product is a polynomial `P` in `x`.
  obtain ⟨P, hdeg, hP⟩ := exists_natDegree_le_forall_eval_eq_prod_evalEval hζ
    (degree_coeff_reducedNumerator_add_le n ζ y) (w := w)
    (by rw [hw]; compute_degree)
  replace hP {x z : K} (h : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
      P.eval x = ∏ j ∈ range n, reducedNumerator n ζ x y (ζ ^ j * z) := by
    rw [hP x z ((hwx x z).mpr h)]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [← coe_evalEvalRingHom, map_reducedNumerator]
    simp
  -- The quotient of `P` by `normPolynomial n ζ y` is invariant under `x ↦ ζ x`.
  have hζT : ζ ^ (n * (n - 1) / 2) * ζ ^ (n * (n - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd, pow_mul,
      hζ.pow_eq_one, one_pow]
  have hA : ((1 - X ^ n) * (X - C y) ^ n : K[X]) ≠ 0 := by
    refine mul_ne_zero (fun h ↦ ?_) (pow_ne_zero _ (X_sub_C_ne_zero y))
    simpa [hn.ne'] using congrArg (eval 0) h
  have hinv : P.comp (C ζ * X) * normPolynomial n ζ y =
      (normPolynomial n ζ y).comp (C ζ * X) * P := by
    refine mul_left_cancel₀ hA (Polynomial.funext fun x ↦ ?_)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w.eval x) hn
    have hz' := (hwx x z).mp hz
    have hPx := mul_prod_reducedNumerator_mul_left hζ hn hz'
    rw [← hP hz', ← hP (by rw [mul_pow, hζ.pow_eq_one, one_mul, hz'])] at hPx
    simp only [eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_C, eval_comp]
    linear_combination ζ ^ (n * (n - 1) / 2) * (normPolynomial n ζ y).eval x * hPx -
      P.eval x * mul_eval_normPolynomial_mul hζ hn x y -
      (1 - x ^ n) * (x - y) ^ n * P.eval (ζ * x) * (normPolynomial n ζ y).eval x * hζT
  -- Hence it is a polynomial, and a constant by the degrees.
  have hζ0 := hζ.ne_zero hn.ne'
  have hdvd : normPolynomial n ζ y ∣ P := by
    refine (IsAlgClosed.splits _).dvd_of_comp_mul_eq_comp_mul hinv fun a _ ↦ ?_
    obtain ⟨s, hs⟩ := exists_eval_normPolynomial_ne_zero hζ hn hy hyn a
    refine ⟨s, ?_⟩
    simpa [IsRoot, mul_left_iterate] using hs
  obtain ⟨c, hc, -⟩ := exists_eq_mul_C_of_dvd_of_natDegree_le hdvd
    (by rwa [natDegree_normPolynomial n hζ0])
  -- The point `x = 1`, `z = 0` determines the constant.
  have hc1 := hP (x := 1) (z := 0) (by simp [hn.ne'])
  simp only [mul_zero, reducedNumerator_one_zero hζ hn, prod_const, card_range] at hc1
  rw [← hP hrel, ← hc1, hc]
  simp only [eval_mul, eval_C, eval_normPolynomial, cyclicDilogHomogenized_one_left]
  ring

/-- **The norm of the cyclic hypergeometric sum.** On the hypersurface
`(1 - y ^ n) z ^ n = 1 - x ^ n`, the product over the `n`-th roots of unity `ζ ^ j` of the
numerators `N(x, y, ζ ^ j z)` is
`n ^ n * (1 - x) ^ n * D_ζ(x) * H(x, ζ y) / (D_ζ(1) * D_ζ(ζ y))`. -/
private theorem prod_cyclicHypergeomNumerator (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (hy : y ≠ 0) (hyn : y ^ n ≠ 1) (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    cyclicDilog n ζ 1 * cyclicDilog n ζ (ζ * y) *
        ∏ j ∈ range n, cyclicHypergeomNumerator n ζ x y (ζ ^ j * z) =
      (n : K) ^ n * (1 - x) ^ n * (cyclicDilog n ζ x * cyclicDilogHomogenized n ζ x (ζ * y)) := by
  let φ := algebraMap K (AlgebraicClosure K)
  have hφ : Function.Injective φ := φ.injective
  have h := prod_reducedNumerator_of_isAlgClosed (hζ.map_of_injective hφ) hn
    ((map_ne_zero φ).mpr hy) (x := φ x) (y := φ y) (z := φ z)
    (by rw [← map_pow]; exact (map_ne_one_iff φ hφ).mpr hyn)
    (by simpa using congrArg φ hrel)
  have h' : cyclicDilog n ζ 1 * cyclicDilog n ζ (ζ * y) *
        ∏ j ∈ range n, reducedNumerator n ζ x y (ζ ^ j * z) =
      (n : K) ^ n * (cyclicDilog n ζ x * cyclicDilogHomogenized n ζ x (ζ * y)) := by
    refine hφ ?_
    simpa only [map_mul, map_prod, map_pow, map_natCast, map_cyclicDilog, map_one,
      map_cyclicDilogHomogenized, map_reducedNumerator] using h
  simp only [cyclicHypergeomNumerator_eq_one_sub_mul hζ.pow_eq_one, prod_mul_distrib, prod_const,
    card_range]
  linear_combination (1 - x) ^ n * h'

end Norm

/-- **The Kashaev–Mangazeev–Stroganov identity.** Let `ζ` be a primitive `n`-th root of unity in a
field. At every point `(x, y, z)` of the hypersurface `(1 - y ^ n) z ^ n = 1 - x ^ n` with
`x, y ≠ 0` and `x ^ n ≠ 1`, the `n`-th power of the cyclic hypergeometric sum `f(x, y | z)` is given
by values of the cyclic dilogarithm. At these points `z ≠ 0`. The field may have positive
characteristic; that `n` is invertible in it follows from the existence of `ζ`. -/
theorem kms (hζ : IsPrimitiveRoot ζ n) (hx : x ≠ 0) (hy : y ≠ 0) (hxn : x ^ n ≠ 1)
    (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    cyclicHypergeom n ζ x y z ^ n * cyclicDilog n ζ x⁻¹ * cyclicDilog n ζ (ζ * y) *
        cyclicDilog n ζ (ζ / z) =
      (ζ * y) ^ (n * (n - 1) / 2) * cyclicDilog n ζ 1 * cyclicDilog n ζ (ζ * y / x) *
        cyclicDilog n ζ (x / (y * z)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ hxn (by rw [h, pow_zero])
  have hyn : y ^ n ≠ 1 := fun h ↦ hxn (by
    rw [h, sub_self, zero_mul] at hrel
    exact (sub_eq_zero.mp hrel.symm).symm)
  rw [kms_iff_cleared hζ.pow_eq_one hx hy (ne_zero_of_one_sub_pow_mul_pow_eq hxn hrel) hxn]
  have hzn (j : ℕ) : (ζ ^ j * z) ^ n = z ^ n := by
    rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  -- The product over the orbit of `z` in terms of its first factor.
  have hN (w : K) := cyclicHypergeomNumerator_eq_mul_cyclicHypergeom (n := n) (x := x)
    (fun k _ ↦ qPochhammer_ne_zero_of_pow_ne_one (x := ζ * x) hζ.pow_eq_one
      (by rwa [mul_pow, hζ.pow_eq_one, one_mul]) k) y w
  have horbit := pow_mul_cyclicDilogHomogenized_eq (x := x) (y := y) (z := z) hζ.pow_eq_one
    (f := fun j ↦ cyclicHypergeomNumerator n ζ x y (ζ ^ j * z)) fun j ↦ by
      have h := cyclicHypergeom_shift hζ hxn (z := ζ ^ j * z) (y := y) (by rw [hzn, hrel])
      rw [← mul_assoc ζ, ← pow_succ'] at h
      simp only [hN]
      linear_combination qPochhammer (ζ * x) ζ n * h
  have hnorm := prod_cyclicHypergeomNumerator hζ hn hy hyn hrel
  -- The inversion law and the value at one eliminate `D_ζ(x) * H(x, 1)`.
  have hinv := cyclicDilog_mul_prod_sub_pow_pow hζ.pow_eq_one x
  have hsq := cyclicDilog_one_sq hζ
  have hprod : (1 - x) * ∏ k ∈ Finset.range (n - 1), (1 - ζ ^ (k + 1) * x) = 1 - x ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← hζ.prod_one_sub_pow_mul hn, Finset.prod_range_succ', pow_zero, one_mul, mul_comm,
      Nat.add_sub_cancel]
  rw [← cyclicDilogHomogenized_one_right] at hinv
  have hprod' := congrArg (· ^ n) hprod
  simp only [mul_pow] at hprod'
  simp only [pow_zero, one_mul] at horbit
  refine mul_left_cancel₀ (cyclicDilog_one_ne_zero hζ) ?_
  set T := ζ ^ (n * (n - 1) / 2)
  set H := cyclicDilogHomogenized n ζ
  linear_combination cyclicDilog n ζ 1 * H x 1 * cyclicDilog n ζ (ζ * y) * horbit +
    T * H (y * z) x * H x 1 * hnorm +
    T * H (y * z) x * H x (ζ * y) * (n : K) ^ n * (1 - x) ^ n * hinv +
    T * H (y * z) x * H x (ζ * y) * (n : K) ^ n *
      ((-1) ^ (n * (n - 1) / 2) * ζ ^ (n * (n - 1) * (2 * n - 1) / 6)) * hprod' -
    T * H (y * z) x * H x (ζ * y) * (1 - x ^ n) ^ n * hsq

end TauCeti
