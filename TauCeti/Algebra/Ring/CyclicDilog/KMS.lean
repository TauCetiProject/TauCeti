/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.CyclicDilog.Basic
public import TauCeti.Algebra.Ring.QPochhammer.CyclicHypergeom
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.RingTheory.Polynomial.Primitive
import TauCeti.RingTheory.PowerSeries.Hensel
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
  it is a constant. Its value is found at `x = 1`, `z = 0`. This argument needs `y ≠ 0`; the case
  `y = 0` follows by specialization from power series.

The identity is also equivalent to an equation between polynomials in `ζ, x, y, z` with integer
coefficients, which makes sense in every commutative ring.

## Main results

* `IsPrimitiveRoot.kms`: the Kashaev–Mangazeev–Stroganov identity.
* `IsPrimitiveRoot.kms_cleared`: its form with denominators cleared, which holds at every point of
  the hypersurface over a domain.
* `IsPrimitiveRoot.prod_cyclicHypergeomNumerator`: the product of `N(x, y, ζ ^ j z)` over `j < n`,
  at every point of the hypersurface over a domain.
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

/-- Along a sequence with `(1 - ζ ^ j z) f_j = (x - ζ ^ (j + 1) y z) f_(j + 1)`, the product of
`f_j` over a period is `f_0 ^ n`, up to explicit factors. -/
private theorem pow_mul_cyclicDilogHomogenized_eq (hζ : ζ ^ n = 1) {f : ℕ → R}
    (hf : ∀ j, (1 - ζ ^ j * z) * f j = (x - ζ ^ (j + 1) * (y * z)) * f (j + 1)) :
    f 0 ^ n * cyclicDilogHomogenized n ζ z ζ =
      ζ ^ (n * (n - 1) / 2) * (∏ j ∈ range n, f j) * cyclicDilogHomogenized n ζ (y * z) x := by
  have h (j : ℕ) : (∏ i ∈ range j, (x - ζ ^ (i + 1) * (y * z))) * f j =
      (∏ i ∈ range j, (1 - ζ ^ i * z)) * f 0 := by
    simpa only [zero_add] using prod_range_mul_eq_prod_range_mul 0 j fun k _ _ ↦ (hf k).symm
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
  have hsub {k : ℕ} (hk : k ∈ range n) : n - k = n - 1 - k + 1 := by
    have := mem_range.mp hk
    omega
  have hz : ∏ k ∈ range n, (ζ - ζ ^ (n - k) * z) ^ k =
      ζ ^ (n * (n - 1) / 2) * ∏ k ∈ range n, (1 - ζ ^ (n - 1 - k) * z) ^ k := by
    rw [← sum_range_id, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun k hk ↦ by rw [hsub hk, ← mul_pow]; ring
  have hyz : ∏ k ∈ range n, (x - ζ ^ (n - k) * (y * z)) ^ k =
      ∏ k ∈ range n, (x - ζ ^ (n - 1 - k + 1) * (y * z)) ^ k :=
    prod_congr rfl fun k hk ↦ by rw [hsub hk]
  rw [cyclicDilogHomogenized_eq_mul_prod_sub_pow_mul hζ,
    cyclicDilogHomogenized_eq_mul_prod_sub_pow_mul hζ, hz, hyz]
  linear_combination -(-1) ^ (n * (n - 1) / 2) * ζ ^ (n * (n - 1) * (2 * n - 1) / 6) *
    ζ ^ (n * (n - 1) / 2) * hprod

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
private theorem exists_eval_normPolynomial_ne_zero (hζ : IsPrimitiveRoot ζ n) (hy : y ≠ 0)
    (hyn : y ^ n ≠ 1) (a : K) : ∃ s : ℕ, (normPolynomial n ζ y).eval (ζ ^ s * a) ≠ 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ hyn (by rw [h, pow_zero])
  have hζy : ζ * y ≠ 0 := mul_ne_zero (hζ.ne_zero hn.ne') hy
  have hD : cyclicDilog n ζ (ζ * y) ≠ 0 :=
    cyclicDilog_ne_zero hζ.pow_eq_one (by rwa [mul_pow, hζ.pow_eq_one, one_mul])
  have hD1 := cyclicDilog_one_ne_zero hζ
  have horb {b : K} (hab : b ^ n = a ^ n) : ∃ s : ℕ, ζ ^ s * a = b := by
    have h := (mem_nthRoots hn).mpr hab
    rw [hζ.nthRoots_eq rfl, Multiset.mem_map] at h
    obtain ⟨s, -, hs⟩ := h
    exact ⟨s, hs⟩
  simp only [eval_normPolynomial]
  by_cases ha1 : a ^ n = 1
  · obtain ⟨s, hs⟩ := horb (b := 1) (by rw [ha1, one_pow])
    exact ⟨s, by rw [hs, cyclicDilogHomogenized_one_left]; exact mul_ne_zero hD1 hD⟩
  by_cases hay : a ^ n = y ^ n
  · obtain ⟨s, hs⟩ := horb (b := ζ * y) (by rw [mul_pow, hζ.pow_eq_one, one_mul, hay])
    refine ⟨s, ?_⟩
    rw [hs, cyclicDilogHomogenized_eq_pow_mul_cyclicDilog n ζ hζy, div_self hζy]
    exact mul_ne_zero hD (mul_ne_zero (pow_ne_zero _ hζy) hD1)
  · refine ⟨0, ?_⟩
    rw [pow_zero, one_mul]
    exact mul_ne_zero (cyclicDilog_ne_zero hζ.pow_eq_one ha1)
      (cyclicDilogHomogenized_ne_zero hζ.pow_eq_one
        (by rwa [mul_pow, hζ.pow_eq_one, one_mul]))

/-- The difference equation of `normPolynomial` under `x ↦ ζ x`. -/
private theorem mul_eval_normPolynomial_mul (hζ : IsPrimitiveRoot ζ n) (x y : K) :
    (1 - x ^ n) * (x - y) ^ n * (normPolynomial n ζ y).eval (ζ * x) =
      ζ ^ (n * (n - 1) / 2) * ((1 - x) ^ n * (x ^ n - y ^ n)) *
        (normPolynomial n ζ y).eval x := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have h1 := hζ.one_sub_pow_mul_cyclicDilog_mul hn x
  have h2 := hζ.pow_sub_pow_mul_cyclicDilogHomogenized_mul hn x y
  rw [eval_normPolynomial, eval_normPolynomial, cyclicDilogHomogenized_mul_mul]
  linear_combination
    ζ ^ (n * (n - 1) / 2) * (x - y) ^ n * cyclicDilogHomogenized n ζ x y * h1 -
      ζ ^ (n * (n - 1) / 2) * (1 - x) ^ n * cyclicDilog n ζ x * h2

/-- If a polynomial `P` in `x` gives the product of the reduced numerators at `(x, y, ζ ^ j z)` over
`j < n` at every point of the hypersurface, then the quotient of `P` by `normPolynomial n ζ y` is
invariant under `x ↦ ζ x`. -/
private theorem comp_mul_normPolynomial_eq [IsAlgClosed K] (hζ : IsPrimitiveRoot ζ n)
    (hyn : y ^ n ≠ 1) {P : K[X]} (hP : ∀ {x z : K}, (1 - y ^ n) * z ^ n = 1 - x ^ n →
      P.eval x = ∏ j ∈ range n, cyclicHypergeomReducedNumerator n ζ x y (ζ ^ j * z)) :
    P.comp (C ζ * X) * normPolynomial n ζ y = (normPolynomial n ζ y).comp (C ζ * X) * P := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ hyn (by rw [h, pow_zero])
  have hY : 1 - y ^ n ≠ 0 := sub_ne_zero.mpr hyn.symm
  have hζT : ζ ^ (n * (n - 1) / 2) * ζ ^ (n * (n - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd, pow_mul,
      hζ.pow_eq_one, one_pow]
  have hA : ((1 - X ^ n) * (X - C y) ^ n : K[X]) ≠ 0 := by
    refine mul_ne_zero (fun h ↦ ?_) (pow_ne_zero _ (X_sub_C_ne_zero y))
    simpa [hn.ne'] using congrArg (eval 0) h
  refine mul_left_cancel₀ hA (Polynomial.funext fun x ↦ ?_)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((1 - x ^ n) / (1 - y ^ n)) hn
  have hz' : (1 - y ^ n) * z ^ n = 1 - x ^ n := by rw [hz, mul_div_cancel₀ _ hY]
  have hPx := hζ.mul_prod_cyclicHypergeomReducedNumerator_mul_left hz'
  rw [← hP hz', ← hP (by rw [mul_pow, hζ.pow_eq_one, one_mul, hz'])] at hPx
  simp only [eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_C, eval_comp]
  linear_combination ζ ^ (n * (n - 1) / 2) * (normPolynomial n ζ y).eval x * hPx -
    P.eval x * mul_eval_normPolynomial_mul hζ x y -
    (1 - x ^ n) * (x - y) ^ n * P.eval (ζ * x) * (normPolynomial n ζ y).eval x * hζT

/-- Over an algebraically closed field, at the points of the hypersurface with `y ≠ 0` and
`y ^ n ≠ 1`, `D_ζ(1) * D_ζ(ζ y)` times the product of the reduced numerators at `(x, y, ζ ^ j z)`
over `j < n` is `n ^ n * D_ζ(x) * H(x, ζ y)`. -/
private theorem prod_reducedNumerator_of_isAlgClosed [IsAlgClosed K] (hζ : IsPrimitiveRoot ζ n)
    (hy : y ≠ 0) (hyn : y ^ n ≠ 1) (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    cyclicDilog n ζ 1 * cyclicDilog n ζ (ζ * y) *
        ∏ j ∈ range n, cyclicHypergeomReducedNumerator n ζ x y (ζ ^ j * z) =
      (n : K) ^ n * (cyclicDilog n ζ x * cyclicDilogHomogenized n ζ x (ζ * y)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ hyn (by rw [h, pow_zero])
  have hY : 1 - y ^ n ≠ 0 := sub_ne_zero.mpr hyn.symm
  set w : K[X] := C (1 - y ^ n)⁻¹ * (1 - X ^ n) with hw
  have hwx (x z : K) : z ^ n = w.eval x ↔ (1 - y ^ n) * z ^ n = 1 - x ^ n := by
    simp [hw, eq_inv_mul_iff_mul_eq₀ hY]
  -- On the hypersurface the product is a polynomial `P` in `x`.
  obtain ⟨P, hdeg, hP⟩ := hζ.exists_natDegree_le_forall_eval_eq_prod_evalEval
    (degree_coeff_cyclicHypergeomReducedNumerator_add_le n ζ y) (w := w)
    (by rw [hw]; compute_degree)
  replace hP {x z : K} (h : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
      P.eval x = ∏ j ∈ range n, cyclicHypergeomReducedNumerator n ζ x y (ζ ^ j * z) := by
    rw [hP x z ((hwx x z).mpr h)]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [← coe_evalEvalRingHom, map_cyclicHypergeomReducedNumerator]
    simp
  -- The quotient of `P` by `normPolynomial n ζ y` is invariant under `x ↦ ζ x`.
  have hinv := comp_mul_normPolynomial_eq hζ hyn hP
  -- Hence it is a polynomial, and a constant by the degrees.
  have hζ0 := hζ.ne_zero hn.ne'
  have hdvd : normPolynomial n ζ y ∣ P := by
    refine (IsAlgClosed.splits _).dvd_of_comp_mul_eq_comp_mul hinv fun a _ ↦ ?_
    obtain ⟨s, hs⟩ := exists_eval_normPolynomial_ne_zero hζ hy hyn a
    refine ⟨s, ?_⟩
    simpa [IsRoot, mul_left_iterate] using hs
  obtain ⟨c, hc⟩ := exists_eq_mul_C_of_dvd_of_natDegree_le hdvd
    (by rwa [natDegree_normPolynomial n hζ0])
  -- The point `x = 1`, `z = 0` determines the constant.
  have hc1 := hP (x := 1) (z := 0) (by simp [hn.ne'])
  simp only [mul_zero, hζ.cyclicHypergeomReducedNumerator_one_zero, prod_const, card_range] at hc1
  rw [← hP hrel, ← hc1, hc]
  simp only [eval_mul, eval_C, eval_normPolynomial, cyclicDilogHomogenized_one_left]
  ring

end Norm

section Domain

open Finset

variable {R : Type*} [CommRing R] [IsDomain R] {ζ x y z : R}

/-- `prod_reducedNumerator_of_isAlgClosed` over a domain, by descent from an algebraic closure of
its field of fractions. -/
private theorem prod_reducedNumerator_of_ne_zero (hζ : IsPrimitiveRoot ζ n) (hy : y ≠ 0)
    (hyn : y ^ n ≠ 1) (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    cyclicDilog n ζ 1 * cyclicDilog n ζ (ζ * y) *
        ∏ j ∈ range n, cyclicHypergeomReducedNumerator n ζ x y (ζ ^ j * z) =
      (n : R) ^ n * (cyclicDilog n ζ x * cyclicDilogHomogenized n ζ x (ζ * y)) := by
  let φ := (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
    (algebraMap R (FractionRing R))
  have hφ : Function.Injective φ :=
    (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R _)
  refine hφ ?_
  simpa using prod_reducedNumerator_of_isAlgClosed (hζ.map_of_injective hφ)
    ((map_ne_zero_iff φ hφ).mpr hy) (x := φ x) (y := φ y) (z := φ z)
    (by rw [← map_pow]; exact (map_ne_one_iff φ hφ).mpr hyn) (by simpa using congrArg φ hrel)

open PowerSeries in
/-- The case `y = 0`. The point `(x, 0, z)` of the hypersurface is the value at `t = 0` of the point
`(x, t, z s(t))` over `K⟦t⟧`, where `s(t) ^ n = (1 - t ^ n)⁻¹`. -/
private theorem prod_reducedNumerator_zero {K : Type*} [Field K] {ζ x z : K}
    (hζ : IsPrimitiveRoot ζ n) (hrel : z ^ n = 1 - x ^ n) :
    cyclicDilog n ζ 1 * cyclicDilog n ζ (ζ * 0) *
        ∏ j ∈ range n, cyclicHypergeomReducedNumerator n ζ x 0 (ζ ^ j * z) =
      (n : K) ^ n * (cyclicDilog n ζ x * cyclicDilogHomogenized n ζ x (ζ * 0)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hrel
  have : NeZero n := ⟨hn.ne'⟩
  have hu : constantCoeff (1 - X ^ n : K⟦X⟧) = 1 := by simp [hn.ne']
  obtain ⟨s, hs, hs0⟩ := exists_pow_eq_of_constantCoeff_eq_pow hζ.neZero'.ne one_ne_zero
    (u := (1 - X ^ n : K⟦X⟧)⁻¹) (by simp [hn.ne'])
  have hXn : (X : K⟦X⟧) ^ n ≠ 1 := fun h ↦ by simp [h] at hu
  have h := prod_reducedNumerator_of_ne_zero (hζ.map_of_injective (C_injective (R := K)))
    X_ne_zero hXn (x := C x) (z := C z * s) (by
      rw [mul_pow, hs, mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp [hu]), mul_one,
        ← map_pow, hrel, map_sub, map_one, map_pow])
  simpa [hs0] using congrArg constantCoeff h

/-- **The norm of the cyclic hypergeometric sum.** Let `ζ` be a primitive `n`-th root of unity in a
domain. On the hypersurface `(1 - y ^ n) z ^ n = 1 - x ^ n`, the product over `j < n` of the
numerators `N(x, y, ζ ^ j z)`, times `D_ζ(1) * D_ζ(ζ y)`, is
`n ^ n * (1 - x) ^ n * D_ζ(x) * H(x, ζ y)`, where `H(u, v) = ∏ k < n, (u - ζ ^ k * v) ^ k` is the
homogeneous form of `D_ζ`. Where `y ^ n = 1`, both sides are zero for `0 < n`. -/
theorem _root_.IsPrimitiveRoot.prod_cyclicHypergeomNumerator (hζ : IsPrimitiveRoot ζ n)
    (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    cyclicDilog n ζ 1 * cyclicDilog n ζ (ζ * y) *
        ∏ j ∈ range n, cyclicHypergeomNumerator n ζ x y (ζ ^ j * z) =
      (n : R) ^ n * (1 - x) ^ n * (cyclicDilog n ζ x * cyclicDilogHomogenized n ζ x (ζ * y)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  by_cases hyn : y ^ n = 1
  · have hxn : x ^ n = 1 := by
      rw [hyn, sub_self, zero_mul] at hrel
      exact (sub_eq_zero.mp hrel.symm).symm
    -- By quasi-periodicity `D_ζ(a) * (1 - a) ^ n = 0` where `a ^ n = 1`.
    have hD {a : R} (ha : a ^ n = 1) : cyclicDilog n ζ a * (1 - a) ^ n = 0 := by
      simpa [ha] using (hζ.one_sub_pow_mul_cyclicDilog_mul hn a).symm
    have hζyn : (ζ * y) ^ n = 1 := by rw [mul_pow, hζ.pow_eq_one, hyn, one_mul]
    have hleft : cyclicDilog n ζ (ζ * y) *
        ∏ j ∈ range n, cyclicHypergeomNumerator n ζ x y (ζ ^ j * z) = 0 := by
      rcases mul_eq_zero.mp (hD hζyn) with h | h
      · rw [h, zero_mul]
      have h1 : ζ * y = 1 := (sub_eq_zero.mp (pow_eq_zero_iff hn.ne' |>.mp h)).symm
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_range.mpr hn) ?_)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [cyclicHypergeomNumerator_def, sum_range_succ', h1,
        hζ.qPochhammer_eq_one_sub_pow hn, mul_pow, hζ.pow_eq_one, hxn]
    linear_combination cyclicDilog n ζ 1 * hleft -
      (n : R) ^ n * cyclicDilogHomogenized n ζ x (ζ * y) * hD hxn
  have h : cyclicDilog n ζ 1 * cyclicDilog n ζ (ζ * y) *
        ∏ j ∈ range n, cyclicHypergeomReducedNumerator n ζ x y (ζ ^ j * z) =
      (n : R) ^ n * (cyclicDilog n ζ x * cyclicDilogHomogenized n ζ x (ζ * y)) := by
    rcases eq_or_ne y 0 with rfl | hy
    · have hφ := IsFractionRing.injective R (FractionRing R)
      refine hφ ?_
      simpa using prod_reducedNumerator_zero (hζ.map_of_injective hφ)
        (x := algebraMap R _ x) (z := algebraMap R _ z)
        (by simpa [hn.ne'] using congrArg (algebraMap R (FractionRing R)) hrel)
    · exact prod_reducedNumerator_of_ne_zero hζ hy hyn hrel
  simp only [cyclicHypergeomNumerator_eq_one_sub_mul hζ.pow_eq_one, prod_mul_distrib, prod_const,
    card_range]
  linear_combination (1 - x) ^ n * h

end Domain

/-- `IsPrimitiveRoot.kms_cleared` over a field, where the difference equation of the cyclic
hypergeometric sum applies. -/
private theorem kms_cleared_of_field (hζ : IsPrimitiveRoot ζ n)
    (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    cyclicHypergeomNumerator n ζ x y z ^ n * cyclicDilogHomogenized n ζ x 1 *
        cyclicDilog n ζ (ζ * y) * cyclicDilogHomogenized n ζ z ζ =
      ζ ^ (n * (n - 1) / 2) * (1 - x ^ n) ^ n * cyclicDilog n ζ 1 *
        cyclicDilogHomogenized n ζ x (ζ * y) * cyclicDilogHomogenized n ζ (y * z) x := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  by_cases hxn : x ^ n = 1
  · -- Here `x = ζ ^ i`, and `N(x, y, z) = 0` if `i = 0`, while `H(x, 1) = 0` otherwise.
    have hzero : cyclicHypergeomNumerator n ζ x y z ^ n * cyclicDilogHomogenized n ζ x 1 = 0 := by
      have : NeZero n := ⟨hn.ne'⟩
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hxn
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [cyclicHypergeomNumerator_eq_one_sub_mul hζ.pow_eq_one, hn.ne']
      · rw [cyclicDilogHomogenized_eq_prod, Finset.prod_eq_zero (Finset.mem_range.2 hi)
          (by rw [mul_one, sub_self, zero_pow hi0]), mul_zero]
    simp [hzero, hxn, hn.ne']
  -- The product over the orbit of `z` in terms of its first factor.
  have hN (w : K) := cyclicHypergeomNumerator_eq_mul_cyclicHypergeom (n := n) (x := x)
    (fun k _ ↦ qPochhammer_ne_zero_of_pow_ne_one (x := ζ * x) hζ.pow_eq_one
      (by rwa [mul_pow, hζ.pow_eq_one, one_mul]) k) y w
  have horbit := pow_mul_cyclicDilogHomogenized_eq (x := x) (y := y) (z := z) hζ.pow_eq_one
    (f := fun j ↦ cyclicHypergeomNumerator n ζ x y (ζ ^ j * z)) fun j ↦ by
      have h := cyclicHypergeom_shift hζ hxn (z := ζ ^ j * z) (y := y)
        (by rw [pow_mul_pow_eq_pow_of_pow_eq_one hζ.pow_eq_one, hrel])
      rw [← mul_assoc ζ, ← pow_succ'] at h
      simp only [hN]
      linear_combination qPochhammer (ζ * x) ζ n * h
  have hnorm := hζ.prod_cyclicHypergeomNumerator hrel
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

/-- **The Kashaev–Mangazeev–Stroganov identity with denominators cleared.** Let `ζ` be a primitive
`n`-th root of unity in a domain, `N = TauCeti.cyclicHypergeomNumerator` and
`H = TauCeti.cyclicDilogHomogenized`. At every point `(x, y, z)` of the hypersurface
`(1 - y ^ n) z ^ n = 1 - x ^ n`,
`N(x, y, z) ^ n * H(x, 1) * D_ζ(ζ y) * H(z, ζ) =
  ζ ^ (n (n - 1) / 2) * (1 - x ^ n) ^ n * D_ζ(1) * H(x, ζ y) * H(y z, x)`.
Over a field, for `x, y ≠ 0` and `x ^ n ≠ 1`, this is equivalent to `IsPrimitiveRoot.kms` by
`TauCeti.kms_iff_cleared`; it also holds where `x = 0`, `y = 0` or `x ^ n = 1`. In the last case
both sides vanish if `n ≠ 0`. -/
theorem _root_.IsPrimitiveRoot.kms_cleared {R : Type*} [CommRing R] [IsDomain R] {ζ x y z : R}
    (hζ : IsPrimitiveRoot ζ n) (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    cyclicHypergeomNumerator n ζ x y z ^ n * cyclicDilogHomogenized n ζ x 1 *
        cyclicDilog n ζ (ζ * y) * cyclicDilogHomogenized n ζ z ζ =
      ζ ^ (n * (n - 1) / 2) * (1 - x ^ n) ^ n * cyclicDilog n ζ 1 *
        cyclicDilogHomogenized n ζ x (ζ * y) * cyclicDilogHomogenized n ζ (y * z) x := by
  have hφ := IsFractionRing.injective R (FractionRing R)
  refine hφ ?_
  simpa using kms_cleared_of_field (hζ.map_of_injective hφ) (x := algebraMap R _ x)
    (y := algebraMap R _ y) (z := algebraMap R _ z)
    (by simpa using congrArg (algebraMap R (FractionRing R)) hrel)

/-- **The Kashaev–Mangazeev–Stroganov identity.** Let `ζ` be a primitive `n`-th root of unity in a
field. At every point `(x, y, z)` of the hypersurface `(1 - y ^ n) z ^ n = 1 - x ^ n` with
`x, y ≠ 0` and `x ^ n ≠ 1`, the cyclic hypergeometric sum `f` and the cyclic dilogarithm satisfy
`f(x, y | z) ^ n * D_ζ(x⁻¹) * D_ζ(ζ y) * D_ζ(ζ / z) =
  (ζ y) ^ (n (n - 1) / 2) * D_ζ(1) * D_ζ(ζ y / x) * D_ζ(x / (y z))`.
At these points `z ≠ 0`. If moreover `x ^ n ≠ y ^ n`, then `z ^ n ≠ 1`, the three factors next to
`f(x, y | z) ^ n` are nonzero, and the identity determines `f(x, y | z) ^ n`; if `x ^ n = y ^ n`,
both sides may vanish. The field may have positive characteristic; that `n` is invertible in it
follows from the existence of `ζ`. -/
theorem _root_.IsPrimitiveRoot.kms (hζ : IsPrimitiveRoot ζ n) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxn : x ^ n ≠ 1) (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    cyclicHypergeom n ζ x y z ^ n * cyclicDilog n ζ x⁻¹ * cyclicDilog n ζ (ζ * y) *
        cyclicDilog n ζ (ζ / z) =
      (ζ * y) ^ (n * (n - 1) / 2) * cyclicDilog n ζ 1 * cyclicDilog n ζ (ζ * y / x) *
        cyclicDilog n ζ (x / (y * z)) :=
  (kms_iff_cleared hζ.pow_eq_one hx hy (ne_zero_of_one_sub_pow_mul_pow_eq hxn hrel) hxn).2
    (hζ.kms_cleared hrel)

end TauCeti
