/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Ring.QPochhammer.Quotient
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Ring.QPochhammer.Polynomial
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The cyclic hypergeometric sum

Let `ζ` be an `n`-th root of unity in a field `K`. The cyclic hypergeometric sum is the
terminating basic hypergeometric series
`f(x, y | z) = ∑ k < n, (ζ y; ζ)_k / (ζ x; ζ)_k * z ^ k`,
built from the finite q-Pochhammer products `(a; ζ)_k = ∏ i < k, (1 - a ζ ^ i)`. It is the sum in
the Kashaev–Mangazeev–Stroganov identity, which expresses `f(x, y | z) ^ n` through values of the
cyclic dilogarithm. The sum is defined with the total division of `K`.

Its denominators are nonzero as soon as `x ^ n ≠ 1`, by `TauCeti.qPochhammer_ne_zero_of_pow_ne_one`.
Now let `ζ` be primitive. The product over a full period is
`(a; ζ)_n = 1 - a ^ n`, and on the hypersurface `(1 - y ^ n) z ^ n = 1 - x ^ n` with `x ^ n ≠ 1`
the summand, extended to integer indices by the regular quotients `List.qPochhammerRatio`, is
periodic of period `n`, while the sum satisfies the difference equation
`(1 - z) f(x, y | z) = (x - ζ y z) f(x, y | ζ z)`. On the diagonal `x = y`, when no denominator
vanishes, the sum is the geometric sum `∑ k < n, z ^ k` for every `ζ`.

Multiplying the sum by the full denominator `(ζ x; ζ)_n` gives an expression without division,
`TauCeti.cyclicHypergeomNumerator`, which is defined over every commutative ring.

## Main definitions

* `TauCeti.cyclicHypergeom n ζ x y z`: the cyclic hypergeometric sum `f(x, y | z)`.
* `TauCeti.cyclicHypergeomNumerator n ζ x y z`: the sum with its denominators cleared,
  `∑ k < n, (ζ y; ζ)_k * (ζ ^ (k + 1) x; ζ)_(n - k) * z ^ k`.
* `TauCeti.cyclicHypergeomReducedNumerator n ζ x y z`: the numerator without its factor `1 - x`.

## Main results

* `IsPrimitiveRoot.qPochhammer_eq_one_sub_pow`: `(a; ζ)_n = 1 - a ^ n` for a primitive `n`-th
  root of unity `ζ`.
* `TauCeti.pow_ne_one_of_one_sub_pow_mul_pow_eq`,
  `TauCeti.mul_div_pow_ne_one_of_one_sub_pow_mul_pow_eq`: at a point of the hypersurface with
  `x ^ n ≠ y ^ n`, neither `z ^ n` nor `(y * z / x) ^ n` is `1`.
* `TauCeti.ne_zero_of_one_sub_pow_mul_pow_eq`: at a point of the hypersurface with `x ^ n ≠ 1` the
  coordinate `z` is nonzero.
* `List.qPochhammerRatio_add_mul_zpow`: the integer-indexed summand of the cyclic hypergeometric
  sum is periodic of period `n` on the hypersurface.
* `TauCeti.map_cyclicHypergeom`: field homomorphisms preserve the sum.
* `TauCeti.cyclicHypergeom_shift`: the difference equation.
* `TauCeti.cyclicHypergeom_self`: the diagonal geometric sum.
* `TauCeti.cyclicHypergeomNumerator_eq_mul_cyclicHypergeom`: where no denominator vanishes, the
  numerator is `(ζ x; ζ)_n * f(x, y | z)`.
* `TauCeti.cyclicHypergeomNumerator_eq_one_sub_mul`: for `ζ ^ n = 1` the numerator is `1 - x` times
  the reduced numerator.
* `IsPrimitiveRoot.mul_cyclicHypergeomReducedNumerator_mul_left`,
  `IsPrimitiveRoot.mul_prod_cyclicHypergeomReducedNumerator_mul_left`: the difference equations for
  `x ↦ ζ x` of the reduced numerator and of its product over the points `(x, y, ζ ^ j z)`, `j < n`.
* `TauCeti.degree_coeff_cyclicHypergeomReducedNumerator_add_le`: the reduced numerator has total
  degree at most `n - 1` in `x` and `z`.
* `IsPrimitiveRoot.cyclicHypergeomReducedNumerator_one_zero`: its value at `x = 1`, `z = 0` is `n`.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238, Appendix A, Proposition 8.1 and equation (56).
-/

public section

open Finset

namespace TauCeti

/-- Over a full period of a primitive `n`-th root of unity `ζ` in a domain, the q-Pochhammer
product is `(a; ζ)_n = 1 - a ^ n`. -/
theorem _root_.IsPrimitiveRoot.qPochhammer_eq_one_sub_pow {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (a : R) :
    qPochhammer a ζ n = 1 - a ^ n := by
  rw [qPochhammer_def, ← hζ.prod_one_sub_pow_mul hn a]
  exact prod_congr rfl fun i _ ↦ by ring

/-- At a point of the hypersurface `(1 - y ^ n) z ^ n = 1 - x ^ n` with `x ^ n ≠ 1` the coordinate
`z` is nonzero. -/
theorem ne_zero_of_one_sub_pow_mul_pow_eq {S : Type*} [Ring S] {n : ℕ} {x y z : S}
    (hx : x ^ n ≠ 1) (h : (1 - y ^ n) * z ^ n = 1 - x ^ n) : z ≠ 0 := by
  rintro rfl
  rw [zero_pow fun hn ↦ hx (by rw [hn, pow_zero]), mul_zero] at h
  exact hx (sub_eq_zero.mp h.symm).symm

/-- At a point of the hypersurface `(1 - y ^ n) z ^ n = 1 - x ^ n` with `x ^ n ≠ y ^ n`, also
`z ^ n ≠ 1`. -/
theorem pow_ne_one_of_one_sub_pow_mul_pow_eq {S : Type*} [Ring S] {n : ℕ} {x y z : S}
    (hxy : x ^ n ≠ y ^ n) (h : (1 - y ^ n) * z ^ n = 1 - x ^ n) : z ^ n ≠ 1 := fun hz ↦
  hxy (by simpa [hz] using h.symm)

/-- At a point of the hypersurface `(1 - y ^ n) z ^ n = 1 - x ^ n` with `x ^ n ≠ y ^ n`, also
`(y * z / x) ^ n ≠ 1`. -/
theorem mul_div_pow_ne_one_of_one_sub_pow_mul_pow_eq {K : Type*} [Field K] {n : ℕ} {x y z : K}
    (hxy : x ^ n ≠ y ^ n) (h : (1 - y ^ n) * z ^ n = 1 - x ^ n) : (y * z / x) ^ n ≠ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hn : n ≠ 0 := by rintro rfl; simp at hxy
    simp [hn]
  rw [div_pow, mul_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero n hx)]
  exact fun hw ↦ pow_ne_one_of_one_sub_pow_mul_pow_eq hxy h (by linear_combination h + hw)

end TauCeti

namespace List

variable {K : Type*} [Field K] {n : ℕ}

/-- **Periodicity of the cyclic hypergeometric summand.** Let `ζ` be a primitive `n`-th root of
unity, `x ^ n ≠ 1` and `(1 - y ^ n) z ^ n = 1 - x ^ n`. Then the integer-indexed summand
`(ζ y; ζ)_j / (ζ x; ζ)_j * z ^ j`, given by the regular quotient, takes the same value at `j` and
at `j + n`. Here every index is admissible, by `List.mem_qPochhammerRatioDomain_of_pow_ne_one`. -/
theorem qPochhammerRatio_add_mul_zpow {ζ : Kˣ} {x y z : K} (hζ : IsPrimitiveRoot (ζ : K) n)
    (hx : x ^ n ≠ 1) (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) {j : ℤ}
    (h : j ∈ [↑ζ * y].qPochhammerRatioDomain [↑ζ * x] ζ)
    (h' : j + n ∈ [↑ζ * y].qPochhammerRatioDomain [↑ζ * x] ζ) :
    [↑ζ * y].qPochhammerRatio [↑ζ * x] ζ (j + n) h' * z ^ (j + n) =
      [↑ζ * y].qPochhammerRatio [↑ζ * x] ζ j h * z ^ j := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hx (by rw [h0, pow_zero])
  have hx' : 1 - x ^ n ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hy : y ^ n ≠ 1 := fun hy ↦ hx' (by rw [← hrel, hy, sub_self, zero_mul])
  have hz : z ≠ 0 := TauCeti.ne_zero_of_one_sub_pow_mul_pow_eq hx hrel
  have hζn : (ζ : K) ^ n = 1 := hζ.pow_eq_one
  have hmem (i : ℤ) : i ∈ [↑ζ * y].qPochhammerRatioDomain [↑ζ * x] ζ :=
    mem_qPochhammerRatioDomain_of_pow_ne_one hζn (by simpa [mul_pow, hζn] using hy)
      (by simpa [mul_pow, hζn] using hx) i
  have hadj (i : ℤ) :
      [↑ζ * y].qPochhammerRatio [↑ζ * x] ζ (i + 1) (hmem (i + 1)) * (1 - ↑ζ * x * ↑(ζ ^ i)) =
        [↑ζ * y].qPochhammerRatio [↑ζ * x] ζ i (hmem i) * (1 - ↑ζ * y * ↑(ζ ^ i)) := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
      qPochhammerRatio_add_one_mul (hmem i) (hmem (i + 1))
  have hper := TauCeti.mul_qPochhammer_eq_of_add_one_mul
    (r := fun i ↦ [↑ζ * y].qPochhammerRatio [↑ζ * x] ζ i (hmem i)) hadj j n
  rw [hζ.qPochhammer_eq_one_sub_pow hn, hζ.qPochhammer_eq_one_sub_pow hn,
    TauCeti.mul_zpow_pow_eq_pow_of_pow_eq_one hζn, TauCeti.mul_zpow_pow_eq_pow_of_pow_eq_one hζn]
    at hper
  simp only [mul_pow, hζn, one_mul] at hper
  have hkey : [↑ζ * y].qPochhammerRatio [↑ζ * x] ζ (j + n) h' * z ^ n =
      [↑ζ * y].qPochhammerRatio [↑ζ * x] ζ j h := by
    refine mul_right_cancel₀ hx' ?_
    calc [↑ζ * y].qPochhammerRatio [↑ζ * x] ζ (j + n) h' * z ^ n * (1 - x ^ n)
        = [↑ζ * y].qPochhammerRatio [↑ζ * x] ζ (j + n) h' * (1 - x ^ n) * z ^ n := by ring
      _ = [↑ζ * y].qPochhammerRatio [↑ζ * x] ζ j h * ((1 - y ^ n) * z ^ n) := by
        rw [hper]
        ring
      _ = [↑ζ * y].qPochhammerRatio [↑ζ * x] ζ j h * (1 - x ^ n) := by rw [hrel]
  rw [zpow_add₀ hz, zpow_natCast, mul_comm (z ^ j), ← mul_assoc, hkey]

end List

namespace TauCeti

section Field

variable {K : Type*} [Field K]

/-- The cyclic hypergeometric sum `f(x, y | z) = ∑ k < n, (ζ y; ζ)_k / (ζ x; ζ)_k * z ^ k`,
defined with the total division of `K`. -/
def cyclicHypergeom (n : ℕ) (ζ x y z : K) : K :=
  ∑ k ∈ range n, qPochhammer (ζ * y) ζ k / qPochhammer (ζ * x) ζ k * z ^ k

/-- The defining formula of `cyclicHypergeom`. -/
theorem cyclicHypergeom_def (n : ℕ) (ζ x y z : K) :
    cyclicHypergeom n ζ x y z =
      ∑ k ∈ range n, qPochhammer (ζ * y) ζ k / qPochhammer (ζ * x) ζ k * z ^ k :=
  (rfl)

/-- The cyclic hypergeometric sum with its q-Pochhammer products written out:
`∑ k < n, (∏ j < k, (1 - ζ ^ (j + 1) y)) / (∏ j < k, (1 - ζ ^ (j + 1) x)) * z ^ k`. -/
theorem cyclicHypergeom_eq_sum_prod (n : ℕ) (ζ x y z : K) :
    cyclicHypergeom n ζ x y z = ∑ k ∈ range n,
      (∏ j ∈ range k, (1 - ζ ^ (j + 1) * y)) / (∏ j ∈ range k, (1 - ζ ^ (j + 1) * x)) *
        z ^ k := by
  simp only [cyclicHypergeom_def, qPochhammer_def]
  refine sum_congr rfl fun k _ ↦ ?_
  congr 2 <;> exact prod_congr rfl fun j _ ↦ by ring

/-- The empty cyclic hypergeometric sum vanishes. -/
@[simp] theorem cyclicHypergeom_zero (ζ x y z : K) : cyclicHypergeom 0 ζ x y z = 0 := by
  simp [cyclicHypergeom_def]

/-- At order one the cyclic hypergeometric sum is its constant term `1`. -/
@[simp] theorem cyclicHypergeom_one (ζ x y z : K) : cyclicHypergeom 1 ζ x y z = 1 := by
  simp [cyclicHypergeom_def]

/-- A field homomorphism maps the cyclic hypergeometric sum to the sum at the images of its
parameters, including where a denominator vanishes. -/
@[simp] theorem map_cyclicHypergeom {L F : Type*} [Field L] [FunLike F K L] [RingHomClass F K L]
    (f : F) (n : ℕ) (ζ x y z : K) :
    f (cyclicHypergeom n ζ x y z) = cyclicHypergeom n (f ζ) (f x) (f y) (f z) := by
  simp [cyclicHypergeom_def, map_qPochhammer]

variable {n : ℕ} {ζ x y z : K}

/-- The telescoping step of `cyclicHypergeom_shift`, for coefficients `c` with `c 0 = 1`,
`c (k + 1) (1 - ζ ^ (k + 1) x) = c k (1 - ζ ^ (k + 1) y)` and `c n z ^ n = 1`. -/
private theorem one_sub_mul_sum_eq_of_add_one_mul {c : ℕ → K} (hζ : ζ ^ n = 1) (h0 : c 0 = 1)
    (hrec : ∀ k, c (k + 1) * (1 - ζ ^ (k + 1) * x) = c k * (1 - ζ ^ (k + 1) * y))
    (hend : c n * z ^ n = 1) :
    (1 - z) * ∑ k ∈ range n, c k * z ^ k =
      (x - ζ * y * z) * ∑ k ∈ range n, c k * (ζ * z) ^ k := by
  set g : ℕ → K := fun k ↦ c k * (1 - ζ ^ k * x) * z ^ k with hg
  have hgn : g n = g 0 := by
    simp only [hg, hζ, h0, pow_zero, one_mul, mul_one]
    linear_combination (1 - x) * hend
  have hterm (k : ℕ) : (1 - z) * (c k * z ^ k) - (x - ζ * y * z) * (c k * (ζ * z) ^ k) =
      g k - g (k + 1) := by
    simp only [hg]
    rw [hrec k]
    ring
  rw [← sub_eq_zero, mul_sum, mul_sum, ← sum_sub_distrib, sum_congr rfl fun k _ ↦ hterm k,
    sum_range_sub', hgn, sub_self]

/-- **The difference equation of the cyclic hypergeometric sum.** If `ζ` is a primitive `n`-th
root of unity, `x ^ n ≠ 1` and `(1 - y ^ n) z ^ n = 1 - x ^ n`, then
`(1 - z) f(x, y | z) = (x - ζ y z) f(x, y | ζ z)`. -/
theorem cyclicHypergeom_shift (hζ : IsPrimitiveRoot ζ n) (hx : x ^ n ≠ 1)
    (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    (1 - z) * cyclicHypergeom n ζ x y z = (x - ζ * y * z) * cyclicHypergeom n ζ x y (ζ * z) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ hx (by rw [h, pow_zero])
  have hx' : 1 - x ^ n ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hden := qPochhammer_ne_zero_of_pow_ne_one (x := ζ * x) hζ.pow_eq_one
    (by rwa [mul_pow, hζ.pow_eq_one, one_mul])
  rw [cyclicHypergeom_def, cyclicHypergeom_def]
  refine one_sub_mul_sum_eq_of_add_one_mul
    (c := fun k ↦ qPochhammer (ζ * y) ζ k / qPochhammer (ζ * x) ζ k) hζ.pow_eq_one (by simp)
    (fun k ↦ ?_) ?_
  · have e (w : K) : 1 - ζ * w * ζ ^ k = 1 - ζ ^ (k + 1) * w := by ring
    have hk := hden k
    have hfac : 1 - ζ ^ (k + 1) * x ≠ 0 := by
      have h := hden (k + 1)
      rw [qPochhammer_succ, e] at h
      exact right_ne_zero_of_mul h
    rw [qPochhammer_succ, qPochhammer_succ, e, e]
    field_simp
  · simp only [hζ.qPochhammer_eq_one_sub_pow hn, mul_pow, hζ.pow_eq_one, one_mul]
    field_simp
    linear_combination hrel

/-- On the diagonal `x = y`, if no denominator `(ζ x; ζ)_k` with `k < n` vanishes, the cyclic
hypergeometric sum is the geometric sum `∑ k < n, z ^ k`. -/
theorem cyclicHypergeom_self (h : ∀ k < n, qPochhammer (ζ * x) ζ k ≠ 0) :
    cyclicHypergeom n ζ x x z = ∑ k ∈ range n, z ^ k := by
  rw [cyclicHypergeom_def]
  exact sum_congr rfl fun k hk ↦ by rw [div_self (h k (mem_range.mp hk)), one_mul]

end Field

section Numerator

variable {R : Type*} [CommRing R]

/-- The cyclic hypergeometric sum with its denominators cleared:
`∑ k < n, (ζ y; ζ)_k * (ζ ^ (k + 1) x; ζ)_(n - k) * z ^ k`. Where the denominators of
`TauCeti.cyclicHypergeom` do not vanish it is `(ζ x; ζ)_n * f(x, y | z)`. -/
def cyclicHypergeomNumerator (n : ℕ) (ζ x y z : R) : R :=
  ∑ k ∈ range n, qPochhammer (ζ * y) ζ k * qPochhammer (ζ ^ (k + 1) * x) ζ (n - k) * z ^ k

/-- The defining formula of `cyclicHypergeomNumerator`. -/
theorem cyclicHypergeomNumerator_def (n : ℕ) (ζ x y z : R) :
    cyclicHypergeomNumerator n ζ x y z =
      ∑ k ∈ range n,
        qPochhammer (ζ * y) ζ k * qPochhammer (ζ ^ (k + 1) * x) ζ (n - k) * z ^ k :=
  (rfl)

/-- At order zero the sum is empty. -/
@[simp] theorem cyclicHypergeomNumerator_zero (ζ x y z : R) :
    cyclicHypergeomNumerator 0 ζ x y z = 0 := by
  simp [cyclicHypergeomNumerator_def]

/-- At order one the numerator is the full denominator `1 - ζ x`. -/
@[simp] theorem cyclicHypergeomNumerator_one (ζ x y z : R) :
    cyclicHypergeomNumerator 1 ζ x y z = 1 - ζ * x := by
  simp [cyclicHypergeomNumerator_def]

/-- A ring homomorphism maps the numerator to the numerator at the images of its parameters. -/
@[simp] theorem map_cyclicHypergeomNumerator {S F : Type*} [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (n : ℕ) (ζ x y z : R) :
    f (cyclicHypergeomNumerator n ζ x y z) =
      cyclicHypergeomNumerator n (f ζ) (f x) (f y) (f z) := by
  simp [cyclicHypergeomNumerator_def, map_qPochhammer]

/-- If no denominator `(ζ x; ζ)_k` with `k < n` vanishes, the numerator is the cyclic
hypergeometric sum times `(ζ x; ζ)_n`. -/
theorem cyclicHypergeomNumerator_eq_mul_cyclicHypergeom {K : Type*} [Field K] {n : ℕ}
    {ζ x : K} (h : ∀ k < n, qPochhammer (ζ * x) ζ k ≠ 0) (y z : K) :
    cyclicHypergeomNumerator n ζ x y z =
      qPochhammer (ζ * x) ζ n * cyclicHypergeom n ζ x y z := by
  rw [cyclicHypergeomNumerator_def, cyclicHypergeom_def, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.mp hk
  have hsplit := qPochhammer_add (ζ * x) ζ k (n - k)
  rw [Nat.add_sub_cancel' hk'.le, mul_right_comm, ← pow_succ'] at hsplit
  rw [hsplit]
  field_simp [h k hk']

/-- The numerator of the cyclic hypergeometric sum without its factor `1 - x`:
`∑ k < n, (ζ y; ζ)_k * (ζ ^ (k + 1) x; ζ)_(n - 1 - k) * z ^ k`. For `ζ ^ n = 1` the numerator is
`1 - x` times this sum, by `TauCeti.cyclicHypergeomNumerator_eq_one_sub_mul`. -/
def cyclicHypergeomReducedNumerator (n : ℕ) (ζ x y z : R) : R :=
  ∑ k ∈ range n, qPochhammer (ζ * y) ζ k * qPochhammer (ζ ^ (k + 1) * x) ζ (n - 1 - k) * z ^ k

/-- The defining formula of `cyclicHypergeomReducedNumerator`. -/
theorem cyclicHypergeomReducedNumerator_def (n : ℕ) (ζ x y z : R) :
    cyclicHypergeomReducedNumerator n ζ x y z =
      ∑ k ∈ range n,
        qPochhammer (ζ * y) ζ k * qPochhammer (ζ ^ (k + 1) * x) ζ (n - 1 - k) * z ^ k :=
  (rfl)

/-- At order zero the sum is empty. -/
@[simp] theorem cyclicHypergeomReducedNumerator_zero (ζ x y z : R) :
    cyclicHypergeomReducedNumerator 0 ζ x y z = 0 := by
  simp [cyclicHypergeomReducedNumerator_def]

/-- At order one the reduced numerator is `1`. -/
@[simp] theorem cyclicHypergeomReducedNumerator_one (ζ x y z : R) :
    cyclicHypergeomReducedNumerator 1 ζ x y z = 1 := by
  simp [cyclicHypergeomReducedNumerator_def]

/-- A ring homomorphism maps the reduced numerator to the reduced numerator at the images of its
parameters. -/
@[simp] theorem map_cyclicHypergeomReducedNumerator {S F : Type*} [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (n : ℕ) (ζ x y z : R) :
    f (cyclicHypergeomReducedNumerator n ζ x y z) =
      cyclicHypergeomReducedNumerator n (f ζ) (f x) (f y) (f z) := by
  simp [cyclicHypergeomReducedNumerator_def, map_qPochhammer]

/-- If `ζ ^ n = 1`, the numerator of the cyclic hypergeometric sum is `1 - x` times the reduced
numerator. -/
theorem cyclicHypergeomNumerator_eq_one_sub_mul {n : ℕ} {ζ : R} (hζ : ζ ^ n = 1) (x y z : R) :
    cyclicHypergeomNumerator n ζ x y z = (1 - x) * cyclicHypergeomReducedNumerator n ζ x y z := by
  rw [cyclicHypergeomNumerator_def, cyclicHypergeomReducedNumerator_def, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.mp hk
  have h : ζ ^ (k + 1) * x * ζ ^ (n - 1 - k) = x := by
    rw [mul_right_comm, ← pow_add, show k + 1 + (n - 1 - k) = n by omega, hζ, one_mul]
  rw [show n - k = n - 1 - k + 1 by omega, qPochhammer_succ, h]
  ring

/-- For a primitive `n`-th root of unity `ζ` in a domain, the reduced numerator is `n` at `x = 1`
and `z = 0`. -/
theorem _root_.IsPrimitiveRoot.cyclicHypergeomReducedNumerator_one_zero [IsDomain R] {n : ℕ}
    {ζ : R} (hζ : IsPrimitiveRoot ζ n) (y : R) :
    cyclicHypergeomReducedNumerator n ζ 1 y 0 = n := by
  rcases n with _ | m
  · simp
  rw [cyclicHypergeomReducedNumerator_def, sum_range_succ',
    sum_eq_zero fun k _ ↦ by rw [zero_pow k.succ_ne_zero, mul_zero]]
  simp [qPochhammer_self, hζ.prod_one_sub_pow_eq_order]

/-- **The difference equation in `x`.** For a primitive `n`-th root of unity `ζ` in a domain, on the
hypersurface `(1 - y ^ n) z ^ n = 1 - x ^ n`, the numerator `N` and the reduced numerator `G` of the
cyclic hypergeometric sum satisfy `z (x - y) G(ζ x, y, z) = (x - y z) N(x, y, z)`. -/
theorem _root_.IsPrimitiveRoot.mul_cyclicHypergeomReducedNumerator_mul_left
    [IsDomain R] {n : ℕ} {ζ x y z : R} (hζ : IsPrimitiveRoot ζ n)
    (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    z * (x - y) * cyclicHypergeomReducedNumerator n ζ (ζ * x) y z =
      (x - y * z) * cyclicHypergeomNumerator n ζ x y z := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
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
      cyclicHypergeomReducedNumerator n ζ (ζ * x) y z - a * ∑ k ∈ range n, ζ ^ (k + 1) * b k := by
    rw [cyclicHypergeomReducedNumerator_def, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by simp only [hb]; ring
  rw [hsplit] at h1 h2
  linear_combination y * z * h1 - x * h2

/-- **The difference equation in `x` of the norm.** For a primitive `n`-th root of unity `ζ` in a
domain, on the hypersurface `(1 - y ^ n) z ^ n = 1 - x ^ n`, the product `M(x)` of the reduced
numerators at `(x, y, ζ ^ j z)` over `j < n` satisfies
`ζ ^ (n (n - 1) / 2) (1 - x ^ n) (x - y) ^ n M(ζ x) = (1 - x) ^ n (x ^ n - y ^ n) M(x)`. -/
theorem _root_.IsPrimitiveRoot.mul_prod_cyclicHypergeomReducedNumerator_mul_left
    [IsDomain R] {n : ℕ} {ζ x y z : R} (hζ : IsPrimitiveRoot ζ n)
    (hrel : (1 - y ^ n) * z ^ n = 1 - x ^ n) :
    ζ ^ (n * (n - 1) / 2) * ((1 - x ^ n) * (x - y) ^ n) *
        ∏ j ∈ range n, cyclicHypergeomReducedNumerator n ζ (ζ * x) y (ζ ^ j * z) =
      (1 - x) ^ n * (x ^ n - y ^ n) *
        ∏ j ∈ range n, cyclicHypergeomReducedNumerator n ζ x y (ζ ^ j * z) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have h := prod_congr (rfl : range n = range n) fun j _ ↦
    hζ.mul_cyclicHypergeomReducedNumerator_mul_left (x := x) (y := y) (z := ζ ^ j * z)
      (by rw [pow_mul_pow_eq_pow_of_pow_eq_one hζ.pow_eq_one, hrel])
  have hprod : ∏ j ∈ range n, (x - y * (ζ ^ j * z)) = x ^ n - (y * z) ^ n := by
    rw [← hζ.prod_sub_pow_mul hn]
    exact prod_congr rfl fun j _ ↦ by ring
  simp only [cyclicHypergeomNumerator_eq_one_sub_mul hζ.pow_eq_one, prod_mul_distrib, prod_const,
    card_range, hprod] at h
  rw [prod_pow_eq_pow_sum, sum_range_id] at h
  set A := ∏ j ∈ range n, cyclicHypergeomReducedNumerator n ζ (ζ * x) y (ζ ^ j * z)
  set B := ∏ j ∈ range n, cyclicHypergeomReducedNumerator n ζ x y (ζ ^ j * z)
  linear_combination (1 - y ^ n) * h - ζ ^ (n * (n - 1) / 2) * (x - y) ^ n * A * hrel -
    y ^ n * (1 - x) ^ n * B * hrel

open Polynomial in
/-- The total degree of the reduced numerator, as a polynomial in `x` and `z`, is at most
`n - 1`. -/
theorem degree_coeff_cyclicHypergeomReducedNumerator_add_le (n : ℕ) (ζ y : R) (k : ℕ) :
    ((cyclicHypergeomReducedNumerator n (C (C ζ)) (C X) (C (C y)) (X : R[X][X])).coeff k).degree +
      k ≤ (n - 1 : ℕ) := by
  -- The coefficient of `z ^ i` is a product of `n - 1 - i` linear polynomials in `x`.
  let q (i : ℕ) : R[X] :=
    qPochhammer (C ζ * C y) (C ζ) i * qPochhammer (C ζ ^ (i + 1) * X) (C ζ) (n - 1 - i)
  have hq (i : ℕ) : (q i).natDegree ≤ n - 1 - i := by
    have h1 : (qPochhammer (C ζ * C y) (C ζ) i).natDegree = 0 := by
      rw [← C_mul, ← map_qPochhammer (C : R →+* R[X]), natDegree_C]
    refine natDegree_mul_le.trans ?_
    rw [h1, zero_add, ← C_pow]
    exact natDegree_qPochhammer_le _ _ _
  have hsum : cyclicHypergeomReducedNumerator n (C (C ζ)) (C X) (C (C y)) (X : R[X][X]) =
      ∑ i ∈ range n, C (q i) * X ^ i := by
    simp [cyclicHypergeomReducedNumerator_def, q, map_qPochhammer (C : R[X] →+* R[X][X])]
  rw [hsum, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split_ifs with hk
  · calc (q k).degree + k ≤ (n - 1 - k : ℕ) + (k : WithBot ℕ) := by
          gcongr
          exact degree_le_of_natDegree_le (hq k)
      _ = (n - 1 : ℕ) := by exact_mod_cast (by omega : n - 1 - k + k = n - 1)
  · simp

end Numerator

end TauCeti
