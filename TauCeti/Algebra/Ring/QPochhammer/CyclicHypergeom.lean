/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Ring.QPochhammer.Quotient
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The cyclic hypergeometric sum

Let `ζ` be an `n`-th root of unity in a field `K`. The cyclic hypergeometric sum is the
terminating basic hypergeometric series
`f(x, y | z) = ∑ k < n, (ζ y; ζ)_k / (ζ x; ζ)_k * z ^ k`,
built from the finite q-Pochhammer products `(a; ζ)_k = ∏ i < k, (1 - a ζ ^ i)`. It is the sum in
the Kashaev–Mangazeev–Stroganov identity, which expresses `f(x, y | z) ^ n` through values of the
cyclic dilogarithm. The sum is defined with the total division of `K`.

If `ζ ^ n = 1` and `a ^ n ≠ 1`, no product `(a; ζ)_k` vanishes, so the denominators of the sum are
nonzero as soon as `x ^ n ≠ 1`. Now let `ζ` be primitive. The product over a full period is
`(a; ζ)_n = 1 - a ^ n`, and on the hypersurface `(1 - y ^ n) z ^ n = 1 - x ^ n` with `x ^ n ≠ 1`
the summand, extended to integer indices by the regular quotients `List.qPochhammerRatio`, is
periodic of period `n`, while the sum satisfies the difference equation
`(1 - z) f(x, y | z) = (x - ζ y z) f(x, y | ζ z)`. On the diagonal `x = y`, when no denominator
vanishes, the sum is the geometric sum `∑ k < n, z ^ k` for every `ζ`.

## Main definitions

* `TauCeti.cyclicHypergeom n ζ x y z`: the cyclic hypergeometric sum `f(x, y | z)`.

## Main results

* `TauCeti.qPochhammer_ne_zero_of_pow_ne_one`: `(a; ζ)_k ≠ 0` if `ζ ^ n = 1` and `a ^ n ≠ 1`.
* `IsPrimitiveRoot.qPochhammer_eq_one_sub_pow`: `(a; ζ)_n = 1 - a ^ n` for a primitive `n`-th
  root of unity `ζ`.
* `List.mem_qPochhammerRatioDomain_of_pow_ne_one`: at an `n`-th root of unity, every integer
  index is admissible for the regular quotient if no parameter has `n`-th power `1`.
* `List.qPochhammerRatio_add_mul_zpow`: the integer-indexed summand of the cyclic hypergeometric
  sum is periodic of period `n` on the hypersurface.
* `TauCeti.map_cyclicHypergeom`: field homomorphisms preserve the sum.
* `TauCeti.cyclicHypergeom_shift`: the difference equation.
* `TauCeti.cyclicHypergeom_self`: the diagonal geometric sum.

## References

* S. Garoufalidis and D. Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55
  (2021), 219–238, Appendix A, Proposition 8.1 and equation (56).
-/

public section

open Finset

namespace TauCeti

section RootOfUnity

variable {R : Type*} [CommRing R] {n : ℕ} {ζ : R}

/-- If `ζ ^ n = 1` and `a ^ n ≠ 1`, no q-Pochhammer product `(a; ζ)_k` vanishes in a ring without
zero divisors. -/
theorem qPochhammer_ne_zero_of_pow_ne_one [NoZeroDivisors R] {a : R} (hζ : ζ ^ n = 1)
    (ha : a ^ n ≠ 1) (k : ℕ) : qPochhammer a ζ k ≠ 0 := by
  have : Nontrivial R := nontrivial_of_ne _ _ ha
  rw [Ne, qPochhammer_eq_zero_iff]
  rintro ⟨i, -, hi⟩
  refine ha ?_
  calc a ^ n = (ζ ^ n) ^ i * a ^ n := by rw [hζ, one_pow, one_mul]
    _ = (a * ζ ^ i) ^ n := by ring
    _ = 1 := by rw [hi, one_pow]

/-- Over a full period of a primitive `n`-th root of unity `ζ` in a domain, the q-Pochhammer
product is `(a; ζ)_n = 1 - a ^ n`. -/
theorem _root_.IsPrimitiveRoot.qPochhammer_eq_one_sub_pow [IsDomain R]
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (a : R) : qPochhammer a ζ n = 1 - a ^ n := by
  rw [qPochhammer_def, ← hζ.prod_one_sub_pow_mul hn a]
  exact prod_congr rfl fun i _ ↦ by ring

end RootOfUnity

section Field

variable {K : Type*} [Field K]

/-- If `r (i + 1) (1 - a ζ ^ i) = r i (1 - b ζ ^ i)` for every integer `i`, then
`r (j + m) (a ζ ^ j; ζ)_m = r j (b ζ ^ j; ζ)_m`. -/
private theorem mul_qPochhammer_eq_of_add_one_mul {ζ a b : K} (hζ : ζ ≠ 0) {r : ℤ → K}
    (hadj : ∀ i : ℤ, r (i + 1) * (1 - a * ζ ^ i) = r i * (1 - b * ζ ^ i)) (j : ℤ) (m : ℕ) :
    r (j + m) * qPochhammer (a * ζ ^ j) ζ m = r j * qPochhammer (b * ζ ^ j) ζ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfac (c : K) : c * ζ ^ j * ζ ^ m = c * ζ ^ (j + m) := by
      rw [zpow_add₀ hζ, zpow_natCast, mul_assoc]
    rw [qPochhammer_succ, qPochhammer_succ, hfac, hfac, Nat.cast_succ, ← add_assoc]
    calc r (j + m + 1) * (qPochhammer (a * ζ ^ j) ζ m * (1 - a * ζ ^ (j + m)))
        = qPochhammer (a * ζ ^ j) ζ m * (r (j + m + 1) * (1 - a * ζ ^ (j + m))) := by ring
      _ = r (j + m) * qPochhammer (a * ζ ^ j) ζ m * (1 - b * ζ ^ (j + m)) := by
        rw [hadj]
        ring
      _ = r j * (qPochhammer (b * ζ ^ j) ζ m * (1 - b * ζ ^ (j + m))) := by
        rw [ih]
        ring

end Field

end TauCeti

namespace List

variable {K : Type*} [Field K] {n : ℕ}

/-- At an `n`-th root of unity `q`, every integer index is admissible for the regular quotient of
q-Pochhammer products whose parameters all have `n`-th power different from `1`. -/
theorem mem_qPochhammerRatioDomain_of_pow_ne_one {A B : List K} {q : Kˣ} (hq : (q : K) ^ n = 1)
    (hA : ∀ a ∈ A, a ^ n ≠ 1) (hB : ∀ b ∈ B, b ^ n ≠ 1) (j : ℤ) :
    j ∈ A.qPochhammerRatioDomain B q := by
  have hqj : ((q : K) ^ j) ^ n = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hq, one_zpow]
  have hpow (c : K) (hc : c ^ n ≠ 1) : (c * (q ^ j : Kˣ)) ^ n ≠ 1 := by
    rwa [Units.val_zpow_eq_zpow_val, mul_pow, hqj, mul_one]
  rw [mem_qPochhammerRatioDomain_iff]
  split_ifs
  · refine prod_isUnit fun p hp ↦ ?_
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hp
    exact (TauCeti.qPochhammer_ne_zero_of_pow_ne_one hq (hB b hb) _).isUnit
  · refine prod_isUnit fun p hp ↦ ?_
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hp
    exact (TauCeti.qPochhammer_ne_zero_of_pow_ne_one hq (hpow a (hA a ha)) _).isUnit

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
  have hz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne', mul_zero] at hrel
    exact hx' hrel.symm
  have hζn : (ζ : K) ^ n = 1 := hζ.pow_eq_one
  have hmem (i : ℤ) : i ∈ [↑ζ * y].qPochhammerRatioDomain [↑ζ * x] ζ :=
    mem_qPochhammerRatioDomain_of_pow_ne_one hζn (by simpa [mul_pow, hζn] using hy)
      (by simpa [mul_pow, hζn] using hx) i
  have hadj (i : ℤ) :
      [↑ζ * y].qPochhammerRatio [↑ζ * x] ζ (i + 1) (hmem (i + 1)) * (1 - ↑ζ * x * (ζ : K) ^ i) =
        [↑ζ * y].qPochhammerRatio [↑ζ * x] ζ i (hmem i) * (1 - ↑ζ * y * (ζ : K) ^ i) := by
    simpa using qPochhammerRatio_add_one_mul (hmem i) (hmem (i + 1))
  have hζj : ((ζ : K) ^ j) ^ n = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζn, one_zpow]
  have hper := TauCeti.mul_qPochhammer_eq_of_add_one_mul (ζ.ne_zero)
    (r := fun i ↦ [↑ζ * y].qPochhammerRatio [↑ζ * x] ζ i (hmem i)) hadj j n
  simp only [hζ.qPochhammer_eq_one_sub_pow hn, mul_pow, hζn, hζj, one_mul, mul_one] at hper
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
  have hden := qPochhammer_ne_zero_of_pow_ne_one (a := ζ * x) hζ.pow_eq_one
    (by rwa [mul_pow, hζ.pow_eq_one, one_mul])
  rw [cyclicHypergeom_def, cyclicHypergeom_def]
  refine one_sub_mul_sum_eq_of_add_one_mul
    (c := fun k ↦ qPochhammer (ζ * y) ζ k / qPochhammer (ζ * x) ζ k) hζ.pow_eq_one (by simp)
    (fun k ↦ ?_) ?_
  · have hfac : 1 - ζ ^ (k + 1) * x ≠ 0 := by
      have h := hden (k + 1)
      rw [qPochhammer_succ, mul_right_comm, ← pow_succ'] at h
      exact right_ne_zero_of_mul h
    rw [qPochhammer_succ, qPochhammer_succ, mul_right_comm ζ x, mul_right_comm ζ y, ← pow_succ',
      ← div_div, div_mul_cancel₀ _ hfac, div_mul_eq_mul_div]
  · rw [hζ.qPochhammer_eq_one_sub_pow hn, hζ.qPochhammer_eq_one_sub_pow hn, mul_pow, mul_pow,
      hζ.pow_eq_one, one_mul, one_mul, div_mul_eq_mul_div, hrel,
      div_self (sub_ne_zero.mpr (Ne.symm hx))]

/-- On the diagonal `x = y`, if no denominator `(ζ x; ζ)_k` with `k < n` vanishes, the cyclic
hypergeometric sum is the geometric sum `∑ k < n, z ^ k`. -/
theorem cyclicHypergeom_self (h : ∀ k < n, qPochhammer (ζ * x) ζ k ≠ 0) :
    cyclicHypergeom n ζ x x z = ∑ k ∈ range n, z ^ k := by
  rw [cyclicHypergeom_def]
  exact sum_congr rfl fun k hk ↦ by rw [div_self (h k (mem_range.mp hk)), one_mul]

end Field

end TauCeti
