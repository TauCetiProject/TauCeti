/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.FieldDivision

/-!
# The defect of a rational function

For `m n : ℕ`, a rational function `r ≠ 0` whose normalized numerator and denominator have
degrees `μ` and `ν` (its *exact type*) has *defect* `min (m - μ) (n - ν)` in the set `R_{mn}` of
rational functions of type `(m, n)`; the defect of `r = 0` is `n`. Subtraction is truncated, so
the defect is `0` when `r` is not of type `(m, n)`.

## Main definitions

* `RatFunc.rationalDefect m n r`: the defect of `r` in `R_{mn}`.

## Main results

* `RatFunc.rationalDefect_zero`, `RatFunc.rationalDefect_of_ne_zero`: the two cases of the
  definition.
* `RatFunc.rationalDefect_le`: the defect is at most `n`.
* `RatFunc.natDegree_mul_denom_sub_num_mul_le`: for `r` of type `(m, n)` and polynomials `p`, `q`
  of degrees at most `m` and `n`, the cross difference `p q̂ - p̂ q` with the numerator `p̂` and
  denominator `q̂` of `r` has degree at most `m + n - d`, `d` the defect of `r`.
* `RatFunc.exists_mul_denom_sub_num_mul_eq`: conversely, every polynomial of degree at most
  `m + n - d` is such a cross difference `u q̂ - p̂ v`, with `u`, `v` of degrees at most `m`
  and `n`.
  These are the numerators of the derivatives `(u q̂ - p̂ v) / q̂²` at `r` of the curves
  `(p̂ + ε u) / (q̂ + ε v)` of rational functions of type `(m, n)`.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 24,
  before Theorem 24.1.
-/

public section

noncomputable section

open Polynomial

namespace RatFunc

variable {K : Type*} [Field K]

open Classical in
/-- The defect of a rational function `r` in `R_{mn}`: `min (m - μ) (n - ν)` for `r ≠ 0` with
normalized numerator and denominator of degrees `μ` and `ν`, and `n` for `r = 0`. -/
def rationalDefect (m n : ℕ) (r : RatFunc K) : ℕ :=
  if r = 0 then n else min (m - r.num.natDegree) (n - r.denom.natDegree)

open Classical in
/-- The defining formula of `rationalDefect`. -/
theorem rationalDefect_def (m n : ℕ) (r : RatFunc K) : rationalDefect m n r =
    if r = 0 then n else min (m - r.num.natDegree) (n - r.denom.natDegree) := (rfl)

/-- The defect of `0` in `R_{mn}` is `n`. -/
@[simp]
theorem rationalDefect_zero (m n : ℕ) : rationalDefect m n (0 : RatFunc K) = n := by
  simp [rationalDefect_def]

/-- The defect of `r ≠ 0` in `R_{mn}` is `min (m - μ) (n - ν)` for its exact type `(μ, ν)`. -/
theorem rationalDefect_of_ne_zero (m n : ℕ) {r : RatFunc K} (hr : r ≠ 0) :
    rationalDefect m n r = min (m - r.num.natDegree) (n - r.denom.natDegree) := by
  simp [rationalDefect_def, hr]

/-- The defect in `R_{mn}` is at most `n`. -/
theorem rationalDefect_le (m n : ℕ) (r : RatFunc K) : rationalDefect m n r ≤ n := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [rationalDefect_of_ne_zero m n hr]
    omega

/-- Let `r` be of type `(m, n)`, with numerator `p̂` and denominator `q̂`, and let `p`, `q` have
degrees at most `m` and `n`. Then `p q̂ - p̂ q`, the numerator of `p / q - r` over `q q̂`, has
degree at most `m + n - d`, `d` the defect of `r` in `R_{mn}`. -/
theorem natDegree_mul_denom_sub_num_mul_le {m n : ℕ} {r : RatFunc K}
    (hnum : r.num.natDegree ≤ m) (hden : r.denom.natDegree ≤ n) {p q : K[X]}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * r.denom - r.num * q).natDegree ≤ m + n - rationalDefect m n r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa using hp
  · rw [rationalDefect_of_ne_zero m n hr]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
      refine natDegree_mul_le.trans ?_ <;> omega

/-- Let `r` be of type `(m, n)`, with numerator `p̂` and denominator `q̂`, and defect `d` in
`R_{mn}`. Every polynomial `w` of degree at most `m + n - d` is a cross difference `u q̂ - p̂ v`
with `u`, `v` of degrees at most `m` and `n`. This is the converse of
`RatFunc.natDegree_mul_denom_sub_num_mul_le`. -/
theorem exists_mul_denom_sub_num_mul_eq {m n : ℕ} {r : RatFunc K}
    (hnum : r.num.natDegree ≤ m) (hden : r.denom.natDegree ≤ n) {w : K[X]}
    (hw : w.natDegree ≤ m + n - rationalDefect m n r) :
    ∃ u v : K[X], u.natDegree ≤ m ∧ v.natDegree ≤ n ∧ u * r.denom - r.num * v = w := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨w, 0, by simpa using hw, by simp, by simp⟩
  rw [rationalDefect_of_ne_zero m n hr] at hw
  rcases le_total (n - r.denom.natDegree) (m - r.num.natDegree) with h | h
  · -- The defect is `n - deg q̂`: divide by `q̂`.
    obtain ⟨a, b, ha, hb, hab⟩ := exists_mul_sub_mul_eq_of_isCoprime_of_natDegree_le
      (isCoprime_num_denom r).symm (denom_ne_zero r) hnum (N := w) (by omega)
    exact ⟨-b, -a, by rwa [natDegree_neg], by rw [natDegree_neg]; omega, by
      linear_combination hab⟩
  · -- The defect is `m - deg p̂`: divide by `p̂`.
    obtain ⟨a, b, ha, hb, hab⟩ := exists_mul_sub_mul_eq_of_isCoprime_of_natDegree_le
      (isCoprime_num_denom r) (num_ne_zero hr) hden (N := w) (by omega)
    exact ⟨a, b, ha.trans hnum, hb, hab⟩

end RatFunc
