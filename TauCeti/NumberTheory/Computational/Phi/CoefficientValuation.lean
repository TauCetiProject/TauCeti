/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The coefficient valuation of an integer polynomial

For `a ∈ ℤ[X]`, `coefficientValuation p a` is the least `padicValInt p` of a nonzero coefficient
of `a`, and `⊤` for `a = 0`; for prime `p` this is the Gauss valuation. The zero coefficients are
left out, so the junk value `padicValInt p 0 = 0` never enters the minimum. For `p ≠ 1`, `p ^ N`
divides every coefficient of `a` exactly when `N ≤ coefficientValuation p a`.

The valuations of the digits of `f` with respect to `φ` (`Polynomial.adicDigit`) are the ordinates
of the points of the `φ`-Newton polygon of `f`.

## Main definitions

* `TauCeti.Computational.coefficientValuation`: the least `padicValInt p` of a nonzero coefficient
  of an integer polynomial; for prime `p`, its Gauss valuation.

## Main results

* `TauCeti.Computational.le_coefficientValuation_iff`: `N ≤ coefficientValuation p a` exactly
  when `p ^ N` divides every coefficient of `a`.
* `TauCeti.Computational.coefficientValuation_eq_iff`: `coefficientValuation p a = N` exactly
  when `p ^ N` divides every coefficient of `a` and `p ^ (N + 1)` does not divide some coefficient.
* `TauCeti.Computational.coefficientValuation_C_eq`: `C c` has coefficient valuation `N` when
  `p ^ N` divides `c` and `p ^ (N + 1)` does not.
* `TauCeti.Computational.coefficientValuation_le`: a nonzero coefficient bounds the coefficient
  valuation from above.
* `TauCeti.Computational.coefficientValuation_C`,
  `TauCeti.Computational.coefficientValuation_intCast`: a nonzero constant `c` has coefficient
  valuation `padicValInt p c`.
* `TauCeti.Computational.coefficientValuation_eq_top_iff`: the coefficient valuation is `⊤` only
  for `a = 0`.

The file ends with computed checks: `3 X + 9` has `3`-adic coefficient valuation `1`, and `X ^ 2`
has coefficient valuation `0`.

## References

* J. Guàrdia, J. Montes and E. Nart, *Newton polygons of higher order in algebraic number
  theory*, arXiv:0807.2620v2, §1.2, Definition 1.6, p. 7.
-/

public section

open Polynomial Finset

namespace TauCeti.Computational

/-- The least `padicValInt p` of a nonzero coefficient of `a`, and `⊤` for the zero polynomial.
For prime `p` this is the Gauss valuation of `a`. -/
noncomputable def coefficientValuation (p : ℕ) (a : ℤ[X]) : WithTop ℕ :=
  a.support.inf fun i => ((padicValInt p (a.coeff i) : ℕ) : WithTop ℕ)

theorem coefficientValuation_def (p : ℕ) (a : ℤ[X]) :
    coefficientValuation p a =
      a.support.inf fun i => ((padicValInt p (a.coeff i) : ℕ) : WithTop ℕ) :=
  (rfl)

/-- The coefficient valuation of `0` is `⊤`. -/
@[simp]
theorem coefficientValuation_zero (p : ℕ) : coefficientValuation p 0 = ⊤ := by
  simp [coefficientValuation_def]

/-- The coefficient valuation is `⊤` only for the zero polynomial. -/
@[simp]
theorem coefficientValuation_eq_top_iff {p : ℕ} {a : ℤ[X]} :
    coefficientValuation p a = ⊤ ↔ a = 0 := by
  rw [coefficientValuation_def, Finset.inf_eq_top_iff, ← support_eq_empty,
    Finset.eq_empty_iff_forall_notMem]
  simp

/-- A nonzero coefficient of `a` bounds the coefficient valuation of `a` from above. -/
theorem coefficientValuation_le {p : ℕ} {a : ℤ[X]} {i : ℕ} (h : a.coeff i ≠ 0) :
    coefficientValuation p a ≤ padicValInt p (a.coeff i) := by
  rw [coefficientValuation_def]
  exact Finset.inf_le (mem_support_iff.2 h)

/-- The coefficient valuation of a nonzero constant `c` is `padicValInt p c`. -/
theorem coefficientValuation_C (p : ℕ) {c : ℤ} (hc : c ≠ 0) :
    coefficientValuation p (C c) = padicValInt p c := by
  rw [coefficientValuation_def, support_C hc, Finset.inf_singleton, coeff_C_zero]

/-- The coefficient valuation of a nonzero integer `c`, as a constant polynomial, is
`padicValInt p c`. This is the simp normal form of `coefficientValuation_C`, since `simp` rewrites
`C c` to `(c : ℤ[X])`. -/
@[simp]
theorem coefficientValuation_intCast (p : ℕ) {c : ℤ} (hc : c ≠ 0) :
    coefficientValuation p (c : ℤ[X]) = padicValInt p c := by
  rw [← eq_intCast C c, coefficientValuation_C p hc]

/-- For `p ≠ 1`, `N` is at most the coefficient valuation of `a` exactly when `p ^ N` divides
every coefficient of `a`. -/
theorem le_coefficientValuation_iff {p : ℕ} (hp : p ≠ 1) {N : ℕ} {a : ℤ[X]} :
    (N : WithTop ℕ) ≤ coefficientValuation p a ↔ ∀ i, (p : ℤ) ^ N ∣ a.coeff i := by
  simp only [coefficientValuation_def, Finset.le_inf_iff, mem_support_iff, Nat.cast_le]
  refine forall_congr' fun i ↦ ?_
  rw [padicValInt_dvd_iff_of_ne_one hp]
  tauto

/-- For `p ≠ 1`, the coefficient valuation of `a` is `N` exactly when `p ^ N` divides every
coefficient of `a` and `p ^ (N + 1)` does not divide some coefficient of `a`. -/
theorem coefficientValuation_eq_iff {p : ℕ} (hp : p ≠ 1) {N : ℕ} {a : ℤ[X]} :
    coefficientValuation p a = N ↔
      (∀ i, (p : ℤ) ^ N ∣ a.coeff i) ∧ ∃ i, ¬(p : ℤ) ^ (N + 1) ∣ a.coeff i := by
  have hsucc := le_coefficientValuation_iff hp (N := N + 1) (a := a)
  rw [← le_coefficientValuation_iff hp]
  constructor
  · intro h
    refine ⟨h.ge, ?_⟩
    by_contra! h'
    have h1 := hsucc.2 h'
    rw [h, Nat.cast_le] at h1
    omega
  · rintro ⟨h1, i, hi⟩
    refine le_antisymm (not_lt.1 fun h ↦ ?_) h1
    rw [Nat.cast_add, Nat.cast_one] at hsucc
    exact hi (hsucc.1 (ENat.natCast_add_one_le_iff.2 h) i)

/-- If `p ^ N` divides `c` and `p ^ (N + 1)` does not, then the constant `C c` has coefficient
valuation `N`. -/
theorem coefficientValuation_C_eq {p : ℕ} {c : ℤ} {N : ℕ} (h1 : (p : ℤ) ^ N ∣ c)
    (h2 : ¬(p : ℤ) ^ (N + 1) ∣ c) : coefficientValuation p (C c) = N := by
  rcases eq_or_ne p 1 with rfl | hp
  · simp at h2
  refine (coefficientValuation_eq_iff hp).2 ⟨fun i ↦ ?_, 0, by simpa using h2⟩
  rw [coeff_C]
  split_ifs
  · simpa using h1
  · exact dvd_zero _

example : coefficientValuation 3 (C 3 * X + C 9) = 1 := by
  have h1 : ((1 : ℕ) : WithTop ℕ) ≤ coefficientValuation 3 (C 3 * X + C 9) := by
    rw [le_coefficientValuation_iff (by norm_num)]
    intro i
    rcases i with _ | _ | i <;> simp
  have h2 : ¬ ((2 : ℕ) : WithTop ℕ) ≤ coefficientValuation 3 (C 3 * X + C 9) := by
    rw [le_coefficientValuation_iff (by norm_num)]
    intro h
    have := h 1
    norm_num [coeff_C] at this
  generalize coefficientValuation 3 (C 3 * X + C 9) = v at h1 h2
  induction v using WithTop.recTopCoe with
  | top => simp at h2
  | coe v =>
    have h1' : 1 ≤ v := WithTop.coe_le_coe.1 h1
    have h2' : ¬ 2 ≤ v := fun h ↦ h2 (WithTop.coe_le_coe.2 h)
    obtain rfl : v = 1 := by omega
    exact WithTop.coe_one

example (p : ℕ) : coefficientValuation p (X ^ 2) = 0 := by
  have h := coefficientValuation_le (p := p) (a := (X ^ 2 : ℤ[X])) (i := 2) (by simp)
  rw [coeff_X_pow_self, padicValInt.one, Nat.cast_zero] at h
  exact le_antisymm h zero_le

end TauCeti.Computational
