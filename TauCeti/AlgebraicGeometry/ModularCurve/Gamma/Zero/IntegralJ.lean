/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.Div
import TauCeti.RingTheory.Polynomial.RationalRoot

/-!
# Integral `j`-invariants on the genus-zero curves `X₀(r)`

For the primes `r ∈ {2, 3, 5, 7, 13}` the modular curve `X₀(r)` has genus zero, and it has a
rational coordinate `t` with the cusp `∞` at `t = 0` and the cusp `0` at `t = ∞` in which the
`j`-map reads `j = f_r(t) / t` for the explicit monic polynomials

* `f₂ = (t + 16)³`,
* `f₃ = (t + 27)(t + 3)³`,
* `f₅ = (t² + 10t + 5)³`,
* `f₇ = (t² + 5t + 1)³ (t² + 13t + 49)`,
* `f₁₃ = (t⁴ + 7t³ + 20t² + 19t + 1)³ (t² + 5t + 13)`,

each of degree `r + 1`, the index of `Γ₀(r)` in `SL₂(ℤ)`. This file records these numerators
(`TauCeti.lemosNumerator`) and the arithmetic of their integral values. No modular curve enters:
the identification of `f_r(t) / t` with the `j`-map is a separate statement about `X₀(r)`.

Since `f_r` is monic of degree at least two, a nonzero rational `t` makes `f_r(t) / t` an integer
exactly when `t` is an integer dividing `f_r(0)`
(`Polynomial.Monic.isInteger_aeval_div_iff`). The integral values of `f_r(t) / t` therefore form
the finite set `TauCeti.lemosIntegralJ r` of the quotients `f_r(t) / t` over the signed divisors
`t` of `f_r(0)`, which is computed explicitly here. Its cardinalities at `r = 2, 3, 5, 7, 13` are
`25, 13, 8, 6, 4`: at `r = 2` the divisors `t = 8` and `t = -64` both give `j = 1728`.

These are the candidates for the `j`-invariant of an elliptic curve over `ℚ` with integral
`j`-invariant and a rational cyclic isogeny of degree `r ∈ {2, 3, 5, 7, 13}`, the finite list in
Lemos's proof of Serre's uniformity for curves with a rational cyclic isogeny.

## Main definitions

* `TauCeti.lemosNumerator r`: the numerator `f_r ∈ ℤ[X]` above for `r ∈ {2, 3, 5, 7, 13}`, and
  `0` for every other `r`.
* `TauCeti.lemosIntegralJ r`: the finite set of the integers `f_r(t) / t`, for `t` a signed
  divisor of `f_r(0)`; it is empty outside `{2, 3, 5, 7, 13}`.

## Main results

* `TauCeti.monic_lemosNumerator`, `TauCeti.natDegree_lemosNumerator`: `f_r` is monic of degree
  `r + 1`; its constant coefficients are `4096, 729, 125, 49, 13`.
* `TauCeti.mem_lemosIntegralJ_iff_exists_rat`: an integer `j` lies in `lemosIntegralJ r` if and
  only if `r ∈ {2, 3, 5, 7, 13}` and `j = f_r(t) / t` for some nonzero rational `t`.
* `TauCeti.lemosIntegralJ_two`, …, `TauCeti.lemosIntegralJ_thirteen`: the five explicit sets.

## References

* P. Lemos, *Serre's uniformity conjecture for elliptic curves with rational cyclic isogenies*,
  Trans. Amer. Math. Soc. 371 (2019), 137–146; arXiv:1702.01985v2, §2, pp. 6–7.
-/

public section

open Polynomial

namespace TauCeti

/-- **The numerator of the `j`-map on `X₀(r)`** for the primes `r ∈ {2, 3, 5, 7, 13}` at which
`X₀(r)` has genus zero: in the normalized coordinate `t` of `X₀(r)`, `j = f_r(t) / t` (Lemos, §2).
For every other `r` it is `0`. -/
noncomputable def lemosNumerator : ℕ → ℤ[X]
  | 2 => (X + 16) ^ 3
  | 3 => (X + 27) * (X + 3) ^ 3
  | 5 => (X ^ 2 + 10 * X + 5) ^ 3
  | 7 => (X ^ 2 + 5 * X + 1) ^ 3 * (X ^ 2 + 13 * X + 49)
  | 13 => (X ^ 4 + 7 * X ^ 3 + 20 * X ^ 2 + 19 * X + 1) ^ 3 * (X ^ 2 + 5 * X + 13)
  | _ => 0

/-- The numerator at level `2`. -/
@[simp]
theorem lemosNumerator_two : lemosNumerator 2 = (X + 16) ^ 3 := by
  rw [lemosNumerator]

/-- The numerator at level `3`. -/
@[simp]
theorem lemosNumerator_three : lemosNumerator 3 = (X + 27) * (X + 3) ^ 3 := by
  rw [lemosNumerator]

/-- The numerator at level `5`. -/
@[simp]
theorem lemosNumerator_five : lemosNumerator 5 = (X ^ 2 + 10 * X + 5) ^ 3 := by
  rw [lemosNumerator]

/-- The numerator at level `7`. -/
@[simp]
theorem lemosNumerator_seven :
    lemosNumerator 7 = (X ^ 2 + 5 * X + 1) ^ 3 * (X ^ 2 + 13 * X + 49) := by
  rw [lemosNumerator]

/-- The numerator at level `13`. -/
@[simp]
theorem lemosNumerator_thirteen :
    lemosNumerator 13 =
      (X ^ 4 + 7 * X ^ 3 + 20 * X ^ 2 + 19 * X + 1) ^ 3 * (X ^ 2 + 5 * X + 13) := by
  rw [lemosNumerator]

/-- Outside the five genus-zero levels the numerator is `0`. -/
theorem lemosNumerator_of_notMem {r : ℕ} (hr : r ∉ ({2, 3, 5, 7, 13} : Finset ℕ)) :
    lemosNumerator r = 0 := by
  unfold lemosNumerator
  split <;> simp_all

/-- At the five genus-zero levels `f_r` is monic. -/
theorem monic_lemosNumerator {r : ℕ} (hr : r ∈ ({2, 3, 5, 7, 13} : Finset ℕ)) :
    (lemosNumerator r).Monic := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [lemosNumerator_two,
    lemosNumerator_three, lemosNumerator_five, lemosNumerator_seven, lemosNumerator_thirteen] <;>
    monicity!

/-- At the five genus-zero levels `f_r` has degree `r + 1`, the index of `Γ₀(r)` in `SL₂(ℤ)`. -/
theorem natDegree_lemosNumerator {r : ℕ} (hr : r ∈ ({2, 3, 5, 7, 13} : Finset ℕ)) :
    (lemosNumerator r).natDegree = r + 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [lemosNumerator_two,
    lemosNumerator_three, lemosNumerator_five, lemosNumerator_seven, lemosNumerator_thirteen] <;>
    compute_degree!

/-- The constant coefficient of `f_2` is `4096`. -/
theorem coeff_zero_lemosNumerator_two : (lemosNumerator 2).coeff 0 = 4096 := by
  simp [coeff_zero_eq_eval_zero]

/-- The constant coefficient of `f_3` is `729`. -/
theorem coeff_zero_lemosNumerator_three : (lemosNumerator 3).coeff 0 = 729 := by
  simp [coeff_zero_eq_eval_zero]

/-- The constant coefficient of `f_5` is `125`. -/
theorem coeff_zero_lemosNumerator_five : (lemosNumerator 5).coeff 0 = 125 := by
  simp [coeff_zero_eq_eval_zero]

/-- The constant coefficient of `f_7` is `49`. -/
theorem coeff_zero_lemosNumerator_seven : (lemosNumerator 7).coeff 0 = 49 := by
  simp [coeff_zero_eq_eval_zero]

/-- The constant coefficient of `f_13` is `13`. -/
theorem coeff_zero_lemosNumerator_thirteen : (lemosNumerator 13).coeff 0 = 13 := by
  simp [coeff_zero_eq_eval_zero]

/-- The constant coefficient of `f_r` vanishes exactly outside the five genus-zero levels. -/
theorem coeff_zero_lemosNumerator_ne_zero_iff {r : ℕ} :
    (lemosNumerator r).coeff 0 ≠ 0 ↔ r ∈ ({2, 3, 5, 7, 13} : Finset ℕ) := by
  refine ⟨fun h ↦ by_contra fun hr ↦ h (by rw [lemosNumerator_of_notMem hr, coeff_zero]),
    fun hr ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [coeff_zero_eq_eval_zero]

/-- **The integral values of `f_r(t) / t`**: the integers `f_r(t) / t` for the signed divisors
`t` of `f_r(0)`, each an exact quotient. By `TauCeti.mem_lemosIntegralJ_iff_exists_rat` these are
the integers among the values of `f_r(t) / t` at nonzero rationals `t`. Outside the five
genus-zero levels the set is empty. -/
noncomputable def lemosIntegralJ (r : ℕ) : Finset ℤ :=
  ((lemosNumerator r).coeff 0).divisors.image fun t ↦ (lemosNumerator r).eval t / t

/-- An integer lies in `lemosIntegralJ r` exactly when `r` is a genus-zero level and the integer
is `f_r(t) / t` for a divisor `t` of `f_r(0)`; such a `t` is nonzero, since `f_r(0) ≠ 0`. -/
theorem mem_lemosIntegralJ {r : ℕ} {j : ℤ} :
    j ∈ lemosIntegralJ r ↔ r ∈ ({2, 3, 5, 7, 13} : Finset ℕ) ∧
      ∃ t : ℤ, t ∣ (lemosNumerator r).coeff 0 ∧ (lemosNumerator r).eval t / t = j := by
  simp only [lemosIntegralJ, Finset.mem_image, Int.mem_divisors,
    ← coeff_zero_lemosNumerator_ne_zero_iff]
  tauto

/-- Outside the five genus-zero levels there are no integral values. -/
theorem lemosIntegralJ_of_notMem {r : ℕ} (hr : r ∉ ({2, 3, 5, 7, 13} : Finset ℕ)) :
    lemosIntegralJ r = ∅ := by
  simp [lemosIntegralJ, lemosNumerator_of_notMem hr]

/-- **Integral values of `f_r(t) / t` at rational `t`.** An integer `j` lies in
`lemosIntegralJ r` if and only if `r ∈ {2, 3, 5, 7, 13}` and `j = f_r(t) / t` for some nonzero
rational `t`. -/
theorem mem_lemosIntegralJ_iff_exists_rat {r : ℕ} {j : ℤ} :
    j ∈ lemosIntegralJ r ↔ r ∈ ({2, 3, 5, 7, 13} : Finset ℕ) ∧
      ∃ t : ℚ, t ≠ 0 ∧ aeval t (lemosNumerator r) / t = j := by
  rw [mem_lemosIntegralJ]
  refine and_congr_right fun hr ↦ ?_
  have hc := coeff_zero_lemosNumerator_ne_zero_iff.2 hr
  have hmonic := monic_lemosNumerator hr
  have hdeg : 2 ≤ (lemosNumerator r).natDegree := by
    rw [natDegree_lemosNumerator hr]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  -- At a divisor `a` of `f_r(0)` the rational quotient is the exact integer quotient.
  have hval {a : ℤ} (ha : a ∣ (lemosNumerator r).coeff 0) :
      aeval (a : ℚ) (lemosNumerator r) / a = (((lemosNumerator r).eval a / a : ℤ) : ℚ) := by
    have ha0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 (ne_zero_of_dvd_ne_zero hc ha)
    obtain ⟨n, hn⟩ := dvd_eval_self_iff.2 ha
    have key := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℚ) a (lemosNumerator r)
    simp only [algebraMap_int_eq, eq_intCast] at key
    rw [key, hn, Int.mul_ediv_cancel_left _ (Int.cast_ne_zero.1 ha0), Int.cast_mul,
      mul_div_cancel_left₀ _ ha0]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, Int.cast_ne_zero.2 (ne_zero_of_dvd_ne_zero hc ht), hval ht⟩
  · rintro ⟨t, ht0, hj⟩
    obtain ⟨a, rfl, ha⟩ := (hmonic.isInteger_aeval_div_iff hdeg ht0).1 ⟨j, by simp [hj]⟩
    simp only [algebraMap_int_eq, eq_intCast] at hj
    exact ⟨a, ha, Int.cast_injective ((hval ha).symm.trans hj)⟩

/-! ### The five finite sets

Each set is computed from the signed divisors of the constant coefficient. -/

/-- The integral values of `(t + 16)³ / t`, over the `26` signed divisors `t` of `4096 = 2¹²`.
Both `t = 8` and `t = -64` give `1728`, and `t = -16` gives `0`. -/
theorem lemosIntegralJ_two :
    lemosIntegralJ 2 = {-3375, -1372, -432, -64, 0, 128, 1728, 2000, 2048, 2916, 3456, 4913,
      8000, 10976, 23328, 54000, 78608, 238328, 287496, 1000188, 1098500, 4096766, 4293378,
      16581375, 16974593} := by
  rw [lemosIntegralJ, coeff_zero_lemosNumerator_two, lemosNumerator_two]
  simp only [eval_pow, eval_add, eval_X, eval_ofNat]
  decide +kernel

/-- The integral values of `(t + 27)(t + 3)³ / t`, over the signed divisors `t` of `729 = 3⁶`.
-/
theorem lemosIntegralJ_three :
    lemosIntegralJ 3 = {-368484688, -12288000, -316368, -208, 0, 432, 1792, 2160, 6912, 54000,
      790272, 16541040, 406749952} := by
  rw [lemosIntegralJ, coeff_zero_lemosNumerator_three, lemosNumerator_three]
  simp only [eval_mul, eval_pow, eval_add, eval_X, eval_ofNat]
  decide +kernel

/-- The integral values of `(t² + 10t + 5)³ / t`, over the signed divisors `t` of `125 = 5³`. -/
theorem lemosIntegralJ_five :
    lemosIntegralJ 5 = {-23788477376, -2194880, 64, 1600, 4096, 102400, 27258880,
      38477541376} := by
  rw [lemosIntegralJ, coeff_zero_lemosNumerator_five, lemosNumerator_five]
  simp only [eval_mul, eval_pow, eval_add, eval_X, eval_ofNat]
  decide +kernel

/-- The integral values of `(t² + 5t + 1)³ (t² + 13t + 49) / t`, over the signed divisors `t` of
`49 = 7²`. -/
theorem lemosIntegralJ_seven :
    lemosIntegralJ 7 = {-371323264041, -3375, 999, 21609, 16581375, 1168429123449} := by
  rw [lemosIntegralJ, coeff_zero_lemosNumerator_seven, lemosNumerator_seven]
  simp only [eval_mul, eval_pow, eval_add, eval_X, eval_ofNat, eval_one]
  decide +kernel

/-- The integral values of `(t⁴ + 7t³ + 20t² + 19t + 1)³ (t² + 5t + 13) / t`, over the signed
divisors `t` of `13`: they are `-2⁶·3²·4079³`, `576`, `2¹²·3³·19` and `2¹²·3³·19·991³`. -/
theorem lemosIntegralJ_thirteen :
    lemosIntegralJ 13 = {-39091613782464, 576, 2101248, 2045023375454208} := by
  rw [lemosIntegralJ, coeff_zero_lemosNumerator_thirteen, lemosNumerator_thirteen]
  simp only [eval_mul, eval_pow, eval_add, eval_X, eval_ofNat, eval_one]
  decide +kernel

/-- There are exactly `25` integral values at level `2`, one fewer than the `26` signed divisors
of `4096`. -/
theorem card_lemosIntegralJ_two : (lemosIntegralJ 2).card = 25 := by
  rw [lemosIntegralJ_two]
  decide

/-- There are exactly `13` integral values at level `3`. -/
theorem card_lemosIntegralJ_three : (lemosIntegralJ 3).card = 13 := by
  rw [lemosIntegralJ_three]
  decide

/-- There are exactly `8` integral values at level `5`. -/
theorem card_lemosIntegralJ_five : (lemosIntegralJ 5).card = 8 := by
  rw [lemosIntegralJ_five]
  decide

/-- There are exactly `6` integral values at level `7`. -/
theorem card_lemosIntegralJ_seven : (lemosIntegralJ 7).card = 6 := by
  rw [lemosIntegralJ_seven]
  decide

/-- There are exactly `4` integral values at level `13`. -/
theorem card_lemosIntegralJ_thirteen : (lemosIntegralJ 13).card = 4 := by
  rw [lemosIntegralJ_thirteen]
  decide

end TauCeti
