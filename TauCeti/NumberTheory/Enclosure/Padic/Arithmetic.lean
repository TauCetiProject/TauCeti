/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.NumberTheory.Enclosure.Padic.Basic
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.NumberTheory.Padics.PadicNumbers
import TauCeti.RingTheory.Valuation.Polynomial.Precision
import TauCeti.RingTheory.Valuation.Precision

/-!
# Field operations on enclosures of `p`-adic numbers

This file computes with the rational-centred enclosures `TauCeti.PadicEnclosure p x`: from
enclosures of `x` and `y` it gives enclosures of `x + y`, `-x`, `x - y`, `x⁻¹`, `x / y`, of linear
combinations with rational coefficients, and of the values at `x` of polynomials with rational
coefficients. The centre is always the result of the same operation on the centres, in
`ℚ`, and the precision is an explicit integer. Products are `TauCeti.PadicEnclosure.mul`, in
`TauCeti.NumberTheory.Enclosure.Padic.Basic`.

The lower bound for the valuation of `x` that enters these precisions is the valuation component
`TauCeti.PadicEnclosure.normalizedVal` of the enclosure `(c, N)`: it is `N` for `c = 0` and
`min (v_p(c)) N` otherwise, and it bounds the valuations of both `x` and `c`. A zero centre thus
contributes its precision, not Mathlib's totalized value `padicValRat p 0 = 0`.

An inverse is defined only for an enclosure whose ball does not contain `0`, that is, when the
valuation component is smaller than the precision. Then `s = v_p(c)` is the valuation of `x`
(`TauCeti.PadicEnclosure.valuation_eq_normalizedVal`), and the inverse has precision
`N - 2 * s`.

## Main definitions

* `TauCeti.PadicEnclosure.add`, `TauCeti.PadicEnclosure.neg`, `TauCeti.PadicEnclosure.sub`: sums
  and differences have the smaller of the two precisions.
* `TauCeti.PadicEnclosure.inv`: the inverse, of precision `N - 2 * s`.
* `TauCeti.PadicEnclosure.div`: the quotient of an enclosure of precision `N` and valuation
  component `a` by one of precision `M` and valuation component `s < M` has precision
  `min (N - s) (M + a - 2 * s)`.
* `TauCeti.PadicEnclosure.linearCombination`: linear combinations with rational coefficients.
* `TauCeti.PadicEnclosure.aeval`: values of polynomials with rational coefficients.

## Main results

* `TauCeti.PadicEnclosure.normalizedVal_neg`, `TauCeti.PadicEnclosure.normalizedVal_inv`,
  `TauCeti.PadicEnclosure.normalizedVal_div`: the valuation components of negatives, inverses and
  quotients are `a`, `-s` and `a - s`.
* `TauCeti.PadicEnclosure.min_normalizedVal_le_normalizedVal_add`,
  `TauCeti.PadicEnclosure.min_normalizedVal_le_normalizedVal_sub`: the valuation component of a sum
  or a difference is at least the smaller of the two. It can be larger, because the centres can
  cancel.
* `TauCeti.PadicEnclosure.le_div_prec`: the quotient by a pivot of minimal valuation `s` has
  precision at least `m` when both terms have precision at least `m + s`.

## References

* B. M. M. de Weger, *Algorithms for Diophantine equations*, CWI Tract 65, 1989, §2.5, printed
  pp. 33–34.
-/

public section

open Polynomial WithZero

namespace TauCeti

namespace PadicEnclosure

variable {p : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]}

/-! ### Multiplicative valuations of the enclosed number and of the centre -/

private theorem mulValuation_sub_le (E : PadicEnclosure p x) :
    Padic.mulValuation (x - (E.center : ℚ_[p])) ≤ exp (-E.prec) :=
  Padic.norm_le_zpow_iff_mulValuation_le_exp.mp E.norm_sub_le

private theorem mulValuation_center_le (E : PadicEnclosure p x) :
    Padic.mulValuation (E.center : ℚ_[p]) ≤ exp (-E.normalizedVal) :=
  Padic.norm_le_zpow_iff_mulValuation_le_exp.mp E.norm_center_le_zpow_neg_normalizedVal

private theorem mulValuation_le (E : PadicEnclosure p x) :
    Padic.mulValuation x ≤ exp (-E.normalizedVal) :=
  Padic.norm_le_zpow_iff_mulValuation_le_exp.mp E.norm_le_zpow_neg_normalizedVal

private theorem mulValuation_center_eq (E : PadicEnclosure p x) (h : E.normalizedVal < E.prec) :
    Padic.mulValuation (E.center : ℚ_[p]) = exp (-E.normalizedVal) := by
  rw [Padic.mulValuation_ratCast_of_ne_zero (E.normalizedVal_lt_prec_iff.mp h).1,
    E.normalizedVal_eq_padicValRat h]

/-! ### Sums and differences -/

/-- The sum of two enclosures: the centres are added, and the precision is the smaller one. -/
protected def add (E : PadicEnclosure p x) (F : PadicEnclosure p y) : PadicEnclosure p (x + y) where
  center := E.center + F.center
  prec := min E.prec F.prec
  norm_sub_le := by
    rw [Padic.norm_le_zpow_iff_mulValuation_le_exp, Rat.cast_add]
    exact Valuation.map_add_sub_add_le_exp _ E.mulValuation_sub_le F.mulValuation_sub_le

@[simp]
theorem add_center (E : PadicEnclosure p x) (F : PadicEnclosure p y) :
    (E.add F).center = E.center + F.center :=
  (rfl)

@[simp]
theorem add_prec (E : PadicEnclosure p x) (F : PadicEnclosure p y) :
    (E.add F).prec = min E.prec F.prec :=
  (rfl)

/-- The valuation component of a sum is at least the smaller of the two valuation components. -/
theorem min_normalizedVal_le_normalizedVal_add (E : PadicEnclosure p x) (F : PadicEnclosure p y) :
    min E.normalizedVal F.normalizedVal ≤ (E.add F).normalizedVal := by
  rw [le_normalizedVal_iff, add_center, add_prec, Rat.cast_add]
  exact ⟨min_le_min E.normalizedVal_le_prec F.normalizedVal_le_prec,
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (E.le_normalizedVal_iff.mp (min_le_left _ _)).2
      (F.le_normalizedVal_iff.mp (min_le_right _ _)).2)⟩

/-- The negative of an enclosure, with the same precision. -/
protected def neg (E : PadicEnclosure p x) : PadicEnclosure p (-x) where
  center := -E.center
  prec := E.prec
  norm_sub_le := by
    rw [Rat.cast_neg, neg_sub_neg, norm_sub_rev]
    exact E.norm_sub_le

@[simp]
theorem neg_center (E : PadicEnclosure p x) : E.neg.center = -E.center :=
  (rfl)

@[simp]
theorem neg_prec (E : PadicEnclosure p x) : E.neg.prec = E.prec :=
  (rfl)

/-- The negative of an enclosure has the same valuation component. -/
@[simp]
theorem normalizedVal_neg (E : PadicEnclosure p x) : E.neg.normalizedVal = E.normalizedVal := by
  by_cases h : E.center = 0
  · rw [E.normalizedVal_of_center_eq_zero h, normalizedVal_of_center_eq_zero _ (by simp [h]),
      neg_prec]
  · rw [E.normalizedVal_of_center_ne_zero h, normalizedVal_of_center_ne_zero _ (by simp [h]),
      neg_center, neg_prec, padicValRat.neg]

/-- The difference of two enclosures: the centres are subtracted, and the precision is the smaller
one. -/
protected def sub (E : PadicEnclosure p x) (F : PadicEnclosure p y) : PadicEnclosure p (x - y) where
  center := E.center - F.center
  prec := min E.prec F.prec
  norm_sub_le := by
    simpa only [sub_eq_add_neg, add_center, neg_center, add_prec, neg_prec] using
      (E.add F.neg).norm_sub_le

@[simp]
theorem sub_center (E : PadicEnclosure p x) (F : PadicEnclosure p y) :
    (E.sub F).center = E.center - F.center :=
  (rfl)

@[simp]
theorem sub_prec (E : PadicEnclosure p x) (F : PadicEnclosure p y) :
    (E.sub F).prec = min E.prec F.prec :=
  (rfl)

/-- The valuation component of a difference is at least the smaller of the two valuation
components. -/
theorem min_normalizedVal_le_normalizedVal_sub (E : PadicEnclosure p x) (F : PadicEnclosure p y) :
    min E.normalizedVal F.normalizedVal ≤ (E.sub F).normalizedVal := by
  rw [le_normalizedVal_iff, sub_center, sub_prec, Rat.cast_sub]
  exact ⟨min_le_min E.normalizedVal_le_prec F.normalizedVal_le_prec,
    (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le
      (E.le_normalizedVal_iff.mp (min_le_left _ _)).2
      (F.le_normalizedVal_iff.mp (min_le_right _ _)).2)⟩

/-! ### Inverses and quotients -/

/-- The inverse of an enclosure whose ball does not contain `0`. The centre is inverted, and the
precision `N` becomes `N - 2 * s`, where `s` is the valuation of the centre. -/
protected noncomputable def inv (E : PadicEnclosure p x) (h : E.normalizedVal < E.prec) :
    PadicEnclosure p x⁻¹ where
  center := E.center⁻¹
  prec := E.prec - 2 * E.normalizedVal
  norm_sub_le := by
    rw [Padic.norm_le_zpow_iff_mulValuation_le_exp, Rat.cast_inv]
    exact Valuation.map_inv_sub_inv_le_exp _ E.mulValuation_sub_le (E.mulValuation_center_eq h) h

@[simp]
theorem inv_center (E : PadicEnclosure p x) (h : E.normalizedVal < E.prec) :
    (E.inv h).center = E.center⁻¹ :=
  (rfl)

@[simp]
theorem inv_prec (E : PadicEnclosure p x) (h : E.normalizedVal < E.prec) :
    (E.inv h).prec = E.prec - 2 * E.normalizedVal :=
  (rfl)

/-- The valuation component of an inverse is the negative of that of the enclosure. -/
@[simp]
theorem normalizedVal_inv (E : PadicEnclosure p x) (h : E.normalizedVal < E.prec) :
    (E.inv h).normalizedVal = -E.normalizedVal := by
  have hc := (E.normalizedVal_lt_prec_iff.mp h).1
  rw [normalizedVal_of_center_ne_zero _ (by simp [hc]), inv_center, inv_prec, padicValRat.inv,
    ← E.normalizedVal_eq_padicValRat h]
  omega

/-- The quotient of two enclosures, for a denominator whose ball does not contain `0`. The centres
are divided; if the terms have precisions `N` and `M` and valuation components `a` and `s`, then the
precision is `min (N - s) (M + a - 2 * s)`. -/
protected noncomputable def div (E : PadicEnclosure p x) (F : PadicEnclosure p y)
    (h : F.normalizedVal < F.prec) : PadicEnclosure p (x / y) where
  center := E.center / F.center
  prec := min (E.prec - F.normalizedVal) (F.prec + E.normalizedVal - 2 * F.normalizedVal)
  norm_sub_le := by
    rw [Padic.norm_le_zpow_iff_mulValuation_le_exp, Rat.cast_div]
    exact Valuation.map_div_sub_div_le_exp _ E.mulValuation_sub_le F.mulValuation_sub_le
      E.mulValuation_le (F.mulValuation_center_eq h) h

@[simp]
theorem div_center (E : PadicEnclosure p x) (F : PadicEnclosure p y)
    (h : F.normalizedVal < F.prec) : (E.div F h).center = E.center / F.center :=
  (rfl)

@[simp]
theorem div_prec (E : PadicEnclosure p x) (F : PadicEnclosure p y) (h : F.normalizedVal < F.prec) :
    (E.div F h).prec =
      min (E.prec - F.normalizedVal) (F.prec + E.normalizedVal - 2 * F.normalizedVal) :=
  (rfl)

/-- The valuation component of a quotient is the difference of the valuation components, also when
the centre of the numerator is `0`. -/
@[simp]
theorem normalizedVal_div (E : PadicEnclosure p x) (F : PadicEnclosure p y)
    (h : F.normalizedVal < F.prec) :
    (E.div F h).normalizedVal = E.normalizedVal - F.normalizedVal := by
  have hd := (F.normalizedVal_lt_prec_iff.mp h).1
  by_cases hc : E.center = 0
  · rw [normalizedVal_of_center_eq_zero _ (by simp [hc]), div_prec,
      E.normalizedVal_of_center_eq_zero hc]
    omega
  · rw [normalizedVal_of_center_ne_zero _ (by simp [hc, hd]), div_center, div_prec,
      padicValRat.div hc hd, ← F.normalizedVal_eq_padicValRat h,
      E.normalizedVal_of_center_ne_zero hc]
    omega

/-- The quotient by a pivot: if the valuation component `s` of the denominator is at most that of
the numerator, and both terms have precision at least `m + s`, then the quotient has precision at
least `m`. -/
theorem le_div_prec (E : PadicEnclosure p x) (F : PadicEnclosure p y) (h : F.normalizedVal < F.prec)
    {m : ℤ} (hE : m + F.normalizedVal ≤ E.prec) (hF : m + F.normalizedVal ≤ F.prec)
    (hEF : F.normalizedVal ≤ E.normalizedVal) : m ≤ (E.div F h).prec := by
  rw [div_prec]
  omega

/-! ### Linear combinations and polynomials with rational coefficients -/

/-- A linear combination of enclosures with rational coefficients `u j`. It has precision `m` when
`m ≤ N j + v_p(u j)` for every nonzero coefficient, where `N j` is the precision of the `j`-th
enclosure. Zero coefficients impose no condition, and an empty sum has every precision. -/
def linearCombination {ι : Type*} (s : Finset ι) (u : ι → ℚ) {x : ι → ℚ_[p]}
    (E : ∀ j, PadicEnclosure p (x j)) (m : ℤ)
    (hm : ∀ j ∈ s, u j ≠ 0 → m ≤ (E j).prec + padicValRat p (u j)) :
    PadicEnclosure p (∑ j ∈ s, u j * x j) where
  center := ∑ j ∈ s, u j * (E j).center
  prec := m
  norm_sub_le := by
    rw [Padic.norm_le_zpow_iff_mulValuation_le_exp]
    push_cast
    exact Valuation.map_sum_mul_sub_sum_mul_le_exp _ (fun j _ _ ↦ (E j).mulValuation_sub_le)
      (fun j _ hj ↦ (Padic.mulValuation_ratCast_of_ne_zero (Rat.cast_ne_zero.mp hj)).le)
      fun j hj hj0 ↦ hm j hj (Rat.cast_ne_zero.mp hj0)

@[simp]
theorem linearCombination_center {ι : Type*} (s : Finset ι) (u : ι → ℚ) {x : ι → ℚ_[p]}
    (E : ∀ j, PadicEnclosure p (x j)) (m : ℤ)
    (hm : ∀ j ∈ s, u j ≠ 0 → m ≤ (E j).prec + padicValRat p (u j)) :
    (linearCombination s u E m hm).center = ∑ j ∈ s, u j * (E j).center :=
  (rfl)

@[simp]
theorem linearCombination_prec {ι : Type*} (s : Finset ι) (u : ι → ℚ) {x : ι → ℚ_[p]}
    (E : ∀ j, PadicEnclosure p (x j)) (m : ℤ)
    (hm : ∀ j ∈ s, u j ≠ 0 → m ≤ (E j).prec + padicValRat p (u j)) :
    (linearCombination s u E m hm).prec = m :=
  (rfl)

/-- The value at `x` of a polynomial `f` with rational coefficients, from an enclosure of `x` of
precision `N` and valuation component `a`. It has precision `m` when
`m ≤ N + v_p(f.coeff n) + (n - 1) * a` for every nonzero coefficient of positive degree `n`. -/
protected noncomputable def aeval (E : PadicEnclosure p x) (f : ℚ[X]) (m : ℤ)
    (hm : ∀ n ≠ 0, f.coeff n ≠ 0 →
      m ≤ E.prec + padicValRat p (f.coeff n) + (n - 1) * E.normalizedVal) :
    PadicEnclosure p (Polynomial.aeval x f) where
  center := f.eval E.center
  prec := m
  norm_sub_le := by
    have hc : ((f.eval E.center : ℚ) : ℚ_[p]) =
        (f.map (algebraMap ℚ ℚ_[p])).eval (E.center : ℚ_[p]) := by
      rw [← eq_ratCast (algebraMap ℚ ℚ_[p]) (f.eval E.center),
        ← eq_ratCast (algebraMap ℚ ℚ_[p]) E.center, eval_map_apply]
    rw [Padic.norm_le_zpow_iff_mulValuation_le_exp, hc, ← eval_map_algebraMap]
    refine Valuation.map_eval_sub_eval_le_exp _ _ (o := fun n ↦ padicValRat p (f.coeff n))
      E.mulValuation_sub_le E.mulValuation_le E.mulValuation_center_le ?_ ?_ <;>
      intro n hn hfn <;> rw [coeff_map, eq_ratCast, Rat.cast_ne_zero] at hfn
    · rw [coeff_map, eq_ratCast, Padic.mulValuation_ratCast_of_ne_zero hfn]
    · exact hm n hn hfn

@[simp]
theorem aeval_center (E : PadicEnclosure p x) (f : ℚ[X]) (m : ℤ)
    (hm : ∀ n ≠ 0, f.coeff n ≠ 0 →
      m ≤ E.prec + padicValRat p (f.coeff n) + (n - 1) * E.normalizedVal) :
    (E.aeval f m hm).center = f.eval E.center :=
  (rfl)

@[simp]
theorem aeval_prec (E : PadicEnclosure p x) (f : ℚ[X]) (m : ℤ)
    (hm : ∀ n ≠ 0, f.coeff n ≠ 0 →
      m ≤ E.prec + padicValRat p (f.coeff n) + (n - 1) * E.normalizedVal) :
    (E.aeval f m hm).prec = m :=
  (rfl)

end PadicEnclosure

/-! ### Examples

At `p = 3`, with enclosures given by a centre and a precision: `(1, 4) + (-1, 4)` is `(0, 4)`, so
equal and opposite centres do not certify an exact zero; `(9, 5)⁻¹ = (1/9, 1)`; and
`(27, 9) / (9, 9) = (3, 7)`, where the pivot has valuation `2`.
The loss of precision of the inverse is attained: `252 = 9 + 3 ^ 5` lies in the ball `(9, 5)`, and
`252⁻¹` does not lie in the ball `(1/9, 2)`. -/

section Examples

private theorem padicValRat_three_pow (n : ℕ) : padicValRat 3 ((3 : ℚ) ^ n) = n := by
  have h : padicValRat 3 (3 : ℚ) = 1 := mod_cast padicValRat.self (p := 3) (by norm_num)
  rw [padicValRat.pow, h, mul_one]

private theorem normalizedVal_ofRat_three_pow {n : ℕ} {N : ℤ} (h : n ≤ N) :
    (PadicEnclosure.ofRat (p := 3) (3 ^ n) N).normalizedVal = n := by
  rw [PadicEnclosure.normalizedVal_of_center_ne_zero _ (by simp), PadicEnclosure.ofRat_center,
    PadicEnclosure.ofRat_prec, padicValRat_three_pow, min_eq_left h]

example : ((PadicEnclosure.ofRat (p := 3) 1 4).add (.ofRat (-1) 4)).center = 0 ∧
    ((PadicEnclosure.ofRat (p := 3) 1 4).add (.ofRat (-1) 4)).prec = 4 := by
  simp

example (h) : ((PadicEnclosure.ofRat (p := 3) (3 ^ 2) 5).inv h).center = 1 / 9 ∧
    ((PadicEnclosure.ofRat (p := 3) (3 ^ 2) 5).inv h).prec = 1 := by
  rw [PadicEnclosure.inv_prec, normalizedVal_ofRat_three_pow (by norm_num)]
  norm_num

example (h) : ((PadicEnclosure.ofRat (p := 3) (3 ^ 3) 9).div (.ofRat (3 ^ 2) 9) h).center = 3 ∧
    ((PadicEnclosure.ofRat (p := 3) (3 ^ 3) 9).div (.ofRat (3 ^ 2) 9) h).prec = 7 := by
  rw [PadicEnclosure.div_prec, normalizedVal_ofRat_three_pow (by norm_num),
    normalizedVal_ofRat_three_pow (by norm_num)]
  norm_num

-- `252` lies in the ball of `(9, 5)`, and `252⁻¹` lies outside the ball of `(1/9, 2)`.
example : ((252 : ℚ) : ℚ_[3]) ∈ Metric.closedBall ((9 : ℚ) : ℚ_[3]) ((3 : ℕ) ^ (-5 : ℤ)) ∧
    ((252⁻¹ : ℚ) : ℚ_[3]) ∉ Metric.closedBall ((1 / 9 : ℚ) : ℚ_[3]) ((3 : ℕ) ^ (-2 : ℤ)) := by
  have h₁ := (PadicEnclosure.ofRat (p := 3) 9 5).ratCast_mem_closedBall_iff 252
  have h₂ := (PadicEnclosure.ofRat (p := 3) (1 / 9) 2).ratCast_mem_closedBall_iff 252⁻¹
  rw [PadicEnclosure.ofRat_center, PadicEnclosure.ofRat_prec] at h₁ h₂
  have hv₁ : padicValRat 3 (252 - 9 : ℚ) = 5 := by
    rw [show (252 - 9 : ℚ) = 3 ^ 5 by norm_num, padicValRat_three_pow]
    rfl
  have hv₂ : padicValRat 3 (252⁻¹ - 1 / 9 : ℚ) = 1 := by
    rw [show (252⁻¹ - 1 / 9 : ℚ) = -(3 ^ 1 / (28 : ℕ)) by norm_num, padicValRat.neg,
      padicValRat.div (by norm_num) (by norm_num), padicValRat_three_pow, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by norm_num)]
    rfl
  rw [h₁, h₂, hv₁, hv₂]
  norm_num

end Examples

end TauCeti

end
