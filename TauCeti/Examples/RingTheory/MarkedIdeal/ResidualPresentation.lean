/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MarkedIdeal.ResidualPresentation
public import TauCeti.RingTheory.MvPolynomial.LocalOrder
import Mathlib.Basic.ENNReal.Inv
import TauCeti.RingTheory.MvPolynomial.Ideal.Point

/-!
# Examples of residual presentations

These examples exercise `TauCeti.exceptionalMonomial`, `TauCeti.residualPresentation` and
`TauCeti.residualMarks` on the pair `(x²(x + y), 3)` in the affine plane over a field, with
boundary `x = 0`:

* the exceptional exponent along `x` is `2`, so the exceptional monomial is `x²` and the residual
  family is `x + y`;
* at the origin the residual order is `1 / 3`, so `n = 3 * ν = 1` and the residual presentation
  consists of the pairs `(x + y, 1)` and `(x², 2)`;
* the point `(1, -1)` of the line `x + y = 0` lies in the cosupport of `(x + y, 1)` alone, but not
  in that of the residual presentation: dropping the guard `(x², 2)` would enlarge the locus along
  this line.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by blowing
  up the maximum strata of a local invariant*, Invent. Math. 128 (1997), Construction 4.23
  (p. 247).
-/

public section

open MvPolynomial TauCeti

open scoped ENNReal

namespace TauCeti.Examples.ResidualPresentation

variable {k : Type*} [Field k]

/-- The polynomial `x²(x + y)`. -/
noncomputable abbrev f : MvPolynomial (Fin 2) k := X 0 ^ 2 * (X 0 + X 1)

/-- The multiplicity of `x` in `x²(x + y)` is `2`. -/
theorem emultiplicity_X_zero_f : emultiplicity (X 0) (f (k := k)) = 2 := by
  have hndvd : ¬ (X 0 : MvPolynomial (Fin 2) k) ∣ X 0 + X 1 := fun hdvd ↦ by
    have := (dvd_add_right (dvd_refl (X 0 : MvPolynomial (Fin 2) k))).1 hdvd
    simp [X_dvd_X] at this
  rw [f, emultiplicity_mul prime_X, emultiplicity_pow_self_of_prime prime_X,
    emultiplicity_eq_zero.2 hndvd]
  simp

/-- The exceptional exponent of `x²(x + y)` along `x` is `2`. -/
theorem exceptionalExponent_f : exceptionalExponent (fun _ : Unit ↦ f (k := k)) (X 0) = 2 := by
  simp [exceptionalExponent_def, emultiplicity_X_zero_f]

/-- With boundary `x = 0`, the exceptional monomial of `x²(x + y)` is `x²`. -/
theorem exceptionalMonomial_f :
    exceptionalMonomial (fun _ : Unit ↦ f (k := k)) (fun _ : Unit ↦ X 0) = X 0 ^ 2 := by
  simp [exceptionalMonomial_def, exceptionalExponent_f]

/-- The order of `x²(x + y)` at the origin is `3`. -/
theorem orderAt_f : (Ideal.span {f (k := k)}).orderAt (pointToPoint (0 : Fin 2 → k)) = 3 := by
  have hX : (X 0 : MvPolynomial (Fin 2) k).orderAt 0 = 1 := by
    simpa using orderAt_X_sub_C (R := k) (0 : Fin 2 → k) 0
  have hXY : (X 0 + X 1 : MvPolynomial (Fin 2) k).orderAt 0 = 1 :=
    orderAt_eq_one_of_eval_pderiv_ne_zero (i := 0) (by simp) (by simp)
  rw [orderAt_span_singleton_pointToPoint, f, MvPolynomial.orderAt_mul,
    MvPolynomial.orderAt_pow, hX, hXY]
  norm_num

/-- At the origin, `(x²(x + y), 3)` with boundary `x = 0` has residual order `1 / 3`. -/
theorem residualOrder_f :
    residualOrder (fun _ : Unit ↦ f (k := k)) (fun _ ↦ 3) (fun _ : Unit ↦ X 0)
      (pointToPoint (0 : Fin 2 → k)) = 1 / 3 := by
  have hμ : normalizedOrder (fun _ : Unit ↦ f (k := k)) (fun _ ↦ 3)
      (pointToPoint (0 : Fin 2 → k)) = 1 := by
    rw [normalizedOrder_const (by norm_num), Set.range_const, orderAt_f]
    exact ENNReal.div_self (by simp) (by simp)
  have hH : exceptionalOrder (fun _ : Unit ↦ f (k := k)) (fun _ ↦ 3) (X 0) = 2 / 3 := by
    rw [exceptionalOrder_const (by norm_num), ciInf_const, emultiplicity_X_zero_f]
    norm_num
  classical
  rw [residualOrder_of_ne_top (by simp [hμ]), hμ,
    Finset.filter_true_of_mem fun _ _ ↦ by simp]
  simp only [Finset.univ_unique, Finset.sum_singleton, hH]
  refine ENNReal.sub_eq_of_eq_add (by simp) ?_
  rw [ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
    ENNReal.div_self (by simp) (by simp)]

/-- With `n = 3 * ν = 1`, the residual presentation of `(x²(x + y), 3)` consists of the pairs
`(x + y, 1)` and `(x², 2)`. -/
theorem residualPresentation_f :
    (3 : ℝ≥0∞) * residualOrder (fun _ : Unit ↦ f (k := k)) (fun _ ↦ 3) (fun _ : Unit ↦ X 0)
        (pointToPoint (0 : Fin 2 → k)) = (1 : ℕ) ∧
      f (k := k) = exceptionalMonomial (fun _ : Unit ↦ f (k := k)) (fun _ : Unit ↦ X 0) *
        (X 0 + X 1) ∧
      residualMarks (ι := Unit) 3 1 none = 2 ∧ residualMarks (ι := Unit) 3 1 (some ()) = 1 := by
  refine ⟨?_, by rw [exceptionalMonomial_f], by norm_num, by simp⟩
  rw [residualOrder_f, Nat.cast_one]
  exact ENNReal.mul_div_cancel (by simp) (by simp)

-- The point `(1, -1)` of the line `x + y = 0` lies in the cosupport of the pair `(x + y, 1)`.
example : 1 ≤ normalizedOrder (fun _ : Unit ↦ (X 0 + X 1 : MvPolynomial (Fin 2) k)) (fun _ ↦ 1)
    (pointToPoint (![1, -1] : Fin 2 → k)) := by
  have : (X 0 + X 1 : MvPolynomial (Fin 2) k).orderAt ![1, -1] ≠ 0 := by
    rw [Ne, MvPolynomial.orderAt_eq_zero_iff]
    simp
  rw [one_le_normalizedOrder_iff]
  intro _ _
  rw [orderAt_span_singleton_pointToPoint, NNRat.cast_one, ENNReal.coe_one, ← ENat.toENNReal_one,
    ENat.toENNReal_le, Order.one_le_iff_ne_zero]
  exact this

-- The point `(1, -1)` does not lie in the cosupport of the residual presentation
-- `(x + y, 1)`, `(x², 2)`: the guard `x²` does not vanish there.
example : ¬ 1 ≤ normalizedOrder
    (residualPresentation (X 0 ^ 2 : MvPolynomial (Fin 2) k) fun _ : Unit ↦ X 0 + X 1)
    (residualMarks 3 1) (pointToPoint (![1, -1] : Fin 2 → k)) := by
  rw [one_le_normalizedOrder_residualPresentation_iff_orderAt, not_and_or]
  right
  rw [orderAt_span_singleton_pointToPoint,
    (MvPolynomial.orderAt_eq_zero_iff (p := X 0 ^ 2)).2 (by simp)]
  simp

end TauCeti.Examples.ResidualPresentation
