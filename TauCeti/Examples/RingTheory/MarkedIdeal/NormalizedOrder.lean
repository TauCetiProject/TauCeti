/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MarkedIdeal.NormalizedOrder
public import TauCeti.RingTheory.MvPolynomial.LocalOrder
import Mathlib.Basic.ENNReal.Inv
import Mathlib.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPolynomial.Ideal.Point

/-!
# Examples of normalized, exceptional and residual orders

These examples exercise `TauCeti.normalizedOrder`, `TauCeti.exceptionalOrder` and
`TauCeti.residualOrder` on the pair `(x²y³, 2)` in the affine plane over a field, at the origin:

* the normalized order is `5 / 2`;
* along the boundary `x = 0` the exceptional order is `1`, and the residual order is `3 / 2`;
* along both axes `x = 0` and `y = 0` the residual order is `0`;
* at the point `(1, 0)`, off the boundary `x = 0`, the residual order is the normalized order, since
  only boundary components through the point are subtracted;
* an empty family has residual order `∞`, not `0`.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by blowing
  up the maximum strata of a local invariant*, Invent. Math. 128 (1997), Definitions 4.7 and 4.9
  (p. 243).
-/

public section

open MvPolynomial TauCeti

open scoped ENNReal

namespace TauCeti.Examples.NormalizedOrder

variable {k : Type*} [Field k]

/-- The order of `x²y³` at the origin is `5`. -/
theorem orderAt_X_sq_mul_X_cube :
    (Ideal.span {(X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) k)}).orderAt
      (pointToPoint (0 : Fin 2 → k)) = 5 := by
  rw [orderAt_span_singleton_pointToPoint, orderAt_def, taylor_zero,
    show (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) k) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 3) 1 by
        simp [X_pow_eq_monomial, monomial_mul_monomial],
    coe_monomial, MvPowerSeries.order_monomial_of_ne_zero one_ne_zero]
  simp

/-- The multiplicity of `x` in `x²y³` is `2`. -/
theorem emultiplicity_X_zero :
    emultiplicity (X 0 : MvPolynomial (Fin 2) k) (X 0 ^ 2 * X 1 ^ 3) = 2 := by
  rw [emultiplicity_mul prime_X, emultiplicity_pow_self_of_prime prime_X, emultiplicity_pow prime_X,
    emultiplicity_eq_zero.2 (by simp [X_dvd_X])]
  simp

/-- The multiplicity of `y` in `x²y³` is `3`. -/
theorem emultiplicity_X_one :
    emultiplicity (X 1 : MvPolynomial (Fin 2) k) (X 0 ^ 2 * X 1 ^ 3) = 3 := by
  rw [emultiplicity_mul prime_X, emultiplicity_pow_self_of_prime prime_X, emultiplicity_pow prime_X,
    emultiplicity_eq_zero.2 (by simp [X_dvd_X])]
  simp

/-- The normalized order of `(x²y³, 2)` at the origin is `5 / 2`. -/
theorem normalizedOrder_X_sq_mul_X_cube :
    normalizedOrder (fun _ : Unit ↦ (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) k)) (fun _ ↦ 2)
      (pointToPoint (0 : Fin 2 → k)) = 5 / 2 := by
  have := normalizedOrder_const (h := fun _ : Unit ↦ (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) k))
    (p := pointToPoint (0 : Fin 2 → k)) (d := 2) two_ne_zero
  simp only [NNRat.cast_ofNat, ENNReal.coe_ofNat, Set.range_const, orderAt_X_sq_mul_X_cube] at this
  rw [this, ENat.toENNReal_ofNat]

/-- The exceptional order of `(x²y³, 2)` along `x = 0` is `1`. -/
theorem exceptionalOrder_X_zero :
    exceptionalOrder (fun _ : Unit ↦ (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) k)) (fun _ ↦ 2)
      (X 0) = 1 := by
  have := exceptionalOrder_const
    (h := fun _ : Unit ↦ (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) k)) (x := X 0) (d := 2)
    two_ne_zero
  simp only [NNRat.cast_ofNat, ENNReal.coe_ofNat, ciInf_const, emultiplicity_X_zero] at this
  rw [this]
  exact ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top

/-- The exceptional order of `(x²y³, 2)` along `y = 0` is `3 / 2`. -/
theorem exceptionalOrder_X_one :
    exceptionalOrder (fun _ : Unit ↦ (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) k)) (fun _ ↦ 2)
      (X 1) = 3 / 2 := by
  have := exceptionalOrder_const
    (h := fun _ : Unit ↦ (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) k)) (x := X 1) (d := 2)
    two_ne_zero
  simp only [NNRat.cast_ofNat, ENNReal.coe_ofNat, ciInf_const, emultiplicity_X_one] at this
  rw [this, ENat.toENNReal_ofNat]

-- With boundary `x = 0`, the pair `(x²y³, 2)` has `μ = 5 / 2`, `μ_H = 1` and `ν = 3 / 2`.
example :
    let h := fun _ : Unit ↦ (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) k)
    normalizedOrder h (fun _ ↦ 2) (pointToPoint (0 : Fin 2 → k)) = 5 / 2 ∧
      exceptionalOrder h (fun _ ↦ 2) (X 0) = 1 ∧
      residualOrder h (fun _ ↦ 2) ![X 0] (pointToPoint (0 : Fin 2 → k)) = 3 / 2 := by
  refine ⟨normalizedOrder_X_sq_mul_X_cube, exceptionalOrder_X_zero, ?_⟩
  classical
  rw [residualOrder_of_ne_top (by simp [normalizedOrder_X_sq_mul_X_cube]),
    normalizedOrder_X_sq_mul_X_cube, Finset.filter_true_of_mem fun H _ ↦ by
      simp [Fin.fin_one_eq_zero H]]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_fin_one,
    Finset.sum_singleton, exceptionalOrder_X_zero]
  refine ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top ?_
  rw [← ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top, ENNReal.div_add_div_same]
  norm_num

-- With both axes `x = 0` and `y = 0` as boundary, the pair `(x²y³, 2)` has `ν = 0`.
example :
    residualOrder (fun _ : Unit ↦ (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) k)) (fun _ ↦ 2)
      ![X 0, X 1] (pointToPoint (0 : Fin 2 → k)) = 0 := by
  classical
  rw [residualOrder_of_ne_top (by simp [normalizedOrder_X_sq_mul_X_cube]),
    normalizedOrder_X_sq_mul_X_cube, Finset.filter_true_of_mem fun H _ ↦ by
      fin_cases H <;> simp]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, exceptionalOrder_X_zero, exceptionalOrder_X_one]
  refine tsub_eq_zero_of_le (le_of_eq ?_)
  rw [← ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top, ENNReal.div_add_div_same]
  norm_num

-- At the point `(1, 0)`, where `x` is a unit, the boundary `x = 0` does not pass through the
-- point, so the residual order of `(x²y³, 2)` is its normalized order there.
example :
    residualOrder (fun _ : Unit ↦ (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) k)) (fun _ ↦ 2)
        ![X 0] (pointToPoint ![(1 : k), 0]) =
      normalizedOrder (fun _ : Unit ↦ (X 0 ^ 2 * X 1 ^ 3 : MvPolynomial (Fin 2) k)) (fun _ ↦ 2)
        (pointToPoint ![(1 : k), 0]) :=
  residualOrder_of_forall_notMem fun H ↦ by
    simp [Fin.fin_one_eq_zero H]

-- An empty family has residual order `∞`, not `0`, whatever the boundary.
example {R κ : Type*} [CommRing R] [Fintype κ] (x : κ → R) (p : PrimeSpectrum R) :
    residualOrder (Empty.elim : Empty → R) Empty.elim x p = ⊤ :=
  residualOrder_of_eq_top normalizedOrder_of_isEmpty

end TauCeti.Examples.NormalizedOrder
