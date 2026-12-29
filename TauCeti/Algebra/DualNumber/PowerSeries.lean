/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.DualNumber.Polynomial
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Power series evaluated at `ε`

Since `ε² = 0`, a power series can be evaluated at the dual-number unit `ε`: the value is its
constant coefficient plus `ε` times its linear coefficient. No topology is needed. A formal curve is
a point with values in `R⟦X⟧`, and its image over `R[ε]` under this evaluation is the tangent vector
of the curve at `X = 0`.

## Main definitions

* `DualNumber.ofPowerSeries R`: the homomorphism `R⟦X⟧ →ₐ[R] R[ε]` with `X ↦ ε`.

## Main results

* `DualNumber.fstHom_comp_ofPowerSeries`: reduction modulo `ε` corresponds to the value at `X = 0`.
* `DualNumber.ofPowerSeries_coe`: on polynomials this is Mathlib's evaluation at `ε`.
-/

public section

open TrivSqZeroExt
open scoped DualNumber PowerSeries

namespace DualNumber

variable (R : Type*) [CommSemiring R]

/-- Evaluation of power series at `ε`: the `R`-algebra homomorphism `R⟦X⟧ → R[ε]` that sends `f` to
its constant coefficient plus `ε` times its linear coefficient. -/
noncomputable def ofPowerSeries : R⟦X⟧ →ₐ[R] R[ε] :=
  AlgHom.ofLinearMap
    { toFun f := inl (PowerSeries.coeff 0 f) + inr (PowerSeries.coeff 1 f)
      map_add' f g := by ext <;> simp
      map_smul' c f := by ext <;> simp }
    (by ext <;> simp [PowerSeries.coeff_one])
    fun f g ↦ by
      ext
      · simp
      · simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, mul_comm]

variable {R}

/-- The classical part of `f(ε)` is the constant coefficient of `f`. -/
@[simp]
theorem fst_ofPowerSeries (f : R⟦X⟧) :
    (ofPowerSeries R f).fst = PowerSeries.constantCoeff f := by
  simp [ofPowerSeries]

/-- The infinitesimal part of `f(ε)` is the linear coefficient of `f`. -/
@[simp]
theorem snd_ofPowerSeries (f : R⟦X⟧) : (ofPowerSeries R f).snd = PowerSeries.coeff 1 f := by
  simp [ofPowerSeries]

/-- Evaluation at `ε` sends `X` to `ε`. -/
@[simp]
theorem ofPowerSeries_X : ofPowerSeries R PowerSeries.X = ε := by
  ext <;> simp

/-- On polynomials, `DualNumber.ofPowerSeries` is evaluation at `ε`. -/
@[simp]
theorem ofPowerSeries_coe (p : Polynomial R) :
    ofPowerSeries R (p : R⟦X⟧) = Polynomial.aeval ε p := by
  ext <;> simp

/-- Reducing `f(ε)` modulo `ε` gives the constant coefficient of `f`. -/
theorem fstHom_comp_ofPowerSeries :
    ((fstHom R R R).comp (ofPowerSeries R) : R⟦X⟧ →+* R) = PowerSeries.constantCoeff :=
  RingHom.ext fst_ofPowerSeries

end DualNumber
