/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Power
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Measures in the group algebra

On a finite monoid, real singleton masses give the coefficients of an element of the complex
monoid algebra. When singletons are measurable, this sends Dirac measures to basis elements and
convolution of finite measures to multiplication. A representation of a finite group can therefore
act on convolution powers through ordinary powers in the group algebra.
-/

public section

noncomputable section

open Finset
open scoped MeasureTheory MonoidAlgebra

namespace MeasureTheory.Measure

variable {M : Type*} [Fintype M] [MeasurableSpace M]

/-- The complex monoid-algebra element whose coefficient at `x` is the real mass of `{x}`. -/
def toMonoidAlgebra (μ : Measure M) : ℂ[M] :=
  ∑ x, MonoidAlgebra.single x (μ.real {x} : ℂ)

/-- The expansion of a measure in the monoid basis, with its singleton masses as coefficients. -/
theorem toMonoidAlgebra_eq_sum (μ : Measure M) :
    μ.toMonoidAlgebra = ∑ x, MonoidAlgebra.single x (μ.real {x} : ℂ) := (rfl)

/-- Reading a coefficient recovers the corresponding singleton mass. -/
@[simp] theorem coeff_toMonoidAlgebra (μ : Measure M) (x : M) :
    μ.toMonoidAlgebra.coeff x = (μ.real {x} : ℂ) := by
  classical
  simp [toMonoidAlgebra_eq_sum, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

variable [MeasurableSingletonClass M]

/-- A Dirac measure is sent to the corresponding basis element. -/
@[simp] theorem toMonoidAlgebra_dirac (x : M) :
    (dirac x).toMonoidAlgebra = MonoidAlgebra.single x (1 : ℂ) := by
  classical
  ext y
  rw [coeff_toMonoidAlgebra, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : x = y
  · subst y
    simp [measureReal_def]
  · simp [measureReal_def, h]

variable [Monoid M]

/-- The monoid-algebra image of a convolution is the product of the two images. -/
@[simp] theorem toMonoidAlgebra_mconv (μ ν : Measure M) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ ∗ₘ ν).toMonoidAlgebra = μ.toMonoidAlgebra * ν.toMonoidAlgebra := by
  classical
  ext z
  have h := integral_mconv (μ := μ) (ν := ν)
    (f := ({z} : Set M).indicator fun _ => (1 : ℂ)) Integrable.of_finite
  rw [integral_indicator (measurableSet_singleton z), setIntegral_const] at h
  simp_rw [integral_fintype Integrable.of_finite] at h
  rw [coeff_toMonoidAlgebra, toMonoidAlgebra_eq_sum μ, toMonoidAlgebra_eq_sum ν, sum_mul]
  simp_rw [mul_sum, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simpa [Finsupp.single_apply, Set.indicator, eq_comm, Complex.real_smul, mul_sum, mul_ite]
    using h

/-- Convolution powers become powers in the monoid algebra. -/
@[simp] theorem toMonoidAlgebra_mconvolutionPower (μ : Measure M) [IsFiniteMeasure μ] (t : ℕ) :
    (μ.mconvolutionPower t).toMonoidAlgebra = μ.toMonoidAlgebra ^ t := by
  induction t with
  | zero => simp [MonoidAlgebra.one_def]
  | succ t ih => simp [mconvolutionPower_succ, pow_succ, ih]

end MeasureTheory.Measure
