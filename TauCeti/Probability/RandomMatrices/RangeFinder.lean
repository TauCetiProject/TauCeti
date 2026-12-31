/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.Analysis.Matrix.RangeFinder
import TauCeti.Analysis.Matrix.CovariancePseudoInverse

/-!
# Integrability of the range-finder error

For any finite measure on real test matrices `Ω`, the squared Frobenius error of projecting
`A` onto the column space of `A * Ω` is integrable. The zero approximation gives a uniform bound.
-/

public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius

/-- The squared Frobenius error of the range finder is integrable for any finite measure
on real test matrices. -/
theorem Matrix.integrable_frobenius_norm_sub_rangeProj_mul_sq {m n l : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype l] [DecidableEq l]
    (A : Matrix m n ℝ) (μ : Measure (Matrix n l ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun Ω ↦ ‖A - Matrix.rangeProj (A * Ω) * A‖ ^ 2) μ := by
  have hmul : Measurable fun Ω : Matrix n l ℝ ↦ A * Ω :=
    (by fun_prop : Continuous fun Ω : Matrix n l ℝ ↦ A * Ω).measurable
  have herr : Continuous fun P : Matrix m m ℝ ↦ ‖A - P * A‖ ^ 2 := by fun_prop
  refine (integrable_const (‖A‖ ^ 2)).mono'
    (herr.measurable.comp (Matrix.measurable_rangeProj.comp hmul)).aestronglyMeasurable
    (.of_forall fun Ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  simpa using Matrix.frobenius_norm_sub_rangeProj_mul_le A (A * Ω) 0
