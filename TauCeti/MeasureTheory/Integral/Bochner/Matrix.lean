/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bochner integrals of matrix-valued functions

For complex matrices with the Euclidean operator norm (`Matrix.Norms.L2Operator`), the Bochner
integral of an integrable matrix-valued function is computed entry by entry.

## Main results

* `MeasureTheory.integral_matrix_apply`: `(∫ ω, F ω ∂μ) i j = ∫ ω, F ω i j ∂μ`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace MeasureTheory

variable {Ω m n : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype m] [Fintype n]
  [DecidableEq n]

/-- The entries of the Bochner integral of an integrable matrix-valued function, for the Euclidean
operator norm on matrices, are the integrals of the entries. -/
theorem integral_matrix_apply {F : Ω → Matrix m n ℂ} (hF : Integrable F μ) (i : m) (j : n) :
    (∫ ω, F ω ∂μ) i j = ∫ ω, F ω i j ∂μ :=
  ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).integral_comp_comm hF).symm

end MeasureTheory
