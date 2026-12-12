/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bochner integrals of matrix-valued functions

For real or complex matrices with the Euclidean operator norm (`Matrix.Norms.L2Operator`),
the Bochner integral of an integrable matrix-valued function is computed entry by entry.

## Main results

* `MeasureTheory.integral_matrix_apply`: `(∫ ω, F ω ∂μ) i j = ∫ ω, F ω i j ∂μ`.
* `MeasureTheory.AEStronglyMeasurable.integrable_of_integrable_mul_self`: integrability of a
  random Hermitian matrix from that of its square, under a finite measure.
* `MeasureTheory.integral_mul_self_nonneg`: the second moment of a random Hermitian matrix
  is positive semidefinite.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace MeasureTheory

variable {Ω m n : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype m] [Fintype n]
  [DecidableEq n]

section RealNormedSpace

variable {𝕜 : Type*} [RCLike 𝕜]

attribute [local instance] Matrix.l2OpNormedSpaceReal

/-- The entries of the Bochner integral of an integrable matrix-valued function, for the Euclidean
operator norm on matrices, are the integrals of the entries. -/
theorem integral_matrix_apply {F : Ω → Matrix m n 𝕜}
    (hF : Integrable F μ) (i : m) (j : n) :
    (∫ ω, F ω ∂μ) i j = ∫ ω, F ω i j ∂μ :=
  ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ 𝕜 i j)).integral_comp_comm hF).symm

variable {X : Ω → Matrix n n 𝕜}

/-- A random Hermitian matrix with integrable square is integrable. -/
theorem AEStronglyMeasurable.integrable_of_integrable_mul_self [IsFiniteMeasure μ]
    (hXm : AEStronglyMeasurable X μ)
    (hX : ∀ᵐ ω ∂μ, (X ω).IsHermitian) (hX2 : Integrable (fun ω ↦ X ω * X ω) μ) :
    Integrable X μ := by
  refine ((integrable_const (1 : ℝ)).add hX2.norm).mono' hXm ?_
  filter_upwards [hX] with ω hω
  have h := hω.isSelfAdjoint.norm_mul_self
  simp only [Pi.add_apply]
  nlinarith [norm_nonneg (X ω)]

/-- The second moment `E X²` of a random Hermitian matrix is positive semidefinite. -/
theorem integral_mul_self_nonneg (hX : ∀ᵐ ω ∂μ, (X ω).IsHermitian) :
    0 ≤ ∫ ω, X ω * X ω ∂μ :=
  integral_nonneg_of_ae (hX.mono fun _ hω ↦ hω.isSelfAdjoint.mul_self_nonneg)

end RealNormedSpace

end MeasureTheory
