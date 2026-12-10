/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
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

/-- The operator norm on real or complex matrices defines a real normed-space structure
extending the existing real scalar action. -/
local instance matrixL2OpNormedSpaceReal : NormedSpace ℝ (Matrix m n 𝕜) where
  norm_smul_le r A := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r A]
    exact (norm_smul_le _ _).trans_eq (by rw [RCLike.norm_ofReal, Real.norm_eq_abs])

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
    0 ≤ ∫ ω, X ω * X ω ∂μ := by
  refine integral_nonneg_of_ae (hX.mono fun ω hω ↦ ?_)
  have h := Matrix.posSemidef_conjTranspose_mul_self (X ω)
  rw [hω.eq] at h
  exact Matrix.nonneg_iff_posSemidef.2 h

end RealNormedSpace

end MeasureTheory
