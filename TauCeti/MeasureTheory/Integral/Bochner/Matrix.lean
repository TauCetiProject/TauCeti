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
* `MeasureTheory.integral_fromBlocks`: the integral of a block matrix-valued function is the block
  matrix of the integrals of its blocks.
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

/-- The Bochner integral of a block matrix-valued function with integrable blocks is the block
matrix of their integrals. -/
theorem integral_fromBlocks {l o : Type*} [Fintype l] [Fintype o] [DecidableEq l]
    {A : Ω → Matrix m n 𝕜} {B : Ω → Matrix m l 𝕜} {C : Ω → Matrix o n 𝕜} {D : Ω → Matrix o l 𝕜}
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) (hD : Integrable D μ) :
    ∫ ω, Matrix.fromBlocks (A ω) (B ω) (C ω) (D ω) ∂μ =
      Matrix.fromBlocks (∫ ω, A ω ∂μ) (∫ ω, B ω ∂μ) (∫ ω, C ω ∂μ) (∫ ω, D ω ∂μ) := by
  -- Each block enters through a continuous linear embedding into the block matrices.
  let L₁ : Matrix m n 𝕜 →L[ℝ] Matrix (m ⊕ o) (n ⊕ l) 𝕜 := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.fromBlocks M 0 0 0
      map_add' := fun M N ↦ by simp [Matrix.fromBlocks_add]
      map_smul' := fun c M ↦ by simp [Matrix.fromBlocks_smul] }
  let L₂ : Matrix m l 𝕜 →L[ℝ] Matrix (m ⊕ o) (n ⊕ l) 𝕜 := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.fromBlocks 0 M 0 0
      map_add' := fun M N ↦ by simp [Matrix.fromBlocks_add]
      map_smul' := fun c M ↦ by simp [Matrix.fromBlocks_smul] }
  let L₃ : Matrix o n 𝕜 →L[ℝ] Matrix (m ⊕ o) (n ⊕ l) 𝕜 := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.fromBlocks 0 0 M 0
      map_add' := fun M N ↦ by simp [Matrix.fromBlocks_add]
      map_smul' := fun c M ↦ by simp [Matrix.fromBlocks_smul] }
  let L₄ : Matrix o l 𝕜 →L[ℝ] Matrix (m ⊕ o) (n ⊕ l) 𝕜 := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.fromBlocks 0 0 0 M
      map_add' := fun M N ↦ by simp [Matrix.fromBlocks_add]
      map_smul' := fun c M ↦ by simp [Matrix.fromBlocks_smul] }
  have h (P : Matrix m n 𝕜) (Q : Matrix m l 𝕜) (R : Matrix o n 𝕜) (S : Matrix o l 𝕜) :
      Matrix.fromBlocks P Q R S = L₁ P + L₂ Q + L₃ R + L₄ S := by
    simp [L₁, L₂, L₃, L₄, Matrix.fromBlocks_add]
  have h₁₂ : Integrable (fun ω ↦ L₁ (A ω) + L₂ (B ω)) μ :=
    (L₁.integrable_comp hA).add (L₂.integrable_comp hB)
  have h₁₂₃ : Integrable (fun ω ↦ L₁ (A ω) + L₂ (B ω) + L₃ (C ω)) μ :=
    h₁₂.add (L₃.integrable_comp hC)
  simp only [h]
  rw [integral_add h₁₂₃ (L₄.integrable_comp hD), integral_add h₁₂ (L₃.integrable_comp hC),
    integral_add (L₁.integrable_comp hA) (L₂.integrable_comp hB), L₁.integral_comp_comm hA,
    L₂.integral_comp_comm hB, L₃.integral_comp_comm hC, L₄.integral_comp_comm hD]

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
