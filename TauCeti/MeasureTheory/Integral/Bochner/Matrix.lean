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
* `MeasureTheory.integral_dotProduct_matrix_mulVec`: the bilinear form `u ⬝ᵥ M *ᵥ v` commutes with
  the integral.
* `MeasureTheory.integrable_matrix_iff`: a matrix-valued function is integrable exactly when its
  entries are.
* `MeasureTheory.integral_fromBlocks`: the integral of a block matrix-valued function is the block
  matrix of the integrals of its blocks.
* `MeasureTheory.MemLp.integrable_conjTranspose_mul_self`: the Gram product `Mᴴ M` of a
  square-integrable random matrix is integrable.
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

open scoped Matrix in
/-- The bilinear form `u ⬝ᵥ M *ᵥ v` of a matrix commutes with the Bochner integral of an integrable
matrix-valued function. -/
theorem integral_dotProduct_matrix_mulVec {F : Ω → Matrix m n 𝕜} (hF : Integrable F μ)
    (u : m → 𝕜) (v : n → 𝕜) : ∫ ω, u ⬝ᵥ F ω *ᵥ v ∂μ = u ⬝ᵥ (∫ ω, F ω ∂μ) *ᵥ v := by
  let q : Matrix m n 𝕜 →ₗ[ℝ] 𝕜 :=
    { toFun := fun A ↦ u ⬝ᵥ A *ᵥ v
      map_add' := fun A B ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  exact (LinearMap.toContinuousLinearMap q).integral_comp_comm hF

/-- A matrix-valued function is integrable for the Euclidean operator norm exactly when all its
entries are integrable. -/
theorem integrable_matrix_iff {F : Ω → Matrix m n 𝕜} :
    Integrable F μ ↔ ∀ i j, Integrable (fun ω ↦ F ω i j) μ := by
  classical
  refine ⟨fun hF i j ↦
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ 𝕜 i j)).integrable_comp hF,
    fun h ↦ ?_⟩
  -- A matrix is the sum of its entries times the matrix units.
  have hF : F = fun ω ↦ ∑ i, ∑ j, F ω i j • Matrix.single i j (1 : 𝕜) := by
    ext1 ω
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single (F ω)
  rw [hF]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (h i j).smul_const _

/-- The Bochner integral of a block matrix-valued function with integrable blocks is the block
matrix of their integrals. -/
theorem integral_fromBlocks {l o : Type*} [Fintype l] [Fintype o] [DecidableEq l]
    {A : Ω → Matrix m n 𝕜} {B : Ω → Matrix m l 𝕜} {C : Ω → Matrix o n 𝕜} {D : Ω → Matrix o l 𝕜}
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) (hD : Integrable D μ) :
    ∫ ω, Matrix.fromBlocks (A ω) (B ω) (C ω) (D ω) ∂μ =
      Matrix.fromBlocks (∫ ω, A ω ∂μ) (∫ ω, B ω ∂μ) (∫ ω, C ω ∂μ) (∫ ω, D ω ∂μ) := by
  have hF : Integrable (fun ω ↦ Matrix.fromBlocks (A ω) (B ω) (C ω) (D ω)) μ :=
    integrable_matrix_iff.2 fun
      | .inl i, .inl j => integrable_matrix_iff.1 hA i j
      | .inl i, .inr j => integrable_matrix_iff.1 hB i j
      | .inr i, .inl j => integrable_matrix_iff.1 hC i j
      | .inr i, .inr j => integrable_matrix_iff.1 hD i j
  ext (i | i) (j | j) <;>
    simp only [integral_matrix_apply hF, integral_matrix_apply hA, integral_matrix_apply hB,
      integral_matrix_apply hC, integral_matrix_apply hD, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

open scoped Matrix in
/-- The Gram product `Mᴴ M` of a square-integrable random matrix is integrable, since
`‖Mᴴ M‖ = ‖M‖²`. -/
theorem MemLp.integrable_conjTranspose_mul_self {M : Ω → Matrix m n 𝕜} (hM : MemLp M 2 μ) :
    Integrable (fun ω ↦ (M ω)ᴴ * M ω) μ :=
  (hM.integrable_norm_pow two_ne_zero).mono'
    ((continuous_id.matrix_conjTranspose.matrix_mul continuous_id).comp_aestronglyMeasurable
      hM.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ((Matrix.l2_opNorm_conjTranspose_mul_self (M ω)).trans (sq _).symm).le)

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
