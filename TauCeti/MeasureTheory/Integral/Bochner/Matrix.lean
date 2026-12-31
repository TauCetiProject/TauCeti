/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Resolvent.HermitianDilation
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# Bochner integrals of matrix-valued functions

For real or complex matrices with the Euclidean operator norm (`Matrix.Norms.L2Operator`),
the Bochner integral of an integrable matrix-valued function is computed entry by entry.

## Main results

* `MeasureTheory.integral_matrix_apply`: `(∫ ω, F ω ∂μ) i j = ∫ ω, F ω i j ∂μ`.
* `MeasureTheory.integrable_matrix_iff`: a matrix-valued function is integrable exactly when its
  entries are.
* `MeasureTheory.commute_entrywise_integral`: entrywise integration preserves commutation with a
  constant square matrix.
* `MeasureTheory.commute_entrywise_intervalIntegral`: the corresponding result for signed interval
  integrals.
* `MeasureTheory.integral_dotProduct_matrix_mulVec`: the bilinear form `u ⬝ᵥ M *ᵥ v` commutes with
  the integral.
* `MeasureTheory.integral_fromBlocks`: the integral of a block matrix-valued function is the block
  matrix of the integrals of its blocks.
* `MeasureTheory.MemLp.integrable_conjTranspose_mul_self`: the Gram product `Mᴴ M` of a
  square-integrable random matrix is integrable.
* `MeasureTheory.AEStronglyMeasurable.integrable_of_integrable_mul_self`: integrability of a
  random Hermitian matrix from that of its square, under a finite measure.
* `MeasureTheory.integral_mul_self_nonneg`: the second moment of a random Hermitian matrix
  is positive semidefinite.
* `MeasureTheory.sum_integral_fromBlocks_zero_conjTranspose_mul_self_le`: the sum of the second
  moments of the Hermitian dilations of square-integrable random rectangular matrices is bounded by
  the larger of the norms of the two sums of Gram moments.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace MeasureTheory

variable {Ω m n : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype m] [Fintype n]
  [DecidableEq n]

section EntrywiseCommutation

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- Entrywise integration preserves commutation with a constant square matrix. -/
theorem commute_entrywise_integral (B : Matrix ι ι 𝕜) (f : Ω → Matrix ι ι 𝕜)
    (hf : ∀ i j, Integrable (fun t ↦ f t i j) μ)
    (hB : ∀ᵐ t ∂μ, Commute B (f t)) :
    Commute B (Matrix.of fun i j ↦ ∫ t, f t i j ∂μ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, ← integral_const_mul, ← integral_mul_const]
  rw [← integral_finsetSum _ fun x _ ↦ (hf x j).const_mul _,
    ← integral_finsetSum _ fun x _ ↦ (hf i x).mul_const _]
  apply integral_congr_ae
  filter_upwards [hB] with t ht
  exact congrFun (congrFun ht.eq i) j

/-- Entrywise signed interval integration preserves commutation with a constant square matrix
that commutes with the integrand almost everywhere on the interval of integration. -/
theorem commute_entrywise_intervalIntegral {μ : Measure ℝ} (a b : ℝ) (B : Matrix ι ι 𝕜)
    (f : ℝ → Matrix ι ι 𝕜)
    (hf : ∀ i j, IntervalIntegrable (fun t ↦ f t i j) μ a b)
    (hB : ∀ᵐ t ∂μ.restrict (Set.uIoc a b), Commute B (f t)) :
    Commute B (Matrix.of fun i j ↦ ∫ t in a..b, f t i j ∂μ) := by
  rw [ae_restrict_uIoc_iff] at hB
  have h := (commute_entrywise_integral (μ := μ.restrict (Set.Ioc a b)) B f
    (fun i j ↦ (hf i j).1) hB.1).sub_right
      (commute_entrywise_integral (μ := μ.restrict (Set.Ioc b a)) B f
        (fun i j ↦ (hf i j).2) hB.2)
  have hmatrix :
      Matrix.of (fun i j ↦ ∫ t in a..b, f t i j ∂μ) =
        Matrix.of (fun i j ↦ ∫ t in Set.Ioc a b, f t i j ∂μ) -
          Matrix.of (fun i j ↦ ∫ t in Set.Ioc b a, f t i j ∂μ) := by
    ext i j
    simp only [intervalIntegral, Matrix.sub_apply, Matrix.of_apply]
  rw [hmatrix]
  exact h

end EntrywiseCommutation

section RealNormedSpace

variable {𝕜 : Type*} [RCLike 𝕜]

attribute [local instance] Matrix.l2OpNormedSpaceReal

/-- The entries of the Bochner integral of an integrable matrix-valued function, for the Euclidean
operator norm on matrices, are the integrals of the entries. -/
theorem integral_matrix_apply {F : Ω → Matrix m n 𝕜}
    (hF : Integrable F μ) (i : m) (j : n) :
    (∫ ω, F ω ∂μ) i j = ∫ ω, F ω i j ∂μ :=
  ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ 𝕜 i j)).integral_comp_comm hF).symm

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

open scoped Matrix in
/-- The bilinear form `u ⬝ᵥ M *ᵥ v` of a matrix commutes with the Bochner integral of an integrable
matrix-valued function. `TauCeti.dotProduct_mulVec_integral` is the version for the matrix of the
integrals of the entries. -/
theorem integral_dotProduct_matrix_mulVec {F : Ω → Matrix m n 𝕜} (hF : Integrable F μ)
    (u : m → 𝕜) (v : n → 𝕜) : ∫ ω, u ⬝ᵥ F ω *ᵥ v ∂μ = u ⬝ᵥ (∫ ω, F ω ∂μ) *ᵥ v := by
  have h : ∫ ω, F ω ∂μ = Matrix.of fun i j ↦ ∫ ω, F ω i j ∂μ :=
    Matrix.ext (integral_matrix_apply hF)
  rw [h, TauCeti.dotProduct_mulVec_integral (integrable_matrix_iff.1 hF)]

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

open scoped Matrix in
/-- The second moments of the Hermitian dilations `[[0, Zᵢᴴ], [Zᵢ, 0]]` of square-integrable random
rectangular matrices are block diagonal with the Gram moments `E Zᵢᴴ Zᵢ` and `E Zᵢ Zᵢᴴ`, so their
sum over `s` is at most `max ‖∑ᵢ E Zᵢ Zᵢᴴ‖ ‖∑ᵢ E Zᵢᴴ Zᵢ‖` times the identity. -/
theorem sum_integral_fromBlocks_zero_conjTranspose_mul_self_le [DecidableEq m] {ι : Type*}
    {Z : ι → Ω → Matrix m n 𝕜} (s : Finset ι) (hZ : ∀ i ∈ s, MemLp (Z i) 2 μ) :
    ∑ i ∈ s, ∫ ω, Matrix.fromBlocks 0 (Z i ω)ᴴ (Z i ω) 0 *
        Matrix.fromBlocks 0 (Z i ω)ᴴ (Z i ω) 0 ∂μ ≤
      max ‖∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ‖ ‖∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ‖ •
        (1 : Matrix (n ⊕ m) (n ⊕ m) 𝕜) := by
  have hZ₁ (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ (Z i ω)ᴴ * Z i ω) μ :=
    (hZ i hi).integrable_conjTranspose_mul_self
  -- `Z Zᴴ` is the Gram product of `Zᴴ`, which has the same norm.
  have hZ₂ (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ Z i ω * (Z i ω)ᴴ) μ := by
    have hZH : MemLp (fun ω ↦ (Z i ω)ᴴ) 2 μ :=
      (hZ i hi).of_le (continuous_id.matrix_conjTranspose.comp_aestronglyMeasurable
        (hZ i hi).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ (Matrix.l2_opNorm_conjTranspose (Z i ω)).le)
    simpa only [Matrix.conjTranspose_conjTranspose] using hZH.integrable_conjTranspose_mul_self
  have hV : ∑ i ∈ s, ∫ ω, Matrix.fromBlocks 0 (Z i ω)ᴴ (Z i ω) 0 *
      Matrix.fromBlocks 0 (Z i ω)ᴴ (Z i ω) 0 ∂μ = Matrix.fromBlocks
        (∑ i ∈ s, ∫ ω, (Z i ω)ᴴ * Z i ω ∂μ) 0 0 (∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᴴ ∂μ) := by
    have hB (i : ι) (hi : i ∈ s) :
        ∫ ω, Matrix.fromBlocks ((Z i ω)ᴴ * Z i ω) 0 0 (Z i ω * (Z i ω)ᴴ) ∂μ =
        Matrix.fromBlocks (∫ ω, (Z i ω)ᴴ * Z i ω ∂μ) 0 0 (∫ ω, Z i ω * (Z i ω)ᴴ ∂μ) := by
      simpa only [Pi.zero_apply, integral_zero] using integral_fromBlocks (hZ₁ i hi)
        (integrable_zero Ω (Matrix n m 𝕜) μ) (integrable_zero Ω (Matrix m n 𝕜) μ) (hZ₂ i hi)
    simp only [Matrix.fromBlocks_zero_conjTranspose_mul_self]
    rw [Finset.sum_congr rfl hB]
    ext (k | k) (l | l) <;> simp [Matrix.sum_apply]
  -- Both Gram moments are Hermitian, hence at most their norms times the identity.
  have hH := isSelfAdjoint_sum s fun i _ ↦ IsSelfAdjoint.of_nonneg
    (integral_mul_self_nonneg (μ := μ) (ae_of_all _ fun ω ↦
      Matrix.isHermitian_fromBlocks_zero_conjTranspose (Z i ω)))
  rw [hV, ← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.isHermitian_fromBlocks_iff] at hH
  obtain ⟨h₁₁, -, -, h₂₂⟩ := hH
  rw [hV, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero,
    Matrix.fromBlocks_le_fromBlocks_iff]
  exact ⟨Matrix.IsHermitian.le_smul_one_of_l2_opNorm_le h₁₁ (le_max_right _ _),
    Matrix.IsHermitian.le_smul_one_of_l2_opNorm_le h₂₂ (le_max_left _ _)⟩

end RealNormedSpace

end MeasureTheory
