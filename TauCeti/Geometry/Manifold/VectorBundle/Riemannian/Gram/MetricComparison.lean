/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Gram
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Determinant.Sqrt
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-! # Gram determinants under metric comparison -/

public noncomputable section

open Matrix
open scoped ContDiff Manifold MatrixOrder

namespace Bundle.ContMDiffRiemannianMetric

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n m : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousConstSMul ℝ (E x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A quadratic bound `g₁ ≤ c • g₀` on one fibre gives a factor of
`Real.sqrt c ^ Fintype.card ι` for the square root of a Gram determinant. The vector
family may be linearly dependent. -/
theorem sqrt_det_matrix_inner_le_of_inner_le
    (g₀ : ContMDiffRiemannianMetric IB n F E) (g₁ : ContMDiffRiemannianMetric IB m F E)
    (x : B) (v : ι → E x) {c : ℝ}
    (h : ∀ a, g₁.inner x a a ≤ c * g₀.inner x a a) :
    √(Matrix.of fun i j ↦ g₁.inner x (v i) (v j)).det ≤
      Real.sqrt c ^ Fintype.card ι * √(Matrix.of fun i j ↦ g₀.inner x (v i) (v j)).det := by
  let A : Matrix ι ι ℝ := Matrix.of fun i j ↦ g₀.inner x (v i) (v j)
  let B : Matrix ι ι ℝ := Matrix.of fun i j ↦ g₁.inner x (v i) (v j)
  have hAp : A.PosSemidef := g₀.posSemidef_matrix_inner x v
  have hBp : B.PosSemidef := g₁.posSemidef_matrix_inner x v
  have hA := isHermitian_iff_isSymm.mp hAp.isHermitian
  have hB := isHermitian_iff_isSymm.mp hBp.isHermitian
  let d := max c 0
  have hd : Real.sqrt d = Real.sqrt c := by
    dsimp only [d]
    rw [← Real.sq_sqrt', Real.sqrt_sq (Real.sqrt_nonneg _)]
  have hBA : B ≤ d • A := by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((hA.smul d).sub hB)) fun a ↦ ?_
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [g₀.star_dotProduct_matrix_inner_mulVec, g₁.star_dotProduct_matrix_inner_mulVec, sub_nonneg]
    refine (h _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
    exact g₀.toRiemannianMetric.inner_self_nonneg x _
  calc
    √B.det ≤ √(d • A).det := Real.sqrt_le_sqrt (hBp.det_le_det hBA)
    _ = Real.sqrt d ^ Fintype.card ι * √A.det := Matrix.sqrt_det_smul A (le_max_right _ _)
    _ = Real.sqrt c ^ Fintype.card ι * √A.det := by rw [hd]

end Bundle.ContMDiffRiemannianMetric
