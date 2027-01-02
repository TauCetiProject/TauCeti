/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-! # Gram matrices of Riemannian bundle metrics

The Gram matrix of a family in a fibre evaluates to the matrix of metric pairings. Its
positivity and its evaluation on linear combinations follow from the inner-product-space laws.
-/

public noncomputable section

open Matrix
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousConstSMul ℝ (E x)]
  {ι : Type*}

/-- The Gram matrix in the fibre inner product associated with a metric consists of
its pairings on the given vectors. -/
theorem gram_eq_matrix_inner (g : ContMDiffRiemannianMetric IB n F E) (x : B) (v : ι → E x) :
    letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
    Matrix.gram ℝ v = Matrix.of (fun i j ↦ g.inner x (v i) (v j)) :=
  Matrix.ext fun i j ↦ g.inner_eq x (v i) (v j)

/-- The matrix of pairings of a vector family in a metric fibre is positive semidefinite. -/
theorem posSemidef_matrix_inner (g : ContMDiffRiemannianMetric IB n F E) (x : B) (v : ι → E x) :
    (Matrix.of fun i j ↦ g.inner x (v i) (v j)).PosSemidef := by
  let _ : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  rw [← g.gram_eq_matrix_inner x v]
  exact Matrix.posSemidef_gram ℝ v

/-- The matrix of metric pairings of a finite linearly independent family is positive definite. -/
theorem posDef_matrix_inner [Finite ι]
    (g : ContMDiffRiemannianMetric IB n F E) (x : B) {v : ι → E x}
    (hv : LinearIndependent ℝ v) : (Matrix.of fun i j ↦ g.inner x (v i) (v j)).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  rw [← g.gram_eq_matrix_inner x v]
  exact Matrix.posDef_gram_of_linearIndependent hv

/-- Evaluating the matrix of metric pairings gives the pairing of the corresponding
linear combinations. -/
theorem star_dotProduct_matrix_inner_mulVec [Fintype ι]
    (g : ContMDiffRiemannianMetric IB n F E) (x : B) (v : ι → E x) (a b : ι → ℝ) :
    star a ⬝ᵥ (Matrix.of fun i j ↦ g.inner x (v i) (v j)) *ᵥ b =
      g.inner x (∑ i, a i • v i) (∑ i, b i • v i) := by
  let _ : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  rw [← g.gram_eq_matrix_inner x v, Matrix.star_dotProduct_gram_mulVec, g.inner_eq]

end Bundle.ContMDiffRiemannianMetric
