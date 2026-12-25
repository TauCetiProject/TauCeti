/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

/-!
# Chart Gram matrices of nondegenerate metrics induced by Riemannian metrics

The Gram matrix of a tangent frame and the canonical chart Gram matrix agree with
those of the chart representative of the associated nondegenerate metric.
-/

public noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold Riemannian.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {x₀ y : M}

/-- The tangent frame Gram matrix is the chart metric matrix in the model basis. -/
theorem gram_basisAt_eq_chartMetric {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (b : Basis ι ℝ E)
    (hy : y ∈ (extChartAt I x₀).source) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let e := trivializationAt E (TangentSpace I) x₀
    let hbase : y ∈ e.baseSet := by simpa [e] using hy
    Matrix.gram ℝ (e.basisAt b hbase) = LinearMap.toMatrix₂Aux ℝ b b
      (g.toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let e := trivializationAt E (TangentSpace I) x₀
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  ext i j
  simp only [Matrix.gram_apply, LinearMap.toMatrix₂Aux_apply, ContinuousLinearMap.toBilinForm_apply,
    ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply_basis _ b hy,
    toNondegenerateMetric_apply, inner_riemannianBundle]
  have hframe (k : ι) : e.basisAt b hbase k = e.localFrame b k y :=
    (e.localFrame_apply_of_mem_baseSet b hbase).symm
  exact congrArg₂ (fun u v ↦ g.inner y u v) (hframe i) (hframe j)

variable [FiniteDimensional ℝ E] in
/-- The canonical chart Gram matrix is the matrix of the chart metric in the model basis. -/
theorem chartGramMatrix_eq_toMatrix₂Aux {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (hy : y ∈ (extChartAt I x₀).source) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let b := Module.finBasis ℝ E
    chartGramMatrix (I := I) x₀ y = LinearMap.toMatrix₂Aux ℝ b b
      (g.toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := Module.finBasis ℝ E
  let e := trivializationAt E (TangentSpace I) x₀
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  have hgram : Matrix.gram ℝ (e.basisAt b hbase) = chartGramMatrix (I := I) x₀ y := by
    simpa using gram_basisAt_finBasis_reindex (Equiv.refl _) x₀ hbase
  dsimp only
  exact hgram.symm.trans (g.gram_basisAt_eq_chartMetric b hy)

end Bundle.ContMDiffRiemannianMetric
