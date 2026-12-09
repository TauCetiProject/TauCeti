/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.ManifoldChartCurrent.Riemannian
public import Mathlib.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NormDet
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv

/-!
# Unit-comass bounds for chart-local simplex evaluations

When a Lipschitz simplex lies in one preferred chart, its evaluation on a unit-comass form
is bounded by the integral of the Jacobian in the Riemannian tangent norm. In the pullback
formula the cutoff is one along the simplex, and the pointwise estimate is the alternating
map bound by the norm determinant of the pulled-back differential.
-/

public section

noncomputable section

open Bundle Manifold CategoryTheory Filter MeasureTheory Set TopologicalSpace
open scoped Bundle ContDiff ENNReal Manifold NNReal Simplicial Topology

namespace TauCeti.TopCat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace I q)] {n : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin n)

/-- The Jacobian of the coordinate simplex followed by the inverse chart, computed in the
Riemannian tangent norm of the target. -/
def simplexChartJacobian (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)) (x : M) (t : D) : ℝ :=
  let f := simplexInChart (I := I) σ x
  (((mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (f t)).comp
    (fderivWithin ℝ f (fullSimplex n) t)).toLinearMap).normDet

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The expression in chart coordinates for the Jacobian of a Lipschitz simplex. -/
theorem simplexChartJacobian_def (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌))
    (x : M) (t : D) :
    simplexChartJacobian (I := I) σ x t =
      let f := simplexInChart (I := I) σ x
      (((mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (f t)).comp
        (fderivWithin ℝ f (fullSimplex n) t)).toLinearMap).normDet := (rfl)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The Jacobian in simplex coordinates is nonnegative. -/
theorem simplexChartJacobian_nonneg (σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌))
    (x : M) (t : D) : 0 ≤ simplexChartJacobian (I := I) σ x t := by
  rw [simplexChartJacobian_def]
  exact LinearMap.normDet_nonneg _

/-- A chart simplex current evaluates a unit-comass form by at most its integrated Jacobian. -/
theorem eNorm_simplexChartCurrentWith_apply_le_lintegral_simplexChartJacobian
    {σ : (lipschitzSingularSubcomplex M).obj (.op ⦋n⦌)} {x : M}
    (hx : range (simplexOnFull σ) ⊆ (extChartAt I x).source)
    (c : SimplexChartCutoff I σ x) {K : ℝ≥0}
    (hK : LipschitzOnWith K (simplexInChart (I := I) σ x) (fullSimplex n))
    (η : TestForm I M n) (hη : ∀ q, ‖TestForm.formEquiv η q‖ ≤ 1) :
    ‖simplexChartCurrentWith σ x c η‖ₑ ≤
      ∫⁻ t in fullSimplex n, ENNReal.ofReal (simplexChartJacobian (I := I) σ x t) := by
  rw [simplexChartCurrentWith_apply c hK]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (isCompact_fullSimplex n).measurableSet] with t ht
  let f := simplexInChart (I := I) σ x
  let q := (extChartAt I x).symm (f t)
  have hq : q = simplexOnFull σ ⟨t, ht⟩ := extChartAt_symm_simplexInChart_of_mem hx ht
  have hf : f t ∈ (extChartAt I x).target := simplexInChart_mem_target_of_mem hx ht
  have hcut : c.cutoff q = 1 := c.eq_one.self_of_nhdsSet _ (hq ▸ mem_range_self _)
  let L : D →L[ℝ] TangentSpace I q := (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm
    (range I) (f t)).comp (fderivWithin ℝ f (fullSimplex n) t)
  rw [TestForm.chartPullbackCLM_apply_of_mem _ _ _ _ _ η hf, hcut, one_smul,
    RoughForm.inChartAt_apply, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  exact ((TestForm.formEquiv η q).le_opNorm_mul_normDet L.toLinearMap
    (EuclideanSpace.basisFun (Fin n) ℝ)).trans
    (mul_le_of_le_one_left (LinearMap.normDet_nonneg _) (hη q))

end TauCeti.TopCat
