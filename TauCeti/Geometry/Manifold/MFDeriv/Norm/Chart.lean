/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import TauCeti.Geometry.Manifold.Riemannian.DerivativeBound

/-!
# Differentials read in a target chart, compared with Riemannian norms

Let `du x : T_xX →L[ℝ] T_{u x}M` be a family of linear maps along a map `u : X → M`, such as a weak
differential, where `X` is modelled on a normed space `F` and `M` carries a continuous Riemannian
metric. Read in a source chart `q` of `X` (`OpenPartialHomeomorph.sourceChartTangentHom`), `du`
has Riemannian norms; read moreover in the chart at `y : M` (`TauCeti.chartTangentHom`), it is a
family of linear maps between model spaces. Where `u ∘ q.symm` takes
values over a compact subset `K` of the target of the extended chart at `y`, the `Lᵖ` norm of the
second reading is bounded by a constant times that of the first, with a constant depending only on
`K` and `y` (`IsCompact.exists_forall_eLpNorm_chartTangentHom_le`).
-/

public section

open Bundle MeasureTheory Set
open scoped ENNReal Manifold NNReal

noncomputable section

namespace TauCeti

section ChartNorm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace F X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]

/-- **From Riemannian norms to a target chart.** Let `K` be a compact subset of the target of the
extended chart at `y`. There is a constant `C`, the same for all exponents `p`, such that the
following holds for every source chart `q`, every tangent-space homomorphism `du` along a map `u`
and every measure `μ`. If `du` read in `q` and in the chart at `y` is a.e. strongly measurable for
`μ`, and `u ∘ q.symm` takes almost all points into the part of the chart at `y` over `K`, then the
`Lᵖ(μ)` norm of this reading is at most `C` times that of the Riemannian norm of `du` read in `q`.

Measurability is needed because `eLpNorm` is `∞` on functions that are not a.e. strongly
measurable. -/
theorem _root_.IsCompact.exists_forall_eLpNorm_chartTangentHom_le {K : Set E} (hK : IsCompact K)
    (y : M) (hKe : K ⊆ (extChartAt I y).target) :
    ∃ C : ℝ≥0, ∀ (p : ℝ≥0∞) (q : OpenPartialHomeomorph X F) (u : X → M)
      (du : ∀ x, TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace I (u x)) (μ : Measure F),
      AEStronglyMeasurable (chartTangentHom 𝓘(ℝ, F) I q (chartAt H y) u du) μ →
      (∀ᵐ z ∂μ, u (q.symm z) ∈ (extChartAt I y).source ∩ extChartAt I y ⁻¹' K) →
      eLpNorm (chartTangentHom 𝓘(ℝ, F) I q (chartAt H y) u du) p μ ≤
        C * eLpNorm (fun z ↦ ‖q.sourceChartTangentHom u du z‖) p μ := by
  obtain ⟨C, hC0, hC⟩ := hK.exists_pos_forall_norm_mvfderiv_extChartAt_le y hKe
  refine ⟨C.toNNReal, fun p q u du μ hmeas hμ ↦ ?_⟩
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas (hμ.mono fun z hz ↦ ?_) p
  rw [chartTangentHom_eq_mvfderiv_comp_sourceChartTangentHom, ← extChartAt]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hC _ hz) (Real.le_norm_self _) (norm_nonneg _) hC0.le)

end ChartNorm

end TauCeti
