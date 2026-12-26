/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.ScalarVariation
import TauCeti.Analysis.Calculus.ContDiff.TimeReparametrization
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Family
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Family
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family
import TauCeti.Geometry.RicciFlow.ConnectionVariation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.SMul

/-!
# Scalar curvature evolution under Ricci flow

For a smooth family of positive metrics, suppose the velocity at `t` is `-2 Ric + a g`
with spatially constant `a`. The scalar curvature satisfies

`∂ₜ R = ΔR + 2|Ric|² - aR`.

The reaction norm is expressed as the trace of the square of raised Ricci. For unforced
Ricci flow, `a = 0`, it is also written as a coefficient-square sum in any orthonormal basis.

The proof specializes the first variation of scalar curvature
`∂ₜ R = div (div h) - Δ (tr_g h) - ⟨h, Ric⟩`
to `h = -2 Ric + a g`. Contracted Bianchi gives `div (div h) = -ΔR`, and the constant
`tr_g(a g) = a·dim` gives `-Δ (tr_g h) = 2ΔR`. The pairing with Ricci gives
`2|Ric|² - aR`. The metric equation is needed at `t` for all spatial points.

`TauCeti.IsRicciFlowOn.hasDerivAt_scalarCurvature_sum` derives the coefficient-square formula
at interior times of a Ricci flow on a time set `s`. The flow hypothesis supplies joint metric
smoothness within `s` and the within-set metric equation. The theorem uses the canonical
Levi-Civita connections, so no connection family is an input.
`TauCeti.IsRicciFlowOn.hasDerivAt_scalarCurvature_sum_of_mem_Ioo` specializes this result to
flows on `Icc a b` and times in `Ioo a b`.

## References

* P. Topping, *Lectures on the Ricci Flow*, CUP (2006), Proposition 2.5.4, equation (2.5.5), p.42.
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
-/

public section

open Bundle FiberBundle CovariantDerivative
open scoped ContDiff Manifold Topology RealInnerProductSpace

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)

/-- For the metric velocity `h = -2 Ric`, contracted Bianchi gives `div (div h) = -Δ Scal`. -/
private theorem divergence_rieszDual_divergenceBilinearTensor_neg_two_ricciTensor (x : M) :
    divergence I (fun y ↦ Riemannian.Tensor.rieszDual y
      ((leviCivitaConnection I M).divergenceBilinearTensor ((-2 : ℝ) • fun z ↦
        ((leviCivitaConnection I M).ricciTensor z).toContinuousBilinearMap) y)) x =
      -laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x := by
  have hfield : (fun y ↦ Riemannian.Tensor.rieszDual y
      ((leviCivitaConnection I M).divergenceBilinearTensor ((-2 : ℝ) • fun z ↦
        ((leviCivitaConnection I M).ricciTensor z).toContinuousBilinearMap) y)) =
      (-2 : ℝ) • fun y ↦ Riemannian.Tensor.rieszDual y
        ((leviCivitaConnection I M).divergenceBilinearTensor (fun z ↦
          ((leviCivitaConnection I M).ricciTensor z).toContinuousBilinearMap) y) := by
    funext y
    rw [divergenceBilinearTensor_const_smul, map_smul, Pi.smul_apply]
  rw [hfield, rieszDual_divergenceBilinearTensor_ricciTensor_eq_mgradient, ← mgradient_smul,
    smul_smul, ← laplaceBeltrami_def, laplaceBeltrami_smul I _
      (((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp))]
  norm_num

/-- For the metric velocity `h = -2 Ric`, `Δ (tr_g h) = -2 Δ Scal`. -/
private theorem laplaceBeltrami_metricTrace_neg_two_ricciTensor (x : M) :
    laplaceBeltrami I (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂
      (((-2 : ℝ) • fun z ↦
        ((leviCivitaConnection I M).ricciTensor z).toContinuousBilinearMap) y))) x =
      -2 * laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x := by
  have hS : ContMDiff I 𝓘(ℝ) 2 (leviCivitaConnection I M).scalarCurvature :=
    ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp)
  rw [← laplaceBeltrami_smul I _ hS]
  congr 1
  funext y
  let e := stdOrthonormalBasis ℝ (TangentSpace I y)
  rw [LinearMap.BilinMap.metricTrace_eq_sum _ e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    (leviCivitaConnection I M).scalarCurvature_eq_sum y e, Finset.mul_sum]
  simp

section FixedConnection

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {t : ℝ}
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

private theorem divergenceBilinearTensor_variation_of_ricciFlow_add_metric
    (a : ℝ) (hcov : (g.metric t).IsLeviCivitaConnection cov)
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * cov.ricciTensor y u v + a * g (t, y) u v) t)
    (x : M) :
    (leviCivitaConnection I M).divergenceBilinearTensor (g.variation t 1) x =
      (leviCivitaConnection I M).divergenceBilinearTensor
        ((-2 : ℝ) • fun y ↦ ((leviCivitaConnection I M).ricciTensor y).toContinuousBilinearMap)
        x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hRic := g.ricciTensor_eq_ricciTensor_leviCivitaConnection_of_apply_eq_inner hcov hg
  rw [divergenceBilinearTensor_congr _ _ (fun _ hY ↦
    (g.apply_eq_leviCivitaConnection_of_apply_eq_inner hcov hg hY).symm)]
  rw [← hRic, divergenceBilinearTensor_congr _ _ (fun _ hY ↦
    (g.apply_eq_leviCivitaConnection_of_apply_eq_inner hcov hg hY).symm)]
  ext v
  rw [divergenceBilinearTensor_apply_eq_sum _ _ b, divergenceBilinearTensor_apply_eq_sum _ _ b]
  simp only [g.derivBilinearTensor_variation_of_ricciFlow_add_metric
    a hcov.isMetricCompatible hflow,
    derivBilinearTensor_const_smul, ← derivRicciTensor_def]

private theorem laplaceBeltrami_metricTrace_variation_of_ricciFlow_add_metric
    (a : ℝ) (hcov : (g.metric t).IsLeviCivitaConnection cov)
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * cov.ricciTensor y u v + a * g (t, y) u v) t)
    (x : M) :
    laplaceBeltrami I (fun y ↦ LinearMap.BilinMap.metricTrace
      (ContinuousLinearMap.toLinearMap₁₂ (g.variation t 1 y))) x =
      -2 * laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x := by
  let B := (-2 : ℝ) • fun y ↦
    ((leviCivitaConnection I M).ricciTensor y).toContinuousBilinearMap
  have hRic := g.ricciTensor_eq_ricciTensor_leviCivitaConnection_of_apply_eq_inner hcov hg
  have hTrace : (fun y ↦ LinearMap.BilinMap.metricTrace
      (ContinuousLinearMap.toLinearMap₁₂ (g.variation t 1 y))) =
      fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (B y)) +
        a * (Module.finrank ℝ E : ℝ) := by
    funext y
    have heq : ContinuousLinearMap.toLinearMap₁₂ (g.variation t 1 y) =
        ContinuousLinearMap.toLinearMap₁₂ (B y) + a • innerₗ (TangentSpace I y) := by
      ext u v
      rw [g.variation_eq_neg_two_smul_ricciTensor_add_smul_metric a hflow, hRic]
      simp only [B, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, Pi.add_apply,
        Pi.smul_apply,
        add_apply, smul_apply, smul_eq_mul, LinearMap.BilinForm.add_apply,
        LinearMap.smul_apply, innerₗ_apply_apply, g.metric_apply, hg]
    rw [heq, map_add, map_smul, LinearMap.BilinMap.metricTrace_inner,
      TauCeti.finrank_tangentSpace, smul_eq_mul]
  rw [hTrace, I.laplaceBeltrami_add_const]
  exact laplaceBeltrami_metricTrace_neg_two_ricciTensor x

private theorem traceCLM_inverse_variation_ricci_of_ricciFlow_add_metric
    (a : ℝ) (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hr : g.metric t = (r t).toNondegenerateMetric)
    (hcov : (g.metric t).IsLeviCivitaConnection cov)
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * cov.ricciTensor y u v + a * g (t, y) u v) t)
    (x : M) :
    let A : (E →L[ℝ] ℝ) →L[ℝ] E := (g.metric t x).inverse
    let R : E →L[ℝ] E →L[ℝ] ℝ := ((leviCivitaConnection I M).ricciTensor x).toContinuousBilinearMap
    traceCLM ℝ E ((A ∘L (g.variation t 1 x : E →L[ℝ] E →L[ℝ] ℝ)) ∘L (A ∘L R)) =
      -2 * traceCLM ℝ E ((A ∘L R) ∘L (A ∘L R)) +
        a * (r t).scalarCurvature x := by
  intro A R
  let G : E →L[ℝ] E →L[ℝ] ℝ := g.metric t x
  let V : E →L[ℝ] E →L[ℝ] ℝ := g.variation t 1 x
  -- Fold the variation into `V`. The fibre `TangentSpace I x` reduces to `E`.
  change traceCLM ℝ E ((A ∘L V) ∘L (A ∘L R)) =
    -2 * traceCLM ℝ E ((A ∘L R) ∘L (A ∘L R)) + a * (r t).scalarCurvature x
  have hV : V = (-2 : ℝ) • R + a • G := by
    dsimp only [V]
    rw [g.variation_eq_neg_two_smul_ricciTensor_add_smul_metric a hflow, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply,
      g.ricciTensor_eq_ricciTensor_leviCivitaConnection_of_apply_eq_inner hcov hg]
    -- `R` and `G` are the fibre maps viewed on the model space `E`.
    rfl
  have hAG : A ∘L G = ContinuousLinearMap.id ℝ E :=
    ((g.metric t).isStrong.isInvertible x).inverse_comp_self
  have hScal : (r t).scalarCurvature x = traceCLM ℝ E (A ∘L R) := by
    rw [(r t).scalarCurvature_eq_trace_inverse_ricciTensor _ (hr ▸
      g.isLeviCivitaConnection_leviCivitaConnection_of_apply_eq_inner hg), ← hr]
    -- The trace and the inverse metric use the model-space versions of `A` and `R`.
    rfl
  rw [hV, hScal]
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hAG,
    ContinuousLinearMap.id_comp, map_add, map_smul, smul_eq_mul]

/-- Spatially constant metric forcing adds `-a Scal` to scalar curvature evolution.
Only the smooth Levi-Civita connection of the metric at `t` enters the equation. -/
theorem hasDerivAt_scalarCurvature_of_ricciFlow_add_metric
    (a : ℝ) (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hr : ∀ᶠ s in 𝓝 t, g.metric s = (r s).toNondegenerateMetric)
    (hcov : (g.metric t).IsLeviCivitaConnection cov)
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * cov.ricciTensor y u v + a * g (t, y) u v) t)
    (x : M) :
    HasDerivAt (fun s ↦ (r s).scalarCurvature x)
      (laplaceBeltrami I (r t).scalarCurvature x + 2 * traceCLM ℝ E
        (((g.metric t x).inverse ∘L (cov.ricciTensor x).toContinuousBilinearMap) ∘L
          ((g.metric t x).inverse ∘L (cov.ricciTensor x).toContinuousBilinearMap)) -
        a * (r t).scalarCurvature x) t := by
  have hd := g.hasDerivAt_scalarCurvature (c := id) (t := t) contMDiffAt_id hr hg x
  simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq] at hd
  simp_rw [g.divergenceBilinearTensor_variation_of_ricciFlow_add_metric a hcov hg hflow] at hd
  rw [divergence_rieszDual_divergenceBilinearTensor_neg_two_ricciTensor] at hd
  rw [g.laplaceBeltrami_metricTrace_variation_of_ricciFlow_add_metric a hcov hg hflow] at hd
  have hscal : (r t).scalarCurvature = (leviCivitaConnection I M).scalarCurvature :=
    funext ((r t).scalarCurvature_eq_scalarCurvature_leviCivitaConnection_of_apply_eq_inner
      fun y u v ↦ hr.self_of_nhds ▸ g.metric_apply_eq_inner_of_apply_eq_inner hg y u v)
  let A : (E →L[ℝ] ℝ) →L[ℝ] E := (g.metric t x).inverse
  let V : E →L[ℝ] E →L[ℝ] ℝ := g.variation t 1 x
  let R : E →L[ℝ] E →L[ℝ] ℝ := ((leviCivitaConnection I M).ricciTensor x).toContinuousBilinearMap
  let L := laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x
  have hTrace : traceCLM ℝ E ((A ∘L V) ∘L (A ∘L R)) =
      -2 * traceCLM ℝ E ((A ∘L R) ∘L (A ∘L R)) + a * (r t).scalarCurvature x :=
    g.traceCLM_inverse_variation_ricci_of_ricciFlow_add_metric a r hr.self_of_nhds hcov hg hflow x
  rw [g.ricciTensor_eq_ricciTensor_leviCivitaConnection_of_apply_eq_inner hcov hg]
  refine hd.congr_deriv ?_
  have hL : laplaceBeltrami I (r t).scalarCurvature x = L := congrArg (fun S ↦
    laplaceBeltrami I S x) hscal
  -- Fold the metric, variation, Ricci and Laplace terms into `A`, `V`, `R` and `L`.
  -- The fibre `TangentSpace I x` reduces to the model space `E` used in `hTrace`.
  change -L - -2 * L - traceCLM ℝ E ((A ∘L V) ∘L (A ∘L R)) =
    laplaceBeltrami I (r t).scalarCurvature x +
      2 * traceCLM ℝ E ((A ∘L R) ∘L (A ∘L R)) - a * (r t).scalarCurvature x
  linarith only [hTrace, hL]

/-- **Scalar curvature evolution under Ricci flow.** For a smooth family of native metrics
with metric velocity `-2 Ric` at `t`, the existing scalar curvature has derivative
`ΔR + 2 tr((Ric♯)²)`. The installed fibre inner product is the metric at `t`.
The following orthonormal-basis formula identifies the reaction trace with `|Ric|²`. -/
theorem hasDerivAt_scalarCurvature_of_ricciFlow
    (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hr : ∀ᶠ s in 𝓝 t, g.metric s = (r s).toNondegenerateMetric)
    (hcov : (g.metric t).IsLeviCivitaConnection cov)
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * cov.ricciTensor y u v) t)
    (x : M) :
    HasDerivAt (fun s ↦ (r s).scalarCurvature x)
      (laplaceBeltrami I (r t).scalarCurvature x + 2 * traceCLM ℝ E
        (((g.metric t x).inverse ∘L (cov.ricciTensor x).toContinuousBilinearMap) ∘L
          ((g.metric t x).inverse ∘L (cov.ricciTensor x).toContinuousBilinearMap))) t :=
  g.hasDerivAt_scalarCurvature_of_ricciFlow_add_metric 0 r hr hcov hg
    (g.hasDerivAt_add_zero_mul_metric_of_ricciFlow hflow) x |>.congr_deriv
      (by simp only [zero_mul, sub_zero])

/-- **Scalar curvature evolution in any orthonormal basis.** Under the Ricci-flow metric
equation at `t`, the derivative of the actual scalar curvature is `ΔR + 2|Ric|²`,
where `|Ric|² = ∑ i j, Ric(bᵢ,bⱼ)²` in any orthonormal basis of the metric at `t`. -/
theorem hasDerivAt_scalarCurvature_sum_of_ricciFlow
    (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hr : ∀ᶠ s in 𝓝 t, g.metric s = (r s).toNondegenerateMetric)
    (hcov : (g.metric t).IsLeviCivitaConnection cov)
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * cov.ricciTensor y u v) t)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    HasDerivAt (fun s ↦ (r s).scalarCurvature x)
      (laplaceBeltrami I (r t).scalarCurvature x +
        2 * ∑ i, ∑ j, (cov.ricciTensor x (b i) (b j)) ^ 2) t := by
  have hLC := g.isLeviCivitaConnection_of_apply_eq_inner hcov hg
  have hsq := ContinuousLinearMap.traceCLM_inverse_comp_self_eq_sum_sq (g.metric t x)
        (g.metric_apply_eq_inner_of_apply_eq_inner hg x)
    (cov.ricciTensor x).toContinuousBilinearMap
    (fun u v ↦ CovariantDerivative.IsMetricCompatible.ricciTensor_comm (cov := cov)
      hLC.isMetricCompatible hLC.torsion x u v) b
  have hd := g.hasDerivAt_scalarCurvature_of_ricciFlow r hr hcov hg hflow x
  refine hd.congr_deriv ?_
  exact congrArg (fun z ↦ laplaceBeltrami I (r t).scalarCurvature x + 2 * z) hsq

end FixedConnection

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily




namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)
  (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (hr : ∀ s, g.metric s = (r s).toNondegenerateMetric)

include hr

/-- The native Ricci-flow equation implies the scalar evolution formula with the canonical
Levi-Civita connections, without requiring a separate family of connections. -/
private theorem hasDerivAt_scalarCurvature_sum_leviCivitaConnection_of_ricciFlow
    {t : ℝ}
    (hflow : IsRicciFlowAt r t)
    (x : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    HasDerivAt (fun s ↦ (r s).scalarCurvature x)
      (laplaceBeltrami I (r t).scalarCurvature x +
        2 * ∑ i, ∑ j, ((leviCivitaConnection I M).ricciTensor x
          (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) j)) ^ 2) t := by
  let cov (s : ℝ) : CovariantDerivative I E (TangentSpace I : M → Type _) :=
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
    leviCivitaConnection I M
  have (s : ℝ) : ContMDiffCovariantDerivative (cov s) ∞ := by
    dsimp only [cov]
    infer_instance
  have hmetric (s : ℝ) (y : M) (u v : TangentSpace I y) : g (s, y) u v = (r s).inner y u v := by
    rw [← metric_apply, hr s, (r s).toNondegenerateMetric_apply]
  have hcov (s : ℝ) : (g.metric s).IsLeviCivitaConnection (cov s) := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
    exact g.isLeviCivitaConnection_leviCivitaConnection_of_apply_eq_inner (p := s)
      (fun y u v ↦ by rw [hmetric, (r s).inner_eq])
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  exact g.hasDerivAt_scalarCurvature_sum_of_ricciFlow r (.of_forall hr) (hcov t)
    (fun y u v ↦ by rw [hmetric, (r t).inner_eq])
    (fun y u v ↦ by simpa only [← metric_apply, hr, cov,
      (r t).ricciTensor_eq_ricciTensor_leviCivitaConnection rfl y,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using hflow.hasDerivAt y u v)
    x (stdOrthonormalBasis ℝ (TangentSpace I x))

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

namespace TauCeti.IsRicciFlowOn

open Filter Set TauCeti.Manifold
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- At an interior time of a smooth Ricci flow, scalar curvature evolves by its Laplacian
and twice the squared norm of the Ricci tensor. -/
theorem hasDerivAt_scalarCurvature_sum {s : Set ℝ} (hf : IsRicciFlowOn r s)
    {t : ℝ} (ht : t ∈ interior s) (x : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    HasDerivAt (fun q ↦ (r q).scalarCurvature x)
      (laplaceBeltrami I (r t).scalarCurvature x +
        2 * ∑ i, ∑ j, ((r t).ricciTensor x
          (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) j)) ^ 2) t := by
  obtain ⟨f, hfs, hmem, hnear⟩ := exists_contDiff_timeMap_of_mem_interior ht
  let r' : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) := r ∘ f
  have hrr : r' =ᶠ[𝓝 t] r := by
    filter_upwards [hnear] with q hq
    exact congrArg r hq
  have heq := hrr.eq_of_nhds
  obtain ⟨g, hg⟩ := ContMDiffNondegenerateMetricFamily.exists_metric_eq_toNondegenerateMetric r'
    (contMDiff_inner_comp_time r hf.isSmoothMetricFamilyOn.contMDiffOn hfs.contMDiff hmem)
  have hf' := (hf.isRicciFlowAt ht).congr_of_eventuallyEq hrr
  have hd := g.hasDerivAt_scalarCurvature_sum_leviCivitaConnection_of_ricciFlow
    r' hg hf' x
  rw [heq] at hd
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  simpa only [(r t).ricciTensor_eq_ricciTensor_leviCivitaConnection rfl x] using
    hd.congr_of_eventuallyEq (hrr.symm.mono fun q hq ↦ congrArg (fun g ↦ g.scalarCurvature x) hq)

/-- Scalar curvature satisfies its evolution equation at every interior time of a
Ricci flow on a closed interval. -/
theorem hasDerivAt_scalarCurvature_sum_of_mem_Ioo {a b t : ℝ}
    (hflow : IsRicciFlowOn r (Icc a b)) (ht : t ∈ Ioo a b) (x : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    HasDerivAt (fun q ↦ (r q).scalarCurvature x)
      (laplaceBeltrami I (r t).scalarCurvature x +
        2 * ∑ i, ∑ j, ((r t).ricciTensor x
          (stdOrthonormalBasis ℝ (TangentSpace I x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I x) j)) ^ 2) t :=
  hflow.hasDerivAt_scalarCurvature_sum (by simpa only [interior_Icc] using ht) x

end TauCeti.IsRicciFlowOn
