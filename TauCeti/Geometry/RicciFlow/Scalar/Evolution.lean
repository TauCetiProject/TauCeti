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
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family
import TauCeti.Geometry.RicciFlow.ConnectionVariation

/-!
# Scalar curvature evolution under Ricci flow

For a smooth family of nondegenerate metrics which are positive, let `∇ˢ` be native smooth
Levi-Civita connections and suppose the metric velocity at `t` is `-2 Ric`. This file derives

`∂ₜ R = ΔR + 2|Ric|²`

for the existing `Bundle.ContMDiffRiemannianMetric.scalarCurvature` and native scalar
Laplace–Beltrami operator. The reaction is first expressed intrinsically as the trace of the
square of Ricci with one index raised, then as a coefficient-square sum in any orthonormal basis.

The proof specializes the first variation of scalar curvature
`∂ₜ R = div (div h) - Δ (tr_g h) - ⟨h, Ric⟩`
(`TauCeti.Manifold.ContMDiffNondegenerateMetricFamily.hasDerivAt_scalarCurvature`) to `h = -2 Ric`.
By contracted Bianchi `div (div h) = -ΔR`, and `-Δ (tr_g h) = 2ΔR`; the pairing with Ricci supplies
the quadratic reaction. The Ricci-flow equation is needed at `t` for all spatial points.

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
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)} {t : ℝ}
  [∀ s, CovariantDerivative.ContMDiffCovariantDerivative (cov s) ∞]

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

omit [∀ s, CovariantDerivative.ContMDiffCovariantDerivative (cov s) ∞] in
/-- The first metric variation is `-2 Ric` when the metric evaluations satisfy Ricci flow at the
time under consideration. -/
private theorem variation_eq_neg_two_smul_ricciTensor_leviCivitaConnection
    [CovariantDerivative.ContMDiffCovariantDerivative (cov t) ∞]
    (hcov : (g.metric t).IsLeviCivitaConnection (cov t))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t) :
    g.variation t 1 = (-2 : ℝ) • fun y ↦
      ((leviCivitaConnection I M).ricciTensor y).toContinuousBilinearMap := by
  have hRic : (cov t).ricciTensor = (leviCivitaConnection I M).ricciTensor :=
    funext (hcov.ricciTensor_eq_ricciTensor_leviCivitaConnection
      (g.metric_apply_eq_inner_of_apply_eq_inner hg))
  rw [g.variation_eq_neg_two_smul_ricciTensor hflow, hRic]

/-- **Scalar curvature evolution under Ricci flow.** For a smooth family of native metrics
with metric velocity `-2 Ric` at `t`, the existing scalar curvature has derivative
`ΔR + 2 tr((Ric♯)²)`. The installed fibre inner product is the metric at `t`.
The following orthonormal-basis formula identifies the reaction trace with `|Ric|²`. -/
theorem hasDerivAt_scalarCurvature_of_ricciFlow
    (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hr : ∀ s, g.metric s = (r s).toNondegenerateMetric)
    (hcov : ∀ s, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (x : M) :
    HasDerivAt (fun s ↦ (r s).scalarCurvature x)
      (laplaceBeltrami I (r t).scalarCurvature x + 2 * traceCLM ℝ E
        (((g.metric t x).inverse ∘L ((cov t).ricciTensor x).toContinuousBilinearMap) ∘L
          ((g.metric t x).inverse ∘L ((cov t).ricciTensor x).toContinuousBilinearMap))) t := by
  have hd := g.hasDerivAt_scalarCurvature (c := id) (t := t) contMDiffAt_id (.of_forall hr) hg x
  simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq,
    g.variation_eq_neg_two_smul_ricciTensor_leviCivitaConnection (hcov t) hg hflow] at hd
  rw [divergence_rieszDual_divergenceBilinearTensor_neg_two_ricciTensor,
    laplaceBeltrami_metricTrace_neg_two_ricciTensor] at hd
  have hscal : (r t).scalarCurvature = (leviCivitaConnection I M).scalarCurvature :=
    funext ((r t).scalarCurvature_eq_scalarCurvature_leviCivitaConnection_of_apply_eq_inner
      fun y u v ↦ hr t ▸ g.metric_apply_eq_inner_of_apply_eq_inner hg y u v)
  -- The inverse metric and the Ricci tensor, read on the model space.
  let A : (E →L[ℝ] ℝ) →L[ℝ] E := (g.metric t x).inverse
  let Ric : E →L[ℝ] E →L[ℝ] ℝ :=
    ((leviCivitaConnection I M).ricciTensor x).toContinuousBilinearMap
  have htr : traceCLM ℝ E ((A ∘L ((-2 : ℝ) • Ric)) ∘L (A ∘L Ric)) =
      -2 * traceCLM ℝ E ((A ∘L Ric) ∘L (A ∘L Ric)) := by
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, map_smul, smul_eq_mul]
  rw [(hcov t).ricciTensor_eq_ricciTensor_leviCivitaConnection
    (g.metric_apply_eq_inner_of_apply_eq_inner hg) x, hscal]
  have harith (L T : ℝ) : -L - -2 * L - -2 * T = L + 2 * T := by ring
  exact hd.congr_deriv ((congrArg (_ - ·) htr).trans (harith _ _))

/-- **Scalar curvature evolution in any orthonormal basis.** Under the Ricci-flow metric
equation at `t`, the derivative of the actual scalar curvature is `ΔR + 2|Ric|²`,
where `|Ric|² = ∑ i j, Ric(bᵢ,bⱼ)²` in any orthonormal basis of the metric at `t`. -/
theorem hasDerivAt_scalarCurvature_sum_of_ricciFlow
    (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hr : ∀ s, g.metric s = (r s).toNondegenerateMetric)
    (hcov : ∀ s, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    HasDerivAt (fun s ↦ (r s).scalarCurvature x)
      (laplaceBeltrami I (r t).scalarCurvature x +
        2 * ∑ i, ∑ j, ((cov t).ricciTensor x (b i) (b j)) ^ 2) t := by
  have hLC := g.isLeviCivitaConnection_of_apply_eq_inner (hcov t) hg
  have hsq := ContinuousLinearMap.traceCLM_inverse_comp_self_eq_sum_sq (g.metric t x)
        (g.metric_apply_eq_inner_of_apply_eq_inner hg x)
    ((cov t).ricciTensor x).toContinuousBilinearMap
    (fun u v ↦ CovariantDerivative.IsMetricCompatible.ricciTensor_comm (cov := cov t)
      hLC.isMetricCompatible hLC.torsion x u v) b
  have hd := g.hasDerivAt_scalarCurvature_of_ricciFlow r hr hcov hg hflow x
  refine hd.congr_deriv ?_
  exact congrArg (fun z ↦ laplaceBeltrami I (r t).scalarCurvature x + 2 * z) hsq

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
  exact g.hasDerivAt_scalarCurvature_sum_of_ricciFlow r hr hcov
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
