/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Variation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Family
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.ScalarVariation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Variation
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Trace
import TauCeti.Geometry.RicciFlow.ConnectionVariation
import TauCeti.Analysis.InnerProductSpace.Trace.Inverse
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Laplacian evolution under Ricci flow

Contracted Bianchi makes the metric trace of the connection variation vanish
(`sum_deriv_difference_eq_zero_of_ricciFlow`).
The Laplacian derivative is then the Laplacian of the function's time derivative
plus twice the Ricci–Hessian contraction.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 9.33.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Riemannian.Tensor
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)} {t : ℝ}
  [∀ s, CovariantDerivative.ContMDiffCovariantDerivative (cov s) ∞]
  (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
  (hflow : ∀ (y : M) (u v : TangentSpace I y),
    HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)

section InstalledMetric

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)

include hcov hg hflow in
/-- Under the Ricci-flow equation, the metric trace of the Levi-Civita connection
variation vanishes. -/
theorem metricTrace_deriv_difference_eq_zero_of_ricciFlow (x : M) :
    LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂
      (deriv (fun s ↦ (cov s).difference (cov t) x) t :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)) = 0 := by
  have htrace := g.metricTrace_deriv_difference_eq_rieszDual_divergenceBilinearTensor_sub_mgradient
    (c := id) (t := t) mdifferentiableAt_id hcov hg x
  have hvariation : g.variation t 1 = (-2 : ℝ) • fun y ↦
      ((cov t).ricciTensor y).toContinuousBilinearMap :=
    g.variation_eq_neg_two_smul_ricciTensor hflow
  simp only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply, hvariation] at htrace
  let hLC := g.isLeviCivitaConnection_of_apply_eq_inner hcov.self_of_nhds hg
  have hbianchi :=
    hLC.isMetricCompatible.two_smul_divergenceBilinearTensor_ricciTensor_eq_mvfderiv_scalarCurvature
      hLC.torsion x
  have hscalar : (fun y : M ↦ LinearMap.BilinMap.metricTrace
      (ContinuousLinearMap.toLinearMap₁₂
        (((-2 : ℝ) • fun z ↦ ((cov t).ricciTensor z).toContinuousBilinearMap) y))) =
      (-2 : ℝ) • (cov t).scalarCurvature := by
    funext y
    simp only [Pi.smul_apply, map_smul,
      LinearMap.BilinForm.toLinearMap₁₂_toContinuousBilinearMap, smul_eq_mul,
      CovariantDerivative.scalarCurvature_apply]
  rw [hscalar, divergenceBilinearTensor_const_smul] at htrace
  -- The two covectors are both the negative differential of scalar curvature.
  refine htrace.trans ?_
  have hdiv : (-2 : ℝ) • (cov t).divergenceBilinearTensor
      (fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap) x =
      -mvfderiv I (cov t).scalarCurvature x := by
    rw [← hbianchi]
    exact neg_smul (2 : ℝ) ((cov t).divergenceBilinearTensor
      (fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap) x)
  have hhalf : (2 : ℝ)⁻¹ * -2 = -1 := by norm_num
  rw [hdiv, smul_smul, hhalf, neg_one_smul, mgradient_def, mvfderiv_neg, sub_self]

include hcov hg hflow in
/-- Under the Ricci-flow equation, the diagonal sum of the Levi-Civita connection variation
vanishes in every orthonormal basis. -/
theorem sum_deriv_difference_eq_zero_of_ricciFlow
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, deriv (fun s ↦ (cov s).difference (cov t) x) t (b i) (b i) = 0 := by
  simpa only [LinearMap.BilinMap.metricTrace_eq_sum _ b,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using
    g.metricTrace_deriv_difference_eq_zero_of_ricciFlow hcov hflow hg x

include hg in
private theorem trace_inverse_ricci_inverse_hessian_eq_sum
    (hcovAt : (g.metric t).IsLeviCivitaConnection (cov t)) (a : M → ℝ)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let A : (E →L[ℝ] ℝ) →L[ℝ] E := (g.metric t x).inverse
    traceCLM ℝ E (A ∘L (((cov t).ricciTensor x).toContinuousBilinearMap ∘L
      (A ∘L I.hessianForm a x))) =
      ∑ i, ∑ j, (cov t).ricciTensor x (b i) (b j) * hessian I a x (b i) (b j) := by
  let G : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := g.metric t x
  let R : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    ((cov t).ricciTensor x).toContinuousBilinearMap
  let hLC := g.isLeviCivitaConnection_of_apply_eq_inner hcovAt hg
  have hsym (u v : TangentSpace I x) : R u v = R v u := by
    simpa only [R, LinearMap.toContinuousBilinearMap_apply] using
      CovariantDerivative.IsMetricCompatible.ricciTensor_comm (cov := cov t)
        hLC.isMetricCompatible hLC.torsion x u v
  -- The tangent fibre and the model space have the same underlying vector space.
  change traceCLM ℝ (TangentSpace I x) (G.inverse ∘L (R ∘L (G.inverse ∘L I.hessianForm a x))) = _
  simpa only [R, LinearMap.toContinuousBilinearMap_apply, I.hessianForm_apply] using
    G.traceCLM_inverse_comp_comp_inverse_comp_eq_sum_mul
      (g.metric_apply_eq_inner_of_apply_eq_inner hg x) R hsym (I.hessianForm a x) b

include hcov hg hflow in
private theorem trace_inverse_hessian_variation_eq_laplaceBeltrami
    (a : M → ℝ) (x : M) (da : E →L[ℝ] ℝ) (K : E →L[ℝ] E →L[ℝ] ℝ)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hK : ∀ u v : E, K u v = hessian I a x u v -
      da (deriv (fun s ↦ (cov s).difference (cov t) x) t v u)) :
    traceCLM ℝ E ((g.metric t x).inverse ∘L K) = laplaceBeltrami I a x := by
  let G : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := g.metric t x
  let K₀ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := K
  let C : E →L[ℝ] E →L[ℝ] E := deriv (fun s ↦ (cov s).difference (cov t) x) t
  have hG (u v : TangentSpace I x) : G u v = inner ℝ u v :=
    g.metric_apply_eq_inner_of_apply_eq_inner hg x u v
  -- The tangent fibre and model space have the same underlying vector space.
  change traceCLM ℝ (TangentSpace I x) (G.inverse ∘L K₀) = _
  rw [G.traceCLM_inverse_comp_eq_metricTrace hG, LinearMap.BilinMap.metricTrace_eq_sum _ b,
    laplaceBeltrami_eq_sum_hessian I a x b]
  simp only [ContinuousLinearMap.toBilinForm_apply]
  have heq : (∑ i, K₀ (b i) (b i)) =
      ∑ i, (hessian I a x (b i) (b i) - da (C (b i) (b i))) :=
    Finset.sum_congr rfl fun i _ ↦ hK (b i) (b i)
  rw [heq, Finset.sum_sub_distrib, ← map_sum da]
  have hz : (∑ i, C (b i) (b i) : E) = 0 :=
    g.sum_deriv_difference_eq_zero_of_ricciFlow hcov hflow hg x b
  rw [hz, map_zero, sub_zero]

end InstalledMetric

omit [T2Space M] [∀ s, CovariantDerivative.ContMDiffCovariantDerivative (cov s) ∞] in
private theorem hasDerivAt_hessianForm_apply
    (hcovNear : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hr : ∀ᶠ s in 𝓝 t, g.metric s = (r s).toNondegenerateMetric)
    {f : ℝ → M → ℝ} (x : M)
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) (t, x)) (u v : E) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    HasDerivAt
      (fun s ↦
        let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
        I.hessianForm (f s) x u v)
      (hessian I (fun y ↦ deriv (fun s ↦ f s y) t) x u v -
        mvfderiv I (f t) x (deriv (fun s ↦ (cov s).difference (cov t) x) t v u)) t := by
  refine (hasDerivAt_hessian_apply_of_hasDerivAt_difference (g := r)
    (C := fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t)
    ((hr.and hcovNear).mono fun s hs ↦ hs.1 ▸ hs.2)
    (g.hasDerivAt_difference_of_isLeviCivitaConnection (c := id) (t := t)
      mdifferentiableAt_id hcovNear x) hf u v).congr_of_eventuallyEq
    (.of_forall fun s ↦ ?_)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
  exact I.hessianForm_apply (f s) x u v

/-- Under the Ricci-flow equation at `t`, the derivative of the moving Laplacian is
`Δ(∂ₜ f) + 2 ⟨Ric, Hess f⟩`. The contraction is expressed in any orthonormal basis
for the metric at `t`. -/
theorem hasDerivAt_laplaceBeltrami_of_ricciFlow
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hr : ∀ᶠ s in 𝓝 t, g.metric s = (r s).toNondegenerateMetric)
    {f : ℝ → M → ℝ} (x : M)
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) (t, x))
    {ι : Type*} [Fintype ι]
    (b : let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
         OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    HasDerivAt
      (fun s ↦
        let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
        laplaceBeltrami I (f s) x)
      (laplaceBeltrami I (fun y ↦ deriv (fun s ↦ f s y) t) x +
        2 * ∑ i, ∑ j, (cov t).ricciTensor x (b i) (b j) *
          hessian I (f t) x (b i) (b j)) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  have hg := g.apply_eq_inner_of_metric_eq hr.self_of_nhds
  -- Differentiate the inverse-metric trace, cancel the Bianchi trace term, and evaluate
  -- the remaining Ricci–Hessian contraction.
  let B (s : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
    I.hessianForm (f s) x
  let a (y : M) := deriv (fun s ↦ f s y) t
  let C (y : M) : E →L[ℝ] E →L[ℝ] E := deriv (fun s ↦ (cov s).difference (cov t) y) t
  let da : E →L[ℝ] ℝ := mvfderiv I (f t) x
  let A : E →L[ℝ] E →L[ℝ] ℝ := I.hessianForm a x
  let P := (ContinuousLinearMap.compL ℝ E E ℝ da).comp (C x)
  let K : E →L[ℝ] E →L[ℝ] ℝ := A - P.flip
  have hK (u v : E) : K u v = hessian I a x u v - da (C x v u) := by
    simp only [K, sub_apply, P, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply]
    exact congrArg (· - da (C x v u)) (I.hessianForm_apply a x u v)
  have hB (u v : E) : HasDerivAt (fun s ↦ B s u v) (K u v) t := by
    rw [hK]
    exact g.hasDerivAt_hessianForm_apply hcov r hr x hf u v
  let RicForm : LinearMap.BilinForm ℝ E := (cov t).ricciTensor x
  let R : E →L[ℝ] E →L[ℝ] ℝ := RicForm.toContinuousBilinearMap
  let G₀ (s : ℝ) : E →L[ℝ] E →L[ℝ] ℝ := g.metric s x
  have hd := ContMDiffNondegenerateMetric.hasDerivAt_trace_inverse_comp
    (fun u v ↦ g.hasDerivAt_metric_apply_apply_of_ricciFlow x u v (hflow x u v)) hB
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (hr.mono fun s hs ↦ ?_)
  swap
  · calc
      _ = traceCLM ℝ E (((r s).toNondegenerateMetric x).inverse ∘L B s) :=
        (r s).laplaceBeltrami_eq_traceCLM_inverse_comp_hessianForm (f s) x
      _ = _ := by congr 2; rw [hs]
  have htrace := g.trace_inverse_hessian_variation_eq_laplaceBeltrami
    hcov hflow hg a x da K b hK
  rw [htrace]
  have hreac :=
    g.trace_inverse_ricci_inverse_hessian_eq_sum hg (hcovAt := hcov.self_of_nhds) (f t) x b
  let B₀ : E →L[ℝ] E →L[ℝ] ℝ := I.hessianForm (f t) x
  -- The two occurrences of the Hessian at `t` use the same fibre metric.
  change laplaceBeltrami I a x - traceCLM ℝ E ((G₀ t).inverse ∘L
    (((-2 : ℝ) • R) ∘L (G₀ t).inverse) ∘L B₀) = _
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    map_smul, smul_eq_mul]
  simp only [ContinuousLinearMap.comp_assoc]
  -- Express the contraction in the same model-space maps used in the derivative formula.
  change traceCLM ℝ E ((G₀ t).inverse ∘L (R ∘L ((G₀ t).inverse ∘L B₀))) = _ at hreac
  rw [hreac]
  ring

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
