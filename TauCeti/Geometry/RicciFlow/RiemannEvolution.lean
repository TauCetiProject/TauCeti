/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.RicciAction
public import TauCeti.Geometry.RicciFlow.Curvature.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Local

/-!
# Evolution of the lowered Riemann tensor

The curvature of a Ricci flow evolves by the negative rough Laplacian, Hamilton's quadratic
reaction, and four terms from the Ricci action on fixed tangent inputs. The formula uses the
slot convention `Rm(u,v,z,w) = ⟪R(u,v)w,z⟫`. A spatially constant metric forcing `a g`
adds the radial term `a Rm`.

## References

* P. Topping, *Lectures on the Ricci Flow*, Cambridge University Press (2006), §2.5.
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
-/

public noncomputable section

open Bundle CovariantDerivative TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

open CovariantDerivative.IsLeviCivitaConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)} {t : ℝ}
  [∀ s, ContMDiffCovariantDerivative (cov s) ∞]
  [RiemannianBundle (TangentSpace I : M → Type _)]

/-- Fixed-input evolution of the lowered Riemann tensor for metric velocity `-2 Ric + a g`.
The constant forcing adds `a Rm` to the negative rough Laplacian and quadratic reaction
with the four Ricci slot terms subtracted. -/
theorem hasDerivAt_metric_apply_curvatureTensor_of_ricciFlow_add_metric (a : ℝ)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * (cov t).ricciTensor y u v + a * g (t, y) u v) t)
    (x : M) (u v z w : TangentSpace I x) :
    let c := cov t
    let r := c.curvatureFourTensor x
    let A := FourTensor.ricciEndomorphism r
    HasDerivAt (fun s ↦ g (s, x) ((cov s).curvatureTensor x u v w) z)
      (-inner ℝ ((c.hom (c.hom (c.hom c))).roughLaplacian c c.curvatureTensorCLM x u v w) z +
        FourTensor.reactionTensor r ![u, v, z, w] -
        r.endomorphismSlotSum (LinearMap.toContinuousLinearMap A) ![u, v, z, w] +
        a * inner ℝ (c.curvatureTensor x u v w) z) t := by
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    g.isContMDiffRiemannianBundle_of_apply_eq_inner hg
  have hLC := g.isLeviCivitaConnection_of_apply_eq_inner hcov.self_of_nhds hg
  refine
    (g.hasDerivAt_metric_apply_curvatureTensor_secondDerivatives_of_ricciFlow_add_metric
      a hcov hg hflow x u v w z).congr_deriv ?_
  exact congrArg (fun b : ℝ ↦ b + a * inner ℝ ((cov t).curvatureTensor x u v w) z)
    (neg_two_mul_ricciTensor_curvatureTensor_sub_secondCovariantDerivativeRicciTensor_eq
      hLC x u v z w)

/-- The metric-lowered Riemann curvature of a Ricci flow evolves by the negative rough
Laplacian, Hamilton's quadratic reaction, and one Ricci correction for each fixed input. -/
theorem hasDerivAt_metric_apply_curvatureTensor_of_ricciFlow
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (x : M) (u v z w : TangentSpace I x) :
    let c := cov t
    let r := c.curvatureFourTensor x
    let A := FourTensor.ricciEndomorphism r
    HasDerivAt (fun s ↦ g (s, x) ((cov s).curvatureTensor x u v w) z)
      (-inner ℝ ((c.hom (c.hom (c.hom c))).roughLaplacian c c.curvatureTensorCLM x u v w) z +
        FourTensor.reactionTensor r ![u, v, z, w] -
        r.endomorphismSlotSum (LinearMap.toContinuousLinearMap A) ![u, v, z, w]) t := by
  simpa only [zero_mul, add_zero] using
    g.hasDerivAt_metric_apply_curvatureTensor_of_ricciFlow_add_metric
      0 hcov hg (g.hasDerivAt_add_zero_mul_metric_of_ricciFlow hflow) x u v z w

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

open Bundle CovariantDerivative Filter Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace TauCeti.IsRicciFlowOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- The evolution of the metric-lowered curvature tensor at an interior time of a
Ricci flow, evaluated on fixed tangent vectors. -/
theorem hasDerivAt_inner_curvatureTensor {s : Set ℝ} (hf : IsRicciFlowOn r s)
    {t : ℝ} (ht : t ∈ interior s) (x : M) (u v z w : TangentSpace I x) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    let c := leviCivitaConnection I M
    let R := c.curvatureFourTensor x
    let A := FourTensor.ricciEndomorphism R
    HasDerivAt (fun q ↦
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r q).toRiemannianMetric⟩
      (r q).inner x ((leviCivitaConnection I M).curvatureTensor x u v w) z)
      (-inner ℝ ((c.hom (c.hom (c.hom c))).roughLaplacian c c.curvatureTensorCLM x u v w) z +
        FourTensor.reactionTensor R ![u, v, z, w] -
        R.endomorphismSlotSum (LinearMap.toContinuousLinearMap A) ![u, v, z, w]) t := by
  obtain ⟨r', g, hrr, hg⟩ :=
    hf.isSmoothMetricFamilyOn.exists_nondegenerateMetricFamily_eventuallyEq ht
  let cov (q : ℝ) : CovariantDerivative I E (TangentSpace I : M → Type _) :=
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r' q).toRiemannianMetric⟩
    leviCivitaConnection I M
  have hcov (q : ℝ) : (g.metric q).IsLeviCivitaConnection (cov q) := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r' q).toRiemannianMetric⟩
    exact g.isLeviCivitaConnection_leviCivitaConnection_of_apply_eq_inner
      (g.apply_eq_inner_of_metric_eq (hg q))
  have (q : ℝ) : ContMDiffCovariantDerivative (cov q) ∞ := by
    dsimp only [cov]
    infer_instance
  have hmetric (q : ℝ) (y : M) (u v : TangentSpace I y) : g (q, y) u v = (r' q).inner y u v := by
    exact (g.apply_eq_inner_of_metric_eq (hg q) y u v).trans ((r' q).inner_eq y u v)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r' t).toRiemannianMetric⟩
  have hd := g.hasDerivAt_metric_apply_curvatureTensor_of_ricciFlow (.of_forall hcov)
    (fun y a b ↦ by rw [hmetric, (r' t).inner_eq])
    (fun y a b ↦ by simpa only [hmetric, cov,
      (r' t).ricciTensor_eq_ricciTensor_leviCivitaConnection rfl y] using
        ((hf.isRicciFlowAt ht).congr_of_eventuallyEq hrr).hasDerivAt y a b) x u v z w
  simp only [hmetric, cov] at hd
  let evaluate (q : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) : ℝ :=
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨q.toRiemannianMetric⟩
    q.inner x ((leviCivitaConnection I M).curvatureTensor x u v w) z
  let speed (q : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) : ℝ :=
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨q.toRiemannianMetric⟩
    let c := leviCivitaConnection I M
    let R := c.curvatureFourTensor x
    let A := FourTensor.ricciEndomorphism R
    (-inner ℝ ((c.hom (c.hom (c.hom c))).roughLaplacian c c.curvatureTensorCLM x u v w) z) +
      FourTensor.reactionTensor R ![u, v, z, w] -
      R.endomorphismSlotSum (LinearMap.toContinuousLinearMap A) ![u, v, z, w]
  -- Separate the curvature evaluation and its speed from the choice of the extended metric.
  change HasDerivAt (fun q ↦ evaluate (r' q)) (speed (r' t)) t at hd
  change HasDerivAt (fun q ↦ evaluate (r q)) (speed (r t)) t
  rw [← hrr.eq_of_nhds]
  exact hd.congr_of_eventuallyEq (hrr.symm.mono fun _ hq ↦ congrArg evaluate hq)

end TauCeti.IsRicciFlowOn
