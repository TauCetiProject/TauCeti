/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.SecondDerivative
public import TauCeti.Geometry.RicciFlow.ConnectionVariation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Metric-lowered curvature variation in Ricci flow

The spatial derivative of the connection velocity for Ricci flow with a spatially constant metric
forcing, and the resulting variation of the metric-lowered Riemann tensor on fixed tangent inputs.

## References

* P. Topping, *Lectures on the Ricci Flow*, CUP (2006), Section 2.5.
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
-/

public noncomputable section

open Bundle FiberBundle CovariantDerivative
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)} {t : ℝ}
  [∀ s, CovariantDerivative.ContMDiffCovariantDerivative (cov s) ∞]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [∀ s, CovariantDerivative.ContMDiffCovariantDerivative (cov s) ∞] in
/-- The spatial derivative of the connection velocity for metric velocity `-2 Ric + a₀ g`,
with spatially constant `a₀`, is the corresponding combination of second Ricci derivatives. -/
theorem inner_hom_deriv_difference_of_ricciFlow_add_metric
    [CovariantDerivative.ContMDiffCovariantDerivative (cov t) ∞]
    (a₀ : ℝ)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * (cov t).ricciTensor y u v + a₀ * g (t, y) u v) t)
    (x : M) (a u v w : TangentSpace I x) :
    let H := (cov t).secondCovariantDerivativeRicciTensor x
    let C := fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t
    inner ℝ ((cov t).hom ((cov t).hom (cov t)) C x a u v) w =
      -H a v u w - H a u v w + H a w v u := by
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    g.isContMDiffRiemannianBundle_of_apply_eq_inner hg
  let B := fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap
  let C := fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t
  have hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B y)) :=
    (cov t).contMDiff_ricciTensor
  have hC := g.contMDiff_deriv_difference_of_isLeviCivitaConnection
    (c := id) (t := t) mdifferentiableAt_id hcov
  have hLC := g.isLeviCivitaConnection_of_apply_eq_inner hcov.self_of_nhds hg
  have hpair (y : M) (a b c : TangentSpace I y) :
      inner ℝ (C y a b) c = -(cov t).bilinear B y b a c -
        (cov t).bilinear B y a b c + (cov t).bilinear B y c a b := by
    rw [← hg]
    rw [g.apply_deriv_difference_eq_neg_derivRicciTensor_sub_add_of_ricciFlow_add_metric
      a₀ hcov hflow]
    simp only [B, bilinear_ricciTensor_apply]
    rw [hLC.isMetricCompatible.derivRicciTensor_comm hLC.torsion y b a]
  have hh := hLC.isMetricCompatible.inner_hom_hom_eq_neg_secondCovariantDerivative_bilinear_sub_add
    hB hC hpair x a u v w
  simp only [B, ← secondCovariantDerivativeRicciTensor_def] at hh
  rw [hLC.isMetricCompatible.secondCovariantDerivativeRicciTensor_tensor_slots_comm
    hLC.torsion x a w u v] at hh
  exact hh

/-- The variation of the metric-lowered curvature tensor on fixed tangent inputs for metric
velocity `-2 Ric + a₀ g`. The constant metric forcing contributes only to the moving metric. -/
theorem hasDerivAt_metric_apply_curvatureTensor_secondDerivatives_of_ricciFlow_add_metric
    (a₀ : ℝ)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * (cov t).ricciTensor y u v + a₀ * g (t, y) u v) t)
    (x : M) (u v w z : TangentSpace I x) :
    HasDerivAt (fun s ↦ g (s, x) ((cov s).curvatureTensor x u v w) z)
      (-2 * (cov t).ricciTensor x ((cov t).curvatureTensor x u v w) z -
        (cov t).secondCovariantDerivativeRicciTensor x u v w z -
        (cov t).secondCovariantDerivativeRicciTensor x u w v z +
        (cov t).secondCovariantDerivativeRicciTensor x u z v w +
        (cov t).secondCovariantDerivativeRicciTensor x v u w z +
        (cov t).secondCovariantDerivativeRicciTensor x v w u z -
        (cov t).secondCovariantDerivativeRicciTensor x v z u w +
        a₀ * inner ℝ ((cov t).curvatureTensor x u v w) z) t := by
  let B := fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap
  let C := fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t
  have hDu := g.inner_hom_deriv_difference_of_ricciFlow_add_metric a₀ hcov hg hflow x u w v z
  have hDv := g.inner_hom_deriv_difference_of_ricciFlow_add_metric a₀ hcov hg hflow x v w u z
  have hBR (a b : TangentSpace I x) : B x a b = (cov t).ricciTensor x a b :=
    LinearMap.toContinuousBilinearMap_apply _ a b
  have hR := g.hasDerivAt_curvatureTensor_of_isLeviCivitaConnection
    (c := id) (t := t) contMDiffAt_id hcov x u v w
  have hG : HasDerivAt (fun s ↦ g (s, x)) ((-2 : ℝ) • B x + a₀ • g (t, x)) t := by
    apply hasDerivAt_clm_apply₂.mpr
    intro a b
    refine (hflow x a b).congr_deriv ?_
    -- Scalar evaluation agrees for the model and the tangent-space operator norms.
    change -2 * (cov t).ricciTensor x a b + a₀ * g (t, x) a b =
      -2 * B x a b + a₀ * g (t, x) a b
    exact congrArg (fun q : ℝ ↦ -2 * q + a₀ * g (t, x) a b) (hBR a b).symm
  let G : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s ↦ g (s, x)
  let X : ℝ → E := fun s ↦ (cov s).curvatureTensor x u v w
  let dX : E := (cov t).hom ((cov t).hom (cov t)) C x u w v -
    (cov t).hom ((cov t).hom (cov t)) C x v w u
  have hX : HasDerivAt X dX t := hR
  let R : E →L[ℝ] E →L[ℝ] ℝ := B x
  let dG : E →L[ℝ] E →L[ℝ] ℝ := (-2 : ℝ) • R + a₀ • G t
  have hG' : HasDerivAt G dG t := hG
  have hdG (a b : E) : dG a b = -2 * R a b + a₀ * G t a b := by
    simp only [dG, add_apply, smul_apply, smul_eq_mul]
  let zE : E := z
  have hd := (hG'.clm_apply hX).clm_apply (hasDerivAt_const t zE)
  refine hd.congr_deriv ?_
  -- Normalize the fixed-space bilinear product before comparing the metric at `t`
  -- with the Riemannian fibre metric; their norm instances do not coincide syntactically.
  simp only [add_apply, map_zero, add_zero]
  rw [hdG]
  have hRX : R (X t) zE = (cov t).ricciTensor x (X t) z := hBR (X t) z
  rw [hRX]
  have hmetric : G t dX zE = @inner ℝ (TangentSpace I x) _ dX z := hg x dX z
  have hmetricR : G t (X t) zE = @inner ℝ (TangentSpace I x) _ (X t) z := hg x (X t) z
  rw [hmetric, hmetricR]
  dsimp only [X, dX]
  rw [inner_sub_left]
  linarith only [hDu, hDv]

/-- The actual metric-lowered curvature tensor under Ricci flow has the six second Ricci
derivatives of the connection-variation formula and the correction from the moving metric.
The four tangent inputs are fixed in time. -/
theorem hasDerivAt_metric_apply_curvatureTensor_secondCovariantDerivativeRicciTensor_of_ricciFlow
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (x : M) (u v w z : TangentSpace I x) :
    HasDerivAt (fun s ↦ g (s, x) ((cov s).curvatureTensor x u v w) z)
      (-2 * (cov t).ricciTensor x ((cov t).curvatureTensor x u v w) z -
        (cov t).secondCovariantDerivativeRicciTensor x u v w z -
        (cov t).secondCovariantDerivativeRicciTensor x u w v z +
        (cov t).secondCovariantDerivativeRicciTensor x u z v w +
        (cov t).secondCovariantDerivativeRicciTensor x v u w z +
        (cov t).secondCovariantDerivativeRicciTensor x v w u z -
        (cov t).secondCovariantDerivativeRicciTensor x v z u w) t := by
  simpa only [zero_mul, add_zero] using
    g.hasDerivAt_metric_apply_curvatureTensor_secondDerivatives_of_ricciFlow_add_metric
      0 hcov hg (g.hasDerivAt_add_zero_mul_metric_of_ricciFlow hflow) x u v w z

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
