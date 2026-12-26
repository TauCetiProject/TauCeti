/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousMultilinearMap.Variation
public import TauCeti.Geometry.RicciFlow.ConnectionVariation

/-!
# Variation of covariant tensors under Ricci flow

The time derivative of the induced connection acts on each covariant input by
the negative of the connection velocity. For Ricci flow this velocity is the
metric dual of the corresponding combination of covariant Ricci derivatives.
A spatially constant metric forcing leaves the connection velocity unchanged.

## References

* P. Topping, *Lectures on the Ricci Flow*, §2.5.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle FiberBundle Filter Function CovariantDerivative
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)} {t : ℝ}
  [CovariantDerivative.ContMDiffCovariantDerivative (cov t) ∞]

/-- The covector appearing in the Ricci-flow connection variation, formed by
permuting the slots of the covariant Ricci derivative. -/
def _root_.CovariantDerivative.ricciConnectionCovector
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    (x : M) (u v : TangentSpace I x) : TangentSpace I x →L[ℝ] ℝ :=
  let R : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := D.derivRicciTensor x
  let u' : E := u
  let v' : E := v
  (R u').flip v' + (R v').flip u' - R v' u'

/-- Evaluation of the Ricci-flow connection covector gives the three Ricci
derivatives with the connection's input slots in their prescribed order. -/
theorem _root_.CovariantDerivative.ricciConnectionCovector_apply
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    (x : M) (u v w : TangentSpace I x) :
    D.ricciConnectionCovector x u v w = D.derivRicciTensor x u w v +
      D.derivRicciTensor x v w u - D.derivRicciTensor x v u w := by
  rfl

/-- The connection velocity under the Ricci equation with spatially constant
metric forcing is the negative of the sharp of the three-derivative Ricci covector. -/
theorem deriv_difference_eq_neg_sharp_of_ricciFlow_add_metric (a : ℝ)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * (cov t).ricciTensor y u v + a * g (t, y) u v) t)
    (x : M) (u v : TangentSpace I x) :
    deriv (fun s ↦ (cov s).difference (cov t) x) t u v =
      -(g.metric t).sharp x ((cov t).ricciConnectionCovector x u v) := by
  rw [← map_neg, (g.metric t).eq_sharp_iff]
  intro w
  rw [ContMDiffNondegenerateMetric.toContMDiffSection_apply, g.metric_apply,
    g.apply_deriv_difference_eq_neg_derivRicciTensor_sub_add_of_ricciFlow_add_metric a hcov hflow]
  simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
    CovariantDerivative.ricciConnectionCovector_apply]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {A : ℝ → Π y : M, ContinuousMultilinearMap ℝ (fun _ : ι ↦ TangentSpace I y) G}
  {x : M}

/-- Along Ricci flow, the time derivative of the covariant derivative of a moving
tensor is the covariant derivative of its velocity plus one sharp Ricci covector
in each slot. Spatially constant metric forcing leaves this commutator unchanged. -/
theorem hasDerivAt_covariantDerivative_continuousMultilinearMap_of_ricciFlow_add_metric
    (a : ℝ)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric s).IsLeviCivitaConnection (cov s))
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v)
        (-2 * (cov t).ricciTensor y u v + a * g (t, y) u v) t)
    (hA : ContMDiffAt (𝓘(ℝ).prod I)
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) G)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : ι ↦ E) G)
        (E := fun y : M ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ TangentSpace I y)
          (Bundle.Trivial M G y)) q.2 (A q.1 q.2)) (t, x))
    (v : TangentSpace I x) (u : ι → TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).continuousMultilinearMap ι (CovariantDerivative.trivial G)
      (A s) x v u)
      ((cov t).continuousMultilinearMap ι (CovariantDerivative.trivial G)
        (fun y ↦ deriv (fun s ↦ A s y) t) x v u +
        ∑ i, A t x (update u i ((g.metric t).sharp x
          ((cov t).ricciConnectionCovector x (u i) v)))) t := by
  have hd := hasDerivAt_covariantDerivative_continuousMultilinearMap_of_hasDerivAt_difference hA
    (C := fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t)
    (g.hasDerivAt_difference_of_isLeviCivitaConnection (c := id) mdifferentiableAt_id hcov x) v u
  refine hd.congr_deriv ?_
  have hneg (i : ι) (w : TangentSpace I x) : A t x (update u i (-w)) = -A t x (update u i w) := by
    rw [← neg_one_smul ℝ w, ContinuousMultilinearMap.map_update_smul, neg_one_smul]
  simp only [g.deriv_difference_eq_neg_sharp_of_ricciFlow_add_metric a hcov hflow,
    hneg, Finset.sum_neg_distrib, sub_neg_eq_add]

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
