/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Family

/-!
# The native Ricci-flow equation

`TauCeti.IsRicciFlowAt r t` is the metric equation `∂ₜr = -2 Ric(r)` at one time, with the
canonical Levi-Civita connection of that time slice. `TauCeti.IsRicciFlowOn r s` requires this
equation with derivatives within `s`, together with joint smoothness of the metric coefficients
on `s ×ˢ univ`. Both conditions depend only on the metric family restricted to `s`.

## References

* R. S. Hamilton, *Three-manifolds with positive Ricci curvature*, J. Differential Geom. 17
  (1982), 255–306.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- A family satisfies the Ricci-flow equation at `t` when its metric derivative is
minus twice the Ricci tensor of the canonical Levi-Civita connection of `r t`. -/
def IsRicciFlowAt (t : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    HasDerivAt (fun s ↦ (r s).inner x u v) (-2 * (r t).ricciTensor x u v) t

/-- The pointwise metric derivative criterion for the Ricci-flow equation. -/
theorem isRicciFlowAt_iff {t : ℝ} :
    IsRicciFlowAt r t ↔ ∀ (x : M) (u v : TangentSpace I x),
      HasDerivAt (fun s ↦ (r s).inner x u v) (-2 * (r t).ricciTensor x u v) t :=
  Iff.rfl

variable {r} in
/-- The metric derivative of a Ricci flow at a fixed time and tangent pair. -/
theorem IsRicciFlowAt.hasDerivAt {t : ℝ} (h : IsRicciFlowAt r t)
    (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ (r s).inner x u v) (-2 * (r t).ricciTensor x u v) t :=
  (isRicciFlowAt_iff r).mp h x u v

variable {r} in
/-- The metric evolves by the same Ricci equation in a nondegenerate representative
that agrees with the given family near the evaluation time. -/
theorem IsRicciFlowAt.hasDerivAt_nondegenerateMetricFamily {t : ℝ} (h : IsRicciFlowAt r t)
    {N : Manifold.ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ}
    (hN : ∀ᶠ q in 𝓝 t, N.metric q = (r q).toNondegenerateMetric)
    (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun q ↦ N (q, x) u v)
      (-2 * (N.metric t).leviCivitaConnection.ricciTensor x u v) t := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  have hRic := N.ricciTensor_eq_ricciTensor_leviCivitaConnection_of_apply_eq_inner
    (N.metric t).isLeviCivitaConnection_leviCivitaConnection
    (N.apply_eq_inner_of_metric_eq hN.self_of_nhds)
  rw [hRic, ← ContMDiffRiemannianMetric.ricciTensor_def]
  exact (h.hasDerivAt x u v).congr_of_eventuallyEq (hN.mono fun q hq ↦
    (N.apply_eq_inner_of_metric_eq hq x u v).trans ((r q).inner_eq x u v))

variable {r} in
/-- The Ricci-flow equation at a time is preserved by equality of metric families near that time. -/
theorem IsRicciFlowAt.congr_of_eventuallyEq {t : ℝ}
    {r' : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (h : IsRicciFlowAt r t) (hr : r' =ᶠ[𝓝 t] r) : IsRicciFlowAt r' t := by
  apply (isRicciFlowAt_iff r').2
  intro x u v
  rw [hr.eq_of_nhds]
  exact (h.hasDerivAt x u v).congr_of_eventuallyEq
    (hr.mono fun q hq ↦ congrArg (fun g ↦ g.inner x u v) hq)

/-- A smooth Ricci flow on a time set satisfies the metric equation with derivatives
within that set. -/
structure IsRicciFlowOn (s : Set ℝ) : Prop where
  /-- The metric coefficients are jointly smooth on the specified time domain. -/
  isSmoothMetricFamilyOn : IsSmoothMetricFamilyOn r s
  /-- The metric velocity within the time domain is minus twice the Ricci tensor. -/
  hasDerivWithinAt (t : ℝ) (ht : t ∈ s) (x : M) (u v : TangentSpace I x) :
    HasDerivWithinAt (fun q ↦ (r q).inner x u v) (-2 * (r t).ricciTensor x u v) s t

variable {r}

/-- At an interior time the within-set equation gives the ordinary time derivative. -/
theorem IsRicciFlowOn.isRicciFlowAt {s : Set ℝ} (h : IsRicciFlowOn r s)
    {t : ℝ} (ht : t ∈ interior s) :
    IsRicciFlowAt r t :=
  fun x u v ↦ (h.hasDerivWithinAt t (interior_subset ht) x u v).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)

/-- Restricting the time set preserves joint smoothness and the Ricci-flow equation. -/
theorem IsRicciFlowOn.mono {s u : Set ℝ} (h : IsRicciFlowOn r s) (hu : u ⊆ s) :
    IsRicciFlowOn r u :=
  ⟨h.isSmoothMetricFamilyOn.mono hu,
    fun t ht x v w ↦ (h.hasDerivWithinAt t (hu ht) x v w).mono hu⟩

/-- A representative agreeing with a Ricci flow on its time domain defines the same flow there. -/
theorem IsRicciFlowOn.congr {s : Set ℝ} {r' : ℝ → ContMDiffRiemannianMetric I ∞ E
    (TangentSpace I : M → Type _)} (h : IsRicciFlowOn r s) (heq : EqOn r' r s) :
    IsRicciFlowOn r' s := by
  refine ⟨h.isSmoothMetricFamilyOn.congr heq, ?_⟩
  intro t ht x u v
  rw [heq ht]
  exact (h.hasDerivWithinAt t ht x u v).congr_of_mem (fun q hq ↦ by rw [heq hq]) ht

end TauCeti
