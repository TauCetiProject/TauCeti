/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.VectorField.HyperbolicZero
import TauCeti.Dynamics.Flow.Stable.Trapping
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Flow
import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Graph
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Embedded stable and unstable sets of gradient-like flows

At a hyperbolic zero of a complete vector field with a strict Lyapunov function, the
global stable and unstable sets are embedded submanifolds, of the dimensions of the
corresponding spectral subspaces. The result applies to finite differentiability, including
`C¹`, without a linear normal form for the vector field.

The local graph theorem describes only trajectories confined to a chart ball. To recover
the germ of the full stable set, we first exclude other rest points in the ball by convergence
of confined trajectories. Lyapunov trapping then gives confinement of every nearby point of
the stable set. We straighten the graph using `ContinuousLinearMap.exists_projectionGraphChart_ball`
and transport the resulting slice along the flow. This is the manifold counterpart of the
chart argument in `TauCeti.Analysis.Calculus.Morse.MetricGradient.GlobalChart`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, §2.1, on stable and unstable
  manifolds of a critical point.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff Manifold NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace TauCeti

variable [FiniteDimensional ℝ E] [I.Boundaryless] {n : ℕ} [IsManifold I n M] {x : M}

variable [T2Space M] [IsManifold I 1 M] {V : (p : M) → TangentSpace I p}
  {hv : ContMDiff I I.tangent 1 (fun p ↦ (⟨p, V p⟩ : TangentBundle I M))}
  {hc : IsCompleteVectorField V}

-- Use the same argument for the positive and negative half-lines. The graph theorem
-- quantifies over integral curves, while trapping concerns the given global flow.
private theorem embedded_of_confined {S : Set ℝ} {l : Filter ℝ} [l.NeBot]
    (hs : IsPreconnected S) (h0 : 0 ∈ S) (hl : S ∈ l)
    {W : Set M} (hW : ∀ p, p ∈ W ↔ Tendsto (fun t ↦ globalFlow V hv hc t p) l (𝓝 x))
    (htrap : ∀ B ∈ 𝓝 x, IsCompact (frontier B) →
      (∀ p ∈ frontier B, ¬ ∀ t, globalFlow V hv hc t p = p) →
      ∀ᶠ p in 𝓝 x, p ∈ closure W → MapsTo (fun t ↦ globalFlow V hv hc t p) S B)
    {Q : E →L[ℝ] E} (hQ : IsIdempotentElem Q) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {g : E → E} (hgd : HasFDerivAt g (0 : E →L[ℝ] E) 0)
    (hgn : ∀ z ∈ closedBall (0 : E) ρ, ContDiffAt ℝ n g z) (hQg : ∀ z, Q (g z) = 0)
    (hrt : closedBall (extChartAt I x x) r ⊆ (extChartAt I x).target)
    (hbound : ∀ z ∈ range Q ∩ closedBall 0 ρ, ‖z + g z‖ ≤ r)
    (hset : {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ V S ∧ γ 0 = p ∧
        MapsTo γ S ((extChartAt I x).symm '' closedBall (extChartAt I x x) r)) ∧
        ‖Q (extChartAt I x p - extChartAt I x x)‖ ≤ ρ} =
      (fun z ↦ (extChartAt I x).symm (extChartAt I x x + (z + g z))) ''
        (range Q ∩ closedBall 0 ρ))
    (htend : ∀ γ : ℝ → M, IsMIntegralCurveOn γ V S →
      MapsTo γ S ((extChartAt I x).symm '' closedBall (extChartAt I x x) r) →
      Tendsto γ l (𝓝 x)) :
    IsEmbeddedSubmanifoldAt I n (Module.finrank ℝ Q.range) W x := by
  let B := (extChartAt I x).symm '' closedBall (extChartAt I x x) r
  have hB : B ∈ 𝓝 x := extChartAt_symm_image_closedBall_mem_nhds hr
  have hBc : IsCompact B := isCompact_extChartAt_symm_image_closedBall hrt
  have horb (p : M) := (isMIntegralCurve_globalFlow hv hc p).isMIntegralCurveOn S
  have hrest (p : M) (hp : p ∈ frontier B) (hfix : ∀ t, globalFlow V hv hc t p = p) : False := by
    have hpB := hBc.isClosed.frontier_subset hp
    have hlim := htend _ (horb p) (fun t _ ↦ (hfix t).symm ▸ hpB)
    have hpx : p = x := tendsto_nhds_unique (tendsto_const_nhds.congr
      (fun t ↦ (hfix t).symm)) hlim
    exact hp.2 (hpx.symm ▸ mem_interior_iff_mem_nhds.2 hB)
  have hconf := htrap B hB (hBc.of_isClosed_subset isClosed_frontier
    hBc.isClosed.frontier_subset) hrest
  have hsmall : ∀ᶠ p in 𝓝 x, ‖Q (extChartAt I x p - extChartAt I x x)‖ ≤ ρ := by
    have hc' : ContinuousAt (fun p ↦ ‖Q (extChartAt I x p - extChartAt I x x)‖) x :=
      (Q.continuous.continuousAt.comp (x := x)
        ((continuousAt_extChartAt (I := I) x).sub continuousAt_const)).norm
    exact (hc'.eventually_lt continuousAt_const (by simpa using hρ)).mono fun _ h ↦ h.le
  apply (isEmbeddedSubmanifoldAt_image_extChartAt_symm_graph hQ hρ hgd
    (fun z hz ↦ hgn z (ball_subset_closedBall hz.2)) (fun z _ ↦ hQg z)
    (fun z hz ↦ hrt (add_mem_closedBall_iff_norm.2 (hbound z hz)))).congr
  rw [← hset]
  filter_upwards [hconf, hsmall] with p hp hsmall'
  rw [and_iff_left hsmall']
  constructor
  · rintro ⟨γ, hγ, rfl, hγB⟩
    exact (hW _).2 ((htend γ hγ hγB).congr'
      (eventually_of_mem hl fun _ ht ↦ eqOn_globalFlow_of_isMIntegralCurveOn hv hc hγ hs h0 ht))
  · exact fun hw ↦ ⟨_, horb p, Flow.map_zero_apply _ _, hp (subset_closure hw)⟩

end TauCeti

namespace ContinuousLinearMap

open TauCeti

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I 1 M]
  (A P : E →L[ℝ] E) {V : (x : M) → TangentSpace I x} {x : M} {n : ℕ} [IsManifold I n M]
  {K α : ℝ≥0}
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ z : E,
    ‖NormedSpace.exp (t • A) (P z)‖ ≤ K * Real.exp (-α * t) * ‖z‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ z : E,
    ‖NormedSpace.exp (t • A) (z - P z)‖ ≤ K * Real.exp (α * t) * ‖z‖)
  (hα : 0 < α) (hP : IsIdempotentElem P) (hAP : Commute A P) (hn : 1 ≤ n)
  (hV : ContMDiff I I.tangent n (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)))
  (hc : IsCompleteVectorField V)
  (hx : V x = 0) (hA : (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative I V x)
  {f : M → ℝ} (hf : Continuous f)
  (hlt : ∀ y t, 0 < t → globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t y ≠ y →
    f (globalFlow V (hV.of_le (by exact_mod_cast hn)) hc t y) < f y)

include hs hu hα hP hAP hx hA hf hlt

/-- The stable set of a hyperbolic zero of a complete `C^n` field with a continuous strict
Lyapunov function is embedded at every one of its points. Its dimension is the rank of the
stable projection of the linearization. -/
theorem isEmbeddedSubmanifoldAt_stableSet_globalFlow {y : M}
    (hy : y ∈ (globalFlow V (hV.of_le (by exact_mod_cast hn)) hc).stableSet x) :
    IsEmbeddedSubmanifoldAt I n (Module.finrank ℝ P.range)
      ((globalFlow V (hV.of_le (by exact_mod_cast hn)) hc).stableSet x) y := by
  obtain ⟨r, hr, ρ, hρ, g, -, -, -, hgd, hgn, hPg, -, hrt, hbound, hset, -, -, htend⟩ :=
    A.exists_localStableGraph_of_contMDiffAt P hs hu hα hP hAP hn (hV x) hx hA
  have h := embedded_of_confined isPreconnected_Ici self_mem_Ici (Ici_mem_atTop 0)
    (fun _ ↦ Flow.mem_stableSet)
    (fun _ ↦ Flow.eventually_mapsTo_Ici_of_mem_closure_stableSet hf hlt)
    hP hr hρ hgd hgn hPg hrt hbound hset htend
  exact h.of_tendsto_flow (contMDiff_globalFlow_apply hc (by exact_mod_cast hn) hV)
    (Flow.isInvariant_stableSet _ _) (Flow.mem_stableSet.1 hy)

/-- The unstable set of a hyperbolic zero of a complete `C^n` field with a continuous strict
Lyapunov function is embedded at every one of its points, with dimension the rank of the
complementary projection. -/
theorem isEmbeddedSubmanifoldAt_unstableSet_globalFlow {y : M}
    (hy : y ∈ (globalFlow V (hV.of_le (by exact_mod_cast hn)) hc).unstableSet x) :
    IsEmbeddedSubmanifoldAt I n (Module.finrank ℝ (ContinuousLinearMap.id ℝ E - P).range)
      ((globalFlow V (hV.of_le (by exact_mod_cast hn)) hc).unstableSet x) y := by
  obtain ⟨r, hr, ρ, hρ, g, -, -, -, hgd, hgn, hPg, -, hrt, hbound, hset, -, -, htend⟩ :=
    A.exists_localUnstableGraph_of_contMDiffAt P hs hu hα hP hAP hn (hV x) hx hA
  have h := embedded_of_confined isPreconnected_Iic self_mem_Iic (Iic_mem_atBot 0)
    (fun _ ↦ Flow.mem_unstableSet)
    (fun _ ↦ Flow.eventually_mapsTo_Iic_of_mem_closure_unstableSet hf hlt)
    hP.one_sub hr hρ hgd hgn hPg hrt hbound hset htend
  exact h.of_tendsto_flow (contMDiff_globalFlow_apply hc (by exact_mod_cast hn) hV)
    (Flow.isInvariant_unstableSet _ _) (Flow.mem_unstableSet.1 hy)

end ContinuousLinearMap
