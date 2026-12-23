/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Analysis.ODE.LyapunovStability.CompleteOrbit
import Mathlib.Topology.EMetricSpace.Lipschitz
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.Topology.OmegaLimit

/-!
# The ω-limit set of a bounded solution consists of complete orbits

Let `f` be a locally Lipschitz vector field on a proper real normed space `E` (for instance a
`C¹` field on a finite-dimensional space), and let `γ` solve `x′ = f x` on `[0, ∞)` with bounded
image `γ '' Ici 0`. Its ω-limit set is the set `{y | MapClusterPt y atTop γ}` of cluster points
of `γ` at `+∞`. This file proves `TauCeti.setOf_mapClusterPt_subset_completeOrbitSet`: every
point of the ω-limit set lies on a solution defined for all real times that stays in the ω-limit
set, that is, the ω-limit set is contained in `TauCeti.completeOrbitSet f` of itself. This is the
fact through which Lyapunov functions control the long-time behaviour of solutions: a function
that is constant on the ω-limit set is constant along complete solutions inside it.

The other properties of the ω-limit set of a bounded solution hold for every curve with bounded
image in a proper space, and are proved in `TauCeti/Topology/OmegaLimit.lean`: it is nonempty and
bounded, hence compact, since it is closed
(`ContinuousOn.isBounded_image_Ici_iff_nonempty_isBounded_setOf_mapClusterPt`), and the curve
eventually lies in each of its `ε`-thickenings
(`TauCeti.eventually_mem_thickening_setOf_mapClusterPt_atTop`).

The solution `γ` need not extend backwards in time, and `f` need not generate a flow. The proof
replaces `f` by the globally Lipschitz field `g = f ∘ centeredRadialRetraction 0 R`, which agrees
with `f` on a closed ball of radius `R` containing the image of `γ`. On `[0, ∞)`, `γ` is an orbit
of the flow of `g` (`TauCeti.flowOfLipschitz`), whose ω-limit sets are invariant under the flow
(`Flow.mapClusterPt_atTop_flow`). The orbit of the flow of `g` through a point of the ω-limit set
therefore stays in the ω-limit set, hence in the ball, where it solves `x′ = f x`.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, Lemmas 6.3, 6.5, 6.6 and 6.7.
-/

public section

open Bornology Filter Metric Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}

/-- **The ω-limit set of a bounded solution consists of complete orbits.** Let `f` be a locally
Lipschitz vector field on a proper real normed space, and let `γ` solve `x′ = f x` on `[0, ∞)`
with bounded image. Through every cluster point `y` of `γ` at `+∞` passes a solution of
`x′ = f x` defined for all real times, all of whose values are again cluster points of `γ` at
`+∞`.

See Teschl, *Ordinary Differential Equations and Dynamical Systems*, Lemmas 6.5 and 6.6. -/
theorem setOf_mapClusterPt_subset_completeOrbitSet [ProperSpace E] (hf : LocallyLipschitz f)
    {γ : ℝ → E} (hγ : IsIntegralCurveOn γ (fun _ ↦ f) (Ici 0)) (hb : IsBounded (γ '' Ici 0)) :
    {y | MapClusterPt y atTop γ} ⊆ completeOrbitSet f {y | MapClusterPt y atTop γ} := by
  -- Cut `f` off outside a closed ball containing the image of `γ`.
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hR₀ : 0 ≤ R := dist_nonneg.trans (hR (mem_image_of_mem γ self_mem_Ici))
  obtain ⟨L, hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) R)
  have hg := hL.comp_centeredRadialRetraction hR₀
  have hgf : EqOn (f ∘ centeredRadialRetraction 0 R) f (closedBall 0 R) := fun x hx ↦ by
    simp only [Function.comp_apply, centeredRadialRetraction_of_mem_closedBall hx]
  set φ := flowOfLipschitz _ hg
  -- On `[0, ∞)`, `γ` is the orbit of `γ 0` under the flow of the cut-off field.
  have hγg : IsIntegralCurveOn γ (fun _ y ↦ (f ∘ centeredRadialRetraction 0 R) y) (Ici 0) :=
    fun t ht ↦ by simpa only [hgf (hR (mem_image_of_mem γ ht))] using hγ t ht
  have heq : γ =ᶠ[atTop] fun t ↦ φ t (γ 0) := (eventually_ge_atTop 0).mono fun t ht ↦
    eq_flowOfLipschitz_of_isIntegralCurveOn hg hγg
      (by simpa only [uIcc_of_le ht] using Icc_subset_Ici_self)
  -- The ω-limit set lies in the closed ball, where the two fields agree.
  have hball : ∀ y, MapClusterPt y atTop γ → y ∈ closedBall 0 R := fun y hy ↦
    isClosed_closedBall.closure_subset_iff.2 hR (mapClusterPt_atTop_iff_forall_mem_closure.1 hy 0)
  intro y hy
  -- The orbit of `y` under the flow stays in the ω-limit set, by invariance under the flow.
  have hmem : ∀ s, MapClusterPt (φ s y) atTop γ := fun s ↦
    heq.mapClusterPt_iff.2 (Flow.mapClusterPt_atTop_flow (heq.mapClusterPt_iff.1 hy) s)
  refine mem_completeOrbitSet_iff.2 ⟨fun s ↦ φ s y, φ.map_zero_apply y, fun s ↦ ?_, hmem⟩
  have hd := hasDerivAt_flowOfLipschitz hg y s
  rwa [hgf (hball _ (hmem s))] at hd

end TauCeti
