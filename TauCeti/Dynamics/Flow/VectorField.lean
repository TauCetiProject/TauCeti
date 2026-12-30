/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Data.Set.Function
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

/-!
# Flows along a vector field on a normed space

Let `φ` be a flow of `ℝ` on a normed space whose orbits are integral curves of a vector field `v`.
This file derives properties of `φ` from those of `v`, for every such flow, whichever construction
it comes from.

* `TauCeti.flow_apply_eq_self_of_notMem_tsupport`: `φ` fixes the points outside the closed support
  of `v`. No regularity of `v` is assumed.
* `TauCeti.flow_apply_mem_iff_of_tsupport_subset`: every set containing the closed support is
  invariant.
* `TauCeti.contDiff_flow_of_forall_isIntegralCurve`: if `v` is `C^n`, `1 ≤ n`, then so are the time
  maps.
* `TauCeti.eq_flowOfLipschitz_of_forall_isIntegralCurve`: if `v` is Lipschitz, then `φ` is
  `TauCeti.flowOfLipschitz v`.
-/

public section

open Set Topology
open scoped Manifold NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → E} {φ : _root_.Flow ℝ E}

/-- A flow along `v` fixes the points outside the closed support of `v`. -/
theorem flow_apply_eq_self_of_notMem_tsupport
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ v) {x : E} (hx : x ∉ tsupport v) (t : ℝ) :
    φ t x = x := by
  have hc : Continuous fun τ ↦ φ τ x := φ.continuous continuous_id continuous_const
  -- The set of times at which the orbit is at `x` is open and closed.
  have hopen : IsOpen {τ | φ τ x = x} := by
    refine isOpen_iff_mem_nhds.2 fun τ hτ ↦ ?_
    have hmem : ∀ᶠ σ in 𝓝 τ, φ σ x ∈ (tsupport v)ᶜ :=
      hc.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport v).isOpen_compl.mem_nhds (by rwa [show φ τ x = x from hτ]))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hmem
    filter_upwards [Metric.ball_mem_nhds τ hε] with σ hσ
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball τ ε).isPreconnected
      (fun s _ ↦ (hφ x s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hφ x s).deriv.trans (image_eq_zero_of_notMem_tsupport (hball s hs)))
      hσ (Metric.mem_ball_self hε)
    exact hconst.trans hτ
  have huniv := IsClopen.eq_univ ⟨isClosed_eq hc continuous_const, hopen⟩
    ⟨0, φ.map_zero_apply x⟩
  exact huniv.symm.subset (mem_univ t)

/-- A flow along `v` sends a point into a set containing the closed support of `v` exactly when the
point lies in that set. -/
theorem flow_apply_mem_iff_of_tsupport_subset
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ v) {s : Set E} (hs : tsupport v ⊆ s)
    (t : ℝ) (x : E) : φ t x ∈ s ↔ x ∈ s :=
  (φ.toHomeomorph t).injective.apply_mem_iff_of_eq_self
    (fun _ hy ↦ flow_apply_eq_self_of_notMem_tsupport hφ hy t) hs x

variable [CompleteSpace E]

/-- The time maps of a flow along a `C^n` field, `1 ≤ n`, are `C^n`. -/
theorem contDiff_flow_of_forall_isIntegralCurve {n : ℕ∞} (hn : 1 ≤ n) (hv : ContDiff ℝ n v)
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ v) (t : ℝ) : ContDiff ℝ n (φ t) := by
  have hm (x : E) : IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun t ↦ φ t x) v :=
    isMIntegralCurve_iff_isIntegralCurve.2 (hφ x)
  have hc : IsCompleteVectorField (I := 𝓘(ℝ, E)) v :=
    isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
      ⟨fun t ↦ φ t x, φ.map_zero_apply x, hm x⟩
  have hv' := contMDiff_vectorSpace_iff_contDiff.2 hv
  have h := (contMDiff_globalFlow_apply (I := 𝓘(ℝ, E)) hc hn hv' t).contDiff
  have heq : (globalFlow (I := 𝓘(ℝ, E)) v (hv'.of_le (by exact_mod_cast hn)) hc).toFun t = φ t :=
    funext fun x ↦ by
      simpa only [φ.map_zero_apply] using
        globalFlow_eq_of_isMIntegralCurve (hv'.of_le (by exact_mod_cast hn)) hc (hm x) t
  rwa [heq] at h

/-- A flow whose orbits are integral curves of a Lipschitz field is the flow of that field. -/
theorem eq_flowOfLipschitz_of_forall_isIntegralCurve {K : ℝ≥0} (hv : LipschitzWith K v)
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ v) : φ = flowOfLipschitz v hv :=
  _root_.Flow.ext fun t x ↦ by
    simpa only [φ.map_zero_apply] using eq_flowOfLipschitz hv (γ := fun t ↦ φ t x) (hφ x) t

end TauCeti
