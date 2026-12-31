/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Dynamics.Flow

import TauCeti.Data.Set.Function
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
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

If `v` is Lipschitz, then `φ` is `TauCeti.flowOfLipschitz v`, by
`TauCeti.eq_flowOfLipschitz_of_forall_isIntegralCurve`.
-/

public section

open Set Topology
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → E} {φ : _root_.Flow ℝ E}

/-- A flow along `v` fixes the points outside the closed support of `v`. -/
theorem flow_apply_eq_self_of_notMem_tsupport
    (hφ : ∀ x, IsIntegralCurve (fun t ↦ φ t x) fun _ ↦ v) {x : E} (hx : x ∉ tsupport v) (t : ℝ) :
    φ t x = x :=
  -- Near `x` the field is `0`, so it is `C¹` there.
  Flow.apply_eq_self_of_eq_zero (I := 𝓘(ℝ, E))
    (contMDiffAt_vectorSpace_iff_contDiffAt.2
      (contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hx)))
    (isMIntegralCurve_iff_isIntegralCurve.2 (hφ x)) (image_eq_zero_of_notMem_tsupport hx) t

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

end TauCeti
