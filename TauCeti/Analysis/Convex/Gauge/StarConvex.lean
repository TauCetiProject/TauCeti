/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Gauge

/-!
# The gauge of a closed star-shaped set

For a closed set `T` star-shaped about zero, a bound on the gauge is membership in a dilate: if `T`
absorbs `x` and `0 < t`, then `gauge T x ≤ t` exactly when `x ∈ t • T`
(`IsClosed.gauge_le_iff_mem_smul`). `ConvexBody.gauge_le_iff_mem_smul` is the case of a convex body
with zero in its interior.
-/

public section

open scoped Pointwise Topology

/-- For a closed set `T` star-shaped about zero that absorbs `x`, and for `0 < t`, the gauge of `x`
is at most `t` exactly when `x` lies in the dilate `t • T`. -/
theorem IsClosed.gauge_le_iff_mem_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {T : Set E} {x : E} {t : ℝ} (hT : IsClosed T)
    (hs : StarConvex ℝ 0 T) (hx : Absorbs ℝ T {x}) (ht : 0 < t) :
    gauge T x ≤ t ↔ x ∈ t • T := by
  refine ⟨fun h ↦ ?_, gauge_le_of_mem ht.le⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  -- For `r > t` the vector `r⁻¹ • x` lies in `T`; let `r` decrease to `t`.
  have hlim : Filter.Tendsto (fun r : ℝ ↦ r⁻¹ • x) (𝓝[>] t) (𝓝 (t⁻¹ • x)) :=
    ((tendsto_inv₀ ht.ne').smul_const x).mono_left nhdsWithin_le_nhds
  refine hT.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r (hr : t < r) ↦ ?_)
  rw [← Set.mem_smul_set_iff_inv_smul_mem₀ (ht.trans hr).ne']
  exact by_contra fun hxr ↦ (h.trans_lt hr).not_ge (le_gauge_of_notMem hs hx hxr)
