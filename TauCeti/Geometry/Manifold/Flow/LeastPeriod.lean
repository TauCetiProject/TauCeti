/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic

/-!
# Least periods and images of closed orbits of a maximal flow

Let `v` be a `C¹` vector field on a Hausdorff boundaryless manifold, with maximal flow
`flowOf v`. A point `p` returning to itself at a nonzero time has a trajectory defined for all
time and periodic (`TauCeti.mem_flowDomain_of_flowOf_eq_of_ne_zero`,
`TauCeti.periodic_flowOf_of_flowOf_eq`). This file collects the facts about such closed orbits that
treat the orbit as a whole rather than one of its points.

* **Least periods.** A point of nonzero velocity returning to itself at a time `T > 0` has a least
  period `T₀ ∈ (0, T]` (`TauCeti.exists_mem_Ioc_forall_mem_Ioo_flowOf_ne`): the return times are
  bounded away from `0` near a point of nonzero velocity
  (`TauCeti.exists_pos_period_le_nhds_flowOf`), and they form a closed set. Its returns are then
  the multiples of `T₀` (`TauCeti.exists_natCast_mul_eq_of_flowOf_eq`). A zero of `v` returns at
  every time and has no least period.
* **Returns along an orbit.** Flowing a point `flowOf v s p` of the orbit for time `t` gives
  `flowOf v (s + t) p` (`TauCeti.flowOf_flowOf_eq_flowOf_add_of_flowOf_eq`), with no domain
  hypothesis. So a point of the orbit returns to itself at exactly the times at which `p` does:
  one direction is `TauCeti.flowOf_flowOf_of_flowOf_eq`, and the other is
  `TauCeti.flowOf_eq_self_of_flowOf_flowOf_eq`.
* **The orbit.** The trajectory of `p` is continuous (`TauCeti.continuous_flowOf_of_flowOf_eq`)
  and periodic, so the orbit is the compact image of one period. The trajectories of two points of
  the same closed orbit have the same image (`TauCeti.range_flowOf_eq_of_flowOf_eq`), so distinct
  closed orbits are disjoint.

## Main results

* `TauCeti.exists_mem_Ioc_forall_mem_Ioo_flowOf_ne`: existence of a least period.
* `TauCeti.flowOf_eq_self_of_flowOf_flowOf_eq`: the returns of a point of the orbit are returns of
  `p`.
* `TauCeti.flowOf_flowOf_eq_flowOf_add_of_flowOf_eq`: the flow along a closed orbit is additive.
* `TauCeti.continuous_flowOf_of_flowOf_eq`: the trajectory of a closed orbit is continuous.
* `TauCeti.range_flowOf_eq_of_flowOf_eq`: points of one closed orbit have trajectories with the
  same image.
-/

public section

open Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [BoundarylessManifold I M] [IsManifold I 1 M] {v : (x : M) → TangentSpace I x}
  {T s t : ℝ} {p x z : M}

variable (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
include hv

/-- **The flow along a closed orbit is additive.** If `p` returns to itself at a nonzero time,
flowing the point `flowOf v s p` of its trajectory for time `t` gives `flowOf v (s + t) p`, for all
times `s` and `t`. -/
theorem flowOf_flowOf_eq_flowOf_add_of_flowOf_eq (hP : (T, p) ∈ flowDomain v)
    (hp : flowOf v T p = p) (hT : T ≠ 0) (s t : ℝ) :
    flowOf v t (flowOf v s p) = flowOf v (s + t) p := by
  have hdom := mem_flowDomain_of_flowOf_eq_of_ne_zero hv hP hp hT
  exact (flowOf_add hv (hdom s) ((mem_flowDomain_flowOf_iff hv (hdom s)).2 (hdom _))).2

/-- **The trajectory of a closed orbit is continuous.** If `p` returns to itself at a nonzero
time, its trajectory `t ↦ flowOf v t p` is continuous on all of `ℝ`. -/
theorem continuous_flowOf_of_flowOf_eq [CompleteSpace E] (hP : (T, p) ∈ flowDomain v)
    (hp : flowOf v T p = p) (hT : T ≠ 0) : Continuous fun t ↦ flowOf v t p := by
  have hdom := mem_flowDomain_of_flowOf_eq_of_ne_zero hv hP hp hT
  exact continuous_iff_continuousAt.2 fun t ↦
    (mdifferentiableAt_flowOf_prod hv (hdom t)).continuousAt.comp (f := fun s : ℝ ↦ (s, p))
      (continuous_id.prodMk continuous_const).continuousAt

/-- **The returns of a point of an orbit are returns of the orbit.** If `p` returns to itself at
a nonzero time, every return of a point `flowOf v s p` of its trajectory to itself at time `t` is a
return of `p` at time `t`. -/
theorem flowOf_eq_self_of_flowOf_flowOf_eq (hP : (T, p) ∈ flowDomain v) (hp : flowOf v T p = p)
    (hT : T ≠ 0) (h : flowOf v t (flowOf v s p) = flowOf v s p) : flowOf v t p = p := by
  have h₂ := flowOf_flowOf_eq_flowOf_add_of_flowOf_eq hv hP hp hT (s + t) (-s)
  rw [show s + t + -s = t by ring] at h₂
  rw [← h₂, ← flowOf_flowOf_eq_flowOf_add_of_flowOf_eq hv hP hp hT s t, h,
    flowOf_neg_flowOf hv (mem_flowDomain_of_flowOf_eq_of_ne_zero hv hP hp hT s)]

/-- **Points of one closed orbit have the same trajectory image.** If `x` returns to itself at a
nonzero time and `z` lies on its trajectory, the trajectories of `z` and of `x` have the same
image. -/
theorem range_flowOf_eq_of_flowOf_eq (hP : (T, x) ∈ flowDomain v) (hx : flowOf v T x = x)
    (hT : T ≠ 0) (hz : flowOf v s x = z) :
    (range fun r ↦ flowOf v r z) = range fun r ↦ flowOf v r x := by
  have h (r : ℝ) : flowOf v r z = flowOf v (s + r) x := by
    rw [← hz]
    exact flowOf_flowOf_eq_flowOf_add_of_flowOf_eq hv hP hx hT s r
  ext w
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨s + r, (h r).symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r - s, by beta_reduce; rw [h, add_sub_cancel]⟩

/-- **Existence of a least period.** A point of nonzero velocity of a `C¹` field returning to
itself at a time `T > 0` has a least period `T₀ ∈ (0, T]`: it returns to itself at time `T₀` and
at no time in `(0, T₀)`. -/
theorem exists_mem_Ioc_forall_mem_Ioo_flowOf_ne [CompleteSpace E] (hT : 0 < T)
    (hP : (T, x) ∈ flowDomain v) (hx : flowOf v T x = x) (hvx : v x ≠ 0) :
    ∃ T₀ ∈ Ioc 0 T, flowOf v T₀ x = x ∧ ∀ t ∈ Ioo 0 T₀, flowOf v t x ≠ x := by
  have hdom := mem_flowDomain_of_flowOf_eq_of_ne_zero hv hP hx hT.ne'
  obtain ⟨ε, hε, U, hU, hbound⟩ := exists_pos_period_le_nhds_flowOf hv hvx
  have hcont := continuous_flowOf_of_flowOf_eq hv hP hx hT.ne'
  -- The least period is the least element of the compact set of returns in `[ε, T]`.
  have hR : IsCompact (Icc ε T ∩ {t | flowOf v t x = x}) :=
    isCompact_Icc.inter_right (isClosed_eq hcont continuous_const)
  obtain ⟨T₀, ⟨⟨hεT₀, hT₀T⟩, hT₀x⟩, hmin⟩ :=
    hR.exists_isLeast ⟨T, ⟨hbound x (mem_of_mem_nhds hU) T hT hP hx, le_rfl⟩, hx⟩
  refine ⟨T₀, ⟨hε.trans_le hεT₀, hT₀T⟩, hT₀x, fun t ht htx ↦ ?_⟩
  have hεt := hbound x (mem_of_mem_nhds hU) t ht.1 (hdom t) htx
  exact (hmin ⟨⟨hεt, ht.2.le.trans hT₀T⟩, htx⟩).not_gt ht.2

end TauCeti
