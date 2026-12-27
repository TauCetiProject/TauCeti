/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic

/-!
# Least periods and images of closed orbits of a maximal flow

Let `v` be a `C¹` vector field on a Hausdorff manifold, with maximal flow
`flowOf v`. A return of `p` at time `T` means that `(T, p)` lies in the flow domain and
`flowOf v T p = p`. A nonzero return time gives a globally defined periodic trajectory
(`TauCeti.mem_flowDomain_of_flowOf_eq_of_ne_zero`,
`TauCeti.periodic_flowOf_of_flowOf_eq`). This file collects the facts about such closed orbits that
treat the orbit as a whole rather than one of its points.

* **Least periods.** Suppose the manifold is boundaryless and its model space is complete.
  For a point of nonzero velocity returning at `T > 0`, there is a least period `T₀ ∈ (0, T]`
  (`TauCeti.exists_mem_Ioc_flowOf_eq_and_forall_mem_Ioo_flowOf_ne`). Positive return times are
  uniformly bounded away from `0` near such a point (`TauCeti.exists_pos_period_le_nhds_flowOf`).
  The nonnegative return times are then the natural multiples of `T₀`
  (`TauCeti.exists_natCast_mul_eq_of_flowOf_eq`). A zero of `v` returns at every time and has no
  least period.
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
  [IsManifold I 1 M] {v : (x : M) → TangentSpace I x}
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
theorem continuous_flowOf_of_flowOf_eq (hP : (T, p) ∈ flowDomain v)
    (hp : flowOf v T p = p) (hT : T ≠ 0) : Continuous fun t ↦ flowOf v t p :=
  continuousOn_univ.1 ((isMIntegralCurveOn_flowOf hv p).continuousOn.mono fun t _ ↦
    mem_flowDomain_of_flowOf_eq_of_ne_zero hv hP hp hT t)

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

end TauCeti
