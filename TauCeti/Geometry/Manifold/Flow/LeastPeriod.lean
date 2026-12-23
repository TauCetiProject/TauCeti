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
`flowOf v`. A return to `p` means `(T, p) ∈ flowDomain v` and `flowOf v T p = p`.
A point returning to itself at a nonzero time has a trajectory defined for all
time and periodic (`TauCeti.mem_flowDomain_of_flowOf_eq_of_ne_zero`,
`TauCeti.periodic_flowOf_of_flowOf_eq`).

* **Least periods.** A point of nonzero velocity returning to itself at a time `T > 0` has a least
  period `T₀ ∈ (0, T]` (`TauCeti.exists_mem_Ioc_flowOf_eq_and_forall_mem_Ioo_flowOf_ne`).
  Nonzero velocity rules out arbitrarily small positive returns. On a boundaryless manifold
  with complete model space the positive return times are uniformly
  bounded away from `0` near a point of nonzero velocity
  (`TauCeti.exists_pos_period_le_nhds_flowOf`). The positive return times of `p` are exactly
  the positive multiples of `T₀` (`TauCeti.exists_natCast_mul_eq_of_flowOf_eq`). A zero of `v`
  returns at every time and has no least positive period.
* **Returns along an orbit.** Flowing a point `flowOf v s p` of the orbit for time `t` gives
  `flowOf v (s + t) p` (`TauCeti.flowOf_flowOf_eq_flowOf_add_of_flowOf_eq`), with no domain
  hypothesis. So a point of the orbit returns to itself at exactly the times at which `p` does:
  one direction is `TauCeti.flowOf_flowOf_of_flowOf_eq`, and the other is
  `TauCeti.flowOf_eq_self_of_flowOf_flowOf_eq`.
* **The orbit.** The trajectory of `p` is continuous (`TauCeti.continuous_flowOf_of_flowOf_eq`)
  and periodic, so the orbit is the compact image of one period. The trajectories of two points of
  the same closed orbit have the same image (`TauCeti.range_flowOf_eq_of_flowOf_eq`), so distinct
  closed orbits are disjoint.
  A finite family of closed orbits avoids a neighbourhood of any outside point
  (`TauCeti.eventually_forall_ne_flowOf`).

## Closed orbit results

The return, continuity and range results from `TauCeti.Geometry.Manifold.Flow.Basic` are
listed here alongside the composition law for closed orbits.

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
  have hdom := mem_flowDomain_of_flowOf_eq_of_ne_zero hP hp hT
  exact (flowOf_add hv (hdom s) ((mem_flowDomain_flowOf_iff hv (hdom s)).2 (hdom _))).2

/-- A point outside a finite family of closed orbits has a neighbourhood disjoint from all
of them. Only the orbits indexed by `S` need a nonzero return time. -/
theorem eventually_forall_ne_flowOf {ι : Type*} {S : Set ι} (hS : S.Finite)
    {q : ι → M} {T : ι → ℝ} (hT : ∀ j ∈ S, T j ≠ 0)
    (hP : ∀ j ∈ S, (T j, q j) ∈ flowDomain v) (hq : ∀ j ∈ S, flowOf v (T j) (q j) = q j)
    (hdisj : ∀ j ∈ S, ∀ s, flowOf v s (q j) ≠ p) :
    ∀ᶠ x in 𝓝 p, ∀ j ∈ S, ∀ s, flowOf v s (q j) ≠ x := by
  refine hS.eventually_all.2 fun j hj ↦ ?_
  have hcont := continuous_flowOf_of_flowOf_eq hv (hP j hj) (hq j hj) (hT j hj)
  have hper := periodic_flowOf_of_flowOf_eq hv (hP j hj) (hq j hj)
  have hO := (hper.compact_of_continuous (hT j hj) hcont).isClosed
  exact mem_of_superset (hO.isOpen_compl.mem_nhds fun ⟨t, ht⟩ ↦ hdisj j hj t ht)
    fun _ hx s hs ↦ hx ⟨s, hs⟩

end TauCeti
