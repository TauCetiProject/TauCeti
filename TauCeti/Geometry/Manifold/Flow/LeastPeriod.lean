/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic

/-!
# Least periods and images of closed orbits of a maximal flow

Let `v` be a `C¹` vector field on a Hausdorff manifold with maximal flow `flowOf v`. Suppose
`(T, p) ∈ flowDomain v`, `T ≠ 0` and `flowOf v T p = p`. The trajectory through `p` is then defined
for all time and periodic (`TauCeti.mem_flowDomain_of_flowOf_eq_of_ne_zero`,
`TauCeti.periodic_flowOf_of_flowOf_eq`). This file collects facts about such closed orbits.

* **Least periods.** Suppose in addition that the manifold is boundaryless and the model space
  is complete. If `T > 0` and `v p ≠ 0`, there is a least positive period `T₀ ∈ (0, T]`
  (`TauCeti.exists_mem_Ioc_flowOf_eq_and_forall_mem_Ioo_flowOf_ne`). Positive return times
  are uniformly bounded away from zero near `p` (`TauCeti.exists_pos_period_le_nhds_flowOf`).
  Every positive return time of `p` is a multiple of `T₀`
  (`TauCeti.exists_natCast_mul_eq_of_flowOf_eq`). A zero of `v` returns at every time and has
  no least positive period.
* **Returns along an orbit.** Flowing a point `flowOf v s p` of the orbit for time `t` gives
  `flowOf v (s + t) p` (`TauCeti.flowOf_flowOf_eq_flowOf_add_of_flowOf_eq`) for every `s` and `t`.
  So a point of the orbit returns to itself at exactly the times at which `p` does:
  one direction is `TauCeti.flowOf_flowOf_of_flowOf_eq`, and the other is
  `TauCeti.flowOf_eq_self_of_flowOf_flowOf_eq`.
* **The orbit.** The trajectory of `p` is continuous (`TauCeti.continuous_flowOf_of_flowOf_eq`)
  and periodic, so the orbit is the compact image of one period. The trajectories of two points of
  the same closed orbit have the same image (`TauCeti.range_flowOf_eq_of_flowOf_eq`), so distinct
  closed orbits are disjoint. A finite family of closed orbits avoids a neighbourhood of
  any outside point (`TauCeti.eventually_forall_ne_flowOf`).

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
  have hpos : Function.Periodic (fun t ↦ flowOf v t (q j)) |T j| := by
    rcases abs_choice (T j) with h | h <;> rw [h]
    · exact hper
    · exact hper.neg
  have hO := (isCompact_Icc (a := 0) (b := |T j|) |>.image hcont).isClosed
  refine mem_of_superset (hO.isOpen_compl.mem_nhds fun ⟨t, _, ht⟩ ↦ hdisj j hj t ht)
    fun x hx s hs ↦ hx ?_
  obtain ⟨r, hr, hsr⟩ := hpos.exists_mem_Ico₀ (abs_pos.mpr (hT j hj)) s
  exact ⟨r, Ico_subset_Icc_self hr, hsr.symm.trans hs⟩

end TauCeti
