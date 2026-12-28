/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ConstantVelocity
public import TauCeti.Dynamics.Flow.StrongStable
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Examples of global stable sets of flows

* The flow `x ↦ x + t • v` of a constant velocity `v`: distances are preserved, so the strong stable
  set of `x` is `{x}`, while its weak stable set is the whole orbit of `x`. When `v ≠ 0`, this orbit
  is the line through `x` in the direction `v`, and the set `Flow.stableSet` of the points
  converging to `x` is empty.
* The contracting flow `x ↦ exp (-t) • x` of a normed space: every strong stable set is the whole
  space, and the orbits of distinct points approach each other at the exact rate `-1`:
  `W^s_{<c}(x)` is the whole space for `-1 < c` and `{x}` for `c ≤ -1`.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.Examples

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Constant velocity -/

/-- For a flow of constant velocity, the strong stable set of a point is the point. -/
theorem strongStableSet_constantVelocityFlow (v x : E) :
    (constantVelocityFlow v).strongStableSet x = {x} := by
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 Flow.mem_strongStableSet_self)
  have h : Tendsto (fun _ : ℝ ↦ dist y x) atTop (𝓝 0) := by
    simpa [Flow.mem_strongStableSet_iff] using hy
  exact dist_eq_zero.1 (tendsto_const_nhds_iff.1 h)

/-- For a flow of constant velocity, the weak stable set of a point is its orbit. -/
theorem weakStableSet_constantVelocityFlow (v x : E) :
    (constantVelocityFlow v).weakStableSet x = Flow.orbit (constantVelocityFlow v) x := by
  simp only [Flow.weakStableSet_eq_iUnion, strongStableSet_constantVelocityFlow,
    iUnion_singleton_eq_range, Flow.orbit_eq_range]

/-- For a flow of constant velocity `v ≠ 0`, no orbit converges to a point. -/
theorem stableSet_constantVelocityFlow {v : E} (hv : v ≠ 0) (x : E) :
    (constantVelocityFlow v).stableSet x = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy ↦ hv ?_
  simpa using Flow.fixed_of_mem_stableSet hy 1

/-! ### The contracting flow -/

/-- The flow `x ↦ exp (-t) • x` of a normed space, contracting towards `0`. -/
noncomputable def contractingFlow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Flow ℝ E where
  toFun t x := Real.exp (-t) • x
  cont' := by fun_prop
  map_add' s t x := by rw [smul_smul, ← Real.exp_add, neg_add]
  map_zero' x := by simp

@[simp]
theorem contractingFlow_apply (t : ℝ) (x : E) : contractingFlow E t x = Real.exp (-t) • x :=
  (rfl)

private theorem dist_contractingFlow (t : ℝ) (x y : E) :
    dist (contractingFlow E t x) (contractingFlow E t y) = Real.exp (-t) * dist x y := by
  rw [contractingFlow_apply, contractingFlow_apply, dist_smul₀, Real.norm_eq_abs, Real.abs_exp]

/-- For `-1 < c`, all orbits of the contracting flow approach each other at a rate below `c`. -/
theorem strongStableSetRateLT_contractingFlow {c : ℝ} (hc : -1 < c) (x : E) :
    (contractingFlow E).strongStableSetRateLT c x = univ :=
  eq_univ_of_forall fun y ↦ Flow.mem_strongStableSetRateLT_iff_eventually.2
    ⟨-1, hc, dist y x, .of_forall fun t ↦ by
      rw [dist_contractingFlow, neg_one_mul, mul_comm]⟩

/-- The orbits of distinct points under the contracting flow approach each other at best at the rate
`-1`. -/
theorem strongStableSetRateLT_contractingFlow_of_le {c : ℝ} (hc : c ≤ -1) (x : E) :
    (contractingFlow E).strongStableSetRateLT c x = {x} := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (singleton_subset_iff.2 Flow.mem_strongStableSetRateLT_self)
  obtain ⟨a, ha, C, -, h⟩ := Flow.mem_strongStableSetRateLT_iff_exists.1 hy
  -- `exp (-t) * d ≤ C * exp (a * t)` at all times `t ≥ 0`, with `a + 1 < 0`, forces `d = 0`
  have hle (t : ℝ) (ht : 0 ≤ t) : dist y x ≤ C * Real.exp ((a + 1) * t) := by
    have h' := h t ht
    rw [dist_contractingFlow, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos t)] at h'
    refine h'.trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp ((a + 1) * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : a + 1 < 0))).const_mul C
  exact dist_le_zero.1 (ge_of_tendsto hlim ((eventually_ge_atTop 0).mono hle))

/-- The strong stable set of every point for the contracting flow is the whole space. -/
theorem strongStableSet_contractingFlow (x : E) : (contractingFlow E).strongStableSet x = univ :=
  univ_subset_iff.1 ((strongStableSetRateLT_contractingFlow neg_one_lt_zero x).symm.subset.trans
    (Flow.strongStableSetRateLT_subset_strongStableSet le_rfl))

end TauCeti.Examples
