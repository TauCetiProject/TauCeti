/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.ENat
public import TauCeti.Analysis.Normed.Module.WeakSpace.ContinuousMap

/-!
# Check: step functions violating the double-limit criterion

On the compact space `ℕ∞`, homeomorphic to `{0} ∪ {1 / n | n ≥ 1}`, the step functions
`step n = 1_{[n, ∞]}` are continuous and bounded by one. Along the points `m : ℕ`,
`limₙ limₘ step n m = 1` while `limₘ limₙ step n m = 0`. So
`IsCompact.iterated_limits_eval_eq_of_closure_toWeakSpace` shows that they do not form a relatively
weakly compact subset of `C(ℕ∞, ℂ)`. Their pointwise limit, the indicator of `{∞}`, is not
continuous.
-/

public section

open Filter Set Topology

namespace TauCeti.WeaklyCompactContinuousMapExamples

/-- The indicator of `[n, ∞]` as a continuous function on `ℕ∞`. -/
noncomputable def step (n : ℕ) : C(ℕ∞, ℂ) where
  toFun := (Ici (n : ℕ∞)).indicator 1
  continuous_toFun := by
    have h : IsClopen (Ici (n : ℕ∞)) := by
      refine ⟨isClosed_Ici, ?_⟩
      rw [← compl_Iio, isOpen_compl_iff]
      refine (((finite_Iio n).image ((↑) : ℕ → ℕ∞)).subset fun x hx ↦ ?_).isClosed
      lift x to ℕ using (mem_Iio.1 hx).ne_top
      exact mem_image_of_mem _ (Nat.cast_lt.1 (mem_Iio.1 hx))
    exact continuous_one.indicator (by simp [h.frontier_eq])

/-- `step n` is `1` at the points `x ≥ n`, including `∞`, and `0` at the points `x < n`. -/
@[simp]
theorem step_apply (n : ℕ) (x : ℕ∞) : step n x = if (n : ℕ∞) ≤ x then 1 else 0 := by
  simp [step, indicator_apply]

/-- The step functions do not form a relatively weakly compact subset of `C(ℕ∞, ℂ)`. -/
theorem not_isCompact_closure_toWeakSpace_range_step :
    ¬ IsCompact (closure (toWeakSpace ℂ C(ℕ∞, ℂ) '' range step)) := fun h ↦ by
  refine one_ne_zero (α := ℂ) <|
    h.iterated_limits_eval_eq_of_closure_toWeakSpace (l := atTop) (l' := atTop) (f := step)
      mem_range_self (x := fun m : ℕ ↦ (m : ℕ∞)) (u := 1) (v := 0) (fun n ↦ ?_)
      tendsto_const_nhds (fun m ↦ ?_) tendsto_const_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    simp [hm]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop m] with n hn
    simp [hn]

end TauCeti.WeaklyCompactContinuousMapExamples
