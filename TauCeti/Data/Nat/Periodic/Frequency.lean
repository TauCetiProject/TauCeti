/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Data.Nat.Periodic.Card
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Frequency of a periodic predicate

The proportion of naturals below `m` satisfying a periodic predicate converges to its
proportion in one positive period. The error is bounded by the fraction of the initial
segment lying in the last incomplete period.
-/

public section

open Filter
open scoped Topology

/-- A predicate of positive period `a` has limiting frequency `a.count p / a`. -/
theorem Function.Periodic.tendsto_count_div {p : ℕ → Prop} [DecidablePred p] {a : ℕ}
    (pp : Function.Periodic p a) (ha : 0 < a) :
    Tendsto (fun m : ℕ ↦ (m.count p : ℝ) / m) atTop (𝓝 ((a.count p : ℝ) / a)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
    ?_ (tendsto_mod_div_atTop_nhds_zero_nat ha))
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Real.dist_eq, div_sub' hm'.ne', abs_div, abs_of_pos hm']
  exact div_le_div_of_nonneg_right (pp.abs_count_sub_mul_le_mod m) hm'.le
