/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Propagation
public import TauCeti.Topology.MetricSpace.Coarse.LocallyFinite
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Sharp column bounds for operators of bounded propagation

At each input index, the optimal bound on the number of nonzero entries in a column
is the extended cardinality of the closed ball of the propagation radius. Even when the
ball is infinite, testing operators with a single finitely supported column suffices.
This gives an operator characterization of uniform local finiteness at every exponent.

## References

* J. Špakula and R. Willett, *On rigidity of Roe algebras*, Definitions 1.2 and 1.3.
-/

public section

open scoped ENNReal NNReal
open ContinuousLinearMap Metric

variable {X : Type*} [PseudoMetricSpace X] [dec : DecidableEq X] (𝕜 : Type*) [NormedField 𝕜]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Any finite subset of a ball can be realized as the support of the column at its
center, with all other columns zero and propagation bounded by the radius. -/
theorem ContinuousLinearMap.exists_column_support_eq {x : X} {r : ℝ≥0}
    {s : Set X} (hs : s.Finite) (h : s ⊆ closedBall x r) :
    ∃ T : lp (fun _ : X => 𝕜) p →L[𝕜] lp (fun _ : X => 𝕜) p,
      T.propagation ≤ r ∧ Function.support (T (lp.single p x 1)) = s ∧
      ∀ z ≠ x, T (lp.single p z 1) = 0 := by
  cases Subsingleton.elim (Classical.typeDecidableEq X) dec
  classical
  let v : lp (fun _ : X => 𝕜) p := ∑ y ∈ hs.toFinset, lp.single p y 1
  have hv : Function.support v = s := by
    ext y
    simp [Function.mem_support, v, FunLike.coe_sum, Finset.sum_apply, lp.coeFn_single,
      Finset.sum_pi_single]
  let T := (lp.evalCLM 𝕜 (fun _ : X => 𝕜) p x).smulRight v
  have hx : T (lp.single p x 1) = v := by
    simp [T]
  have hz : ∀ z ≠ x, T (lp.single p z 1) = 0 := by
    intro z hzx
    simp [T, lp.single_apply_ne _ _ _ hzx.symm]
  refine ⟨T, propagation_le_iff_single_one_eq_zero.mpr ?_, hx ▸ hv, hz⟩
  intro z y hzy
  by_cases he : z = x
  · subst z
    rw [hx]
    by_contra hy
    have hd := mem_closedBall.mp (h (hv ▸ (show y ∈ Function.support v from hy)))
    rw [dist_comm] at hd
    exact hzy.not_ge (by simpa using (edist_le_ofReal r.coe_nonneg).mpr hd)
  · simp [hz z he]

/-- The sharp column bound at a fixed index recovers the size of its closed ball. -/
theorem Metric.encard_closedBall_le_iff_column_support (x : X) (r : ℝ≥0) (n : ℕ∞) :
    (closedBall x r).encard ≤ n ↔
      ∀ T : lp (fun _ : X => 𝕜) p →L[𝕜] lp (fun _ : X => 𝕜) p, T.propagation ≤ r →
        (Function.support (T (lp.single p x 1))).encard ≤ n := by
  constructor
  · cases Subsingleton.elim (Classical.typeDecidableEq X) dec
    intro h T hT
    refine (Set.encard_mono ?_).trans h
    intro y hy
    rw [mem_closedBall, dist_comm, ← edist_le_ofReal r.coe_nonneg]
    simpa using (edist_le_propagation (T := T) (x := x) (y := y) (v := 1) hy).trans hT
  · intro h
    refine ENat.forall_natCast_le_iff_le.mp fun k hk => ?_
    obtain ⟨s, hs, he⟩ := Set.exists_subset_encard_eq hk
    obtain ⟨T, hT, hv, -⟩ := exists_column_support_eq 𝕜 p (r := r)
      (Set.finite_of_encard_eq_coe he) hs
    simpa only [hv, he] using h T hT

/-- Uniform local finiteness is equivalent to a uniform finite bound on the number of
nonzero entries per column at each propagation scale, for any fixed scalar field and
exponent. -/
theorem Metric.isUniformlyLocallyFinite_iff_column_support :
    IsUniformlyLocallyFinite X ↔ ∀ r : ℝ≥0, ∃ n : ℕ, ∀ x : X,
      ∀ T : lp (fun _ : X => 𝕜) p →L[𝕜] lp (fun _ : X => 𝕜) p, T.propagation ≤ r →
        (Function.support (T (lp.single p x 1))).encard ≤ n := by
  simp only [← encard_closedBall_le_iff_column_support, isUniformlyLocallyFinite_iff]
  refine ⟨fun h r => h r, fun h r => ?_⟩
  obtain ⟨n, hn⟩ := h r.toNNReal
  exact ⟨n, fun x => (Set.encard_mono (closedBall_subset_closedBall
    (Real.le_coe_toNNReal r))).trans (hn x)⟩
