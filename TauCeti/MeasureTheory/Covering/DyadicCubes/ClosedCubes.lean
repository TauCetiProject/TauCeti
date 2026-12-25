/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Covering.DyadicCubes.Ancestors
import TauCeti.Data.Set.Infinite

/-!
# Preliminary closed cubes in a net tree

For a net tree `T`, `closedCube T k z` is the closure of all descendants of the level-`k` point
`z`. These are the preliminary closed cubes of Hytönen–Kairema, from which the half-open cubes
of the `DyadicSystem` are built. The closed cubes of one level cover the space as soon as the scale
`δ` of the net tree is less than `1`; the inner balls and the decomposition into the closed cubes of
the children are proved for `δ ≤ 1 / 7`.

## Main results

* `TauCeti.DyadicSystem.Construction.NetTree.mem_closedCube_of_ancestor_eq`: the descendants of `z`
  lie in `closedCube T k z`.
* `TauCeti.DyadicSystem.Construction.NetTree.closedCube_subset_closedBall`,
  `TauCeti.DyadicSystem.Construction.NetTree.closedCube_subset_ball`: `closedCube T k z` lies in the
  closed ball of radius `δ ^ k / (1 - δ)` around `z` for `δ < 1`, and in `B(z, 2 * δ ^ k)` for
  `δ < 1 / 2`.
* `TauCeti.DyadicSystem.Construction.NetTree.exists_mem_closedCube`: for `δ < 1`, the closed cubes
  of level `k` cover `X`.
* `TauCeti.DyadicSystem.Construction.NetTree.ball_subset_closedCube`: for `δ ≤ 1 / 7` and
  `z ∈ centers T k`, `B(z, δ ^ k / 3) ⊆ closedCube T k z`.
* `TauCeti.DyadicSystem.Construction.NetTree.closedCube_eq_biUnion_children`: for `δ ≤ 1 / 7`,
  `closedCube T k z` is the union of `closedCube T (k + 1) w` over the children `w` of `z`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

open Metric Set Filter

namespace TauCeti.DyadicSystem.Construction.NetTree

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- For `0 < δ < 1`, `δ ^ (k + n) → 0` as `n → ∞`. -/
private theorem tendsto_zpow_add_natCast (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (k : ℤ) :
    Tendsto (fun n : ℕ ↦ δ ^ (k + (n : ℤ))) atTop (nhds 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ δ ^ k * δ ^ n) atTop (nhds (δ ^ k * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hδ₀.le hδ₁).const_mul _
  simpa only [mul_zero, ← zpow_natCast, ← zpow_add₀ hδ₀.ne'] using h0

/-- Preliminary closed cube: closure of all descendants of `(k, z)`. -/
def closedCube (T : NetTree X δ) (k : ℤ) (z : X) : Set X :=
  closure (⋃ n : ℕ, {w ∈ centers T (k + n) | ancestor T k n w = z})

/-- `closedCube T k z` is the closure of the descendants of `(k, z)`. -/
theorem closedCube_def (T : NetTree X δ) (k : ℤ) (z : X) :
    closedCube T k z = closure (⋃ n : ℕ, {w ∈ centers T (k + n) | ancestor T k n w = z}) :=
  (rfl)

/-- The descendants of `z` lie in the closed cube of `z`: a point `w` of level `k + n` whose
`n`-step ancestor at level `k` is `z` lies in `closedCube T k z`. -/
theorem mem_closedCube_of_ancestor_eq (T : NetTree X δ) {k : ℤ} {n : ℕ} {w z : X}
    (hw : w ∈ centers T (k + n)) (h : ancestor T k n w = z) : w ∈ closedCube T k z :=
  subset_closure (mem_iUnion.2 ⟨n, hw, h⟩)

/-- Only centres have a nonempty closed cube. -/
theorem mem_centers_of_mem_closedCube (T : NetTree X δ) {k : ℤ} {x z : X}
    (hx : x ∈ closedCube T k z) : z ∈ centers T k := by
  rw [closedCube_def] at hx
  obtain ⟨w, hw⟩ := closure_nonempty_iff.1 ⟨x, hx⟩
  obtain ⟨n, hwn, rfl⟩ := mem_iUnion.1 hw
  exact ancestor_mem T k n hwn

/-- `closedCube T k z` is closed. -/
theorem isClosed_closedCube (T : NetTree X δ) (k : ℤ) (z : X) : IsClosed (closedCube T k z) :=
  isClosed_closure

/-- Level `k + (m + 1)` is the level `m` steps finer than `k + 1`. -/
private theorem mem_centers_add_succ (T : NetTree X δ) {k : ℤ} {m : ℕ} {u : X} :
    u ∈ centers T (k + (m + 1 : ℕ)) ↔ u ∈ centers T (k + 1 + m) := by
  rw [show k + ((m + 1 : ℕ) : ℤ) = k + 1 + (m : ℤ) by omega]

/-- For `δ < 1`, the preliminary closed cube `closedCube T k z` lies in the closed ball of radius
`δ ^ k / (1 - δ)` around `z`. -/
theorem closedCube_subset_closedBall (T : NetTree X δ) (hδ₁ : δ < 1) (k : ℤ) (z : X) :
    closedCube T k z ⊆ closedBall z (δ ^ k / (1 - δ)) := by
  refine closure_minimal ?_ isClosed_closedBall
  refine iUnion_subset fun n w hw ↦ ?_
  rw [mem_closedBall, ← hw.2]
  exact (dist_ancestor_lt T hδ₁ k n w).le

/-- For `δ < 1 / 2`, the preliminary closed cube `closedCube T k z` lies in the ball of radius
`2 * δ ^ k` around `z`. -/
theorem closedCube_subset_ball (T : NetTree X δ) (hδ₂ : δ < 1 / 2) (k : ℤ) (z : X) :
    closedCube T k z ⊆ ball z (2 * δ ^ k) := by
  refine (closedCube_subset_closedBall T (by linarith) k z).trans (closedBall_subset_ball ?_)
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos (zpow_pos (delta_pos T z) k) (show 0 < 1 - 2 * δ by linarith)]

/-- For `δ ≤ 1 / 7` and `z ∈ centers T k`, the ball of radius `δ ^ k / 3` around `z` misses the
preliminary closed cube of every other point `z'` at level `k`. -/
theorem disjoint_ball_closedCube (T : NetTree X δ) (hδ₇ : δ ≤ 1 / 7) {k : ℤ} {z z' : X}
    (hz : z ∈ centers T k) (hne : z' ≠ z) :
    Disjoint (ball z ((1 / 3) * δ ^ k)) (closedCube T k z') := by
  rw [Set.disjoint_left]; intro x hx hxbar
  obtain ⟨w, hw_ball, hw_desc⟩ := mem_closure_iff_nhds.1 hxbar _ (isOpen_ball.mem_nhds hx)
  obtain ⟨n, hwZ, hwanc⟩ := mem_iUnion.1 hw_desc
  exact hne (hwanc.symm.trans (ancestor_eq_of_dist_lt T hδ₇ hwZ hz (mem_ball.1 hw_ball)))

/-- For `δ < 1`, each point lies in only finitely many level-`k` preliminary closed cubes. -/
theorem finite_mem_closedCube (T : NetTree X δ) (hδ₁ : δ < 1) (k : ℤ) (x : X) :
    {z ∈ centers T k | x ∈ closedCube T k z}.Finite :=
  (finite_inter_ball T k x (δ ^ k / (1 - δ) + 1)).subset fun z ⟨hzZ, hxq⟩ ↦
    ⟨hzZ, mem_ball'.2 ((mem_closedBall.1 (closedCube_subset_closedBall T hδ₁ k z hxq)).trans_lt
      (lt_add_one _))⟩

/-- For `δ < 1`, the level-`k` preliminary closed cubes cover `X`. -/
theorem exists_mem_closedCube (T : NetTree X δ) (hδ₁ : δ < 1) (k : ℤ) (x : X) :
    ∃ z ∈ centers T k, x ∈ closedCube T k z := by
  classical
  have hδ₀ : 0 < δ := delta_pos T x
  choose w hwZ hwd using fun n : ℕ ↦ T.exists_mem_dist_lt (k + n) x
  let a : ℕ → X := fun n ↦ ancestor T k n (w n)
  have ha_sub : ∀ n, a n ∈ centers T k ∩ ball x (δ ^ k + δ ^ k / (1 - δ)) := fun n ↦ by
    refine ⟨ancestor_mem T k n (hwZ n), ?_⟩
    have hpow : δ ^ (k + (n : ℤ)) ≤ δ ^ k :=
      zpow_le_zpow_right_of_le_one₀ hδ₀ hδ₁.le (by omega)
    rw [mem_ball, dist_comm]
    linarith [hwd n, dist_ancestor_lt T hδ₁ k n (w n), dist_triangle x (w n) (a n)]
  obtain ⟨z, ⟨hzZ, -⟩, hinf⟩ := Set.infinite_univ.exists_infinite_fiber_of_mapsTo (f := a)
    (fun n _ ↦ ha_sub n) (finite_inter_ball T k x (δ ^ k + δ ^ k / (1 - δ)))
  refine ⟨z, hzZ, Metric.mem_closure_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_zpow_add_natCast hδ₀ hδ₁ k).eventually_lt_const hε)
  obtain ⟨n, ⟨-, hn_mem⟩, hnN⟩ := hinf.exists_gt N
  refine ⟨w n, mem_iUnion.2 ⟨n, hwZ n, hn_mem⟩, (hwd n).trans ?_⟩
  exact hN n hnN.le

/-- For `δ ≤ 1 / 7` and `z ∈ centers T k`, the ball of radius `δ ^ k / 3` around `z` lies in
`closedCube T k z`. -/
theorem ball_subset_closedCube (T : NetTree X δ) (hδ₇ : δ ≤ 1 / 7) {k : ℤ} {z : X}
    (hz : z ∈ centers T k) : ball z ((1 / 3) * δ ^ k) ⊆ closedCube T k z := by
  intro x hx
  obtain ⟨z', -, hxq⟩ := exists_mem_closedCube T (by linarith) k x
  by_cases h : z' = z
  · rwa [← h]
  · exact absurd hxq (Set.disjoint_left.1 (disjoint_ball_closedCube T hδ₇ hz h) hx)

/-- Every `z ∈ centers T k` lies in the closure of the union of the closed cubes of its children at
level `k + 1`. -/
private theorem mem_closure_biUnion_children (T : NetTree X δ) (hδ₇ : δ ≤ 1 / 7) {k : ℤ} {z : X}
    (hz : z ∈ centers T k) :
    z ∈ closure (⋃ w ∈ {w ∈ centers T (k + 1) | parentPt T k w = z}, closedCube T (k + 1) w) := by
  have hδ₀ : 0 < δ := delta_pos T z
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  have hmin : 0 < min ε ((1 / 3) * δ ^ k) := lt_min hε (by linarith [zpow_pos hδ₀ k])
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    ((tendsto_zpow_add_natCast hδ₀ (by linarith) (k + 1)).eventually_lt_const hmin)
  obtain ⟨hmε, hmk⟩ := lt_min_iff.1 (hm m le_rfl)
  obtain ⟨v, hvZ, hvd⟩ := T.exists_mem_dist_lt (k + 1 + m) z
  have hanc : parentPt T k (ancestor T (k + 1) m v) = z := by
    rw [← ancestor_succ']
    exact ancestor_eq_of_dist_lt T hδ₇ (T.mem_centers_add_succ.2 hvZ) hz
      (by rw [dist_comm]; exact hvd.trans hmk)
  exact ⟨v, mem_biUnion ⟨ancestor_mem T (k + 1) m hvZ, hanc⟩
    (mem_closedCube_of_ancestor_eq T hvZ rfl), hvd.trans hmε⟩

/-- For `δ ≤ 1 / 7`, `closedCube T k z` is the union of `closedCube T (k + 1) w` over the children
`w` of `z`. -/
theorem closedCube_eq_biUnion_children (T : NetTree X δ) (hδ₇ : δ ≤ 1 / 7) (k : ℤ) (z : X) :
    closedCube T k z =
      ⋃ w ∈ {w ∈ centers T (k + 1) | parentPt T k w = z}, closedCube T (k + 1) w := by
  have hfin : {w ∈ centers T (k + 1) | parentPt T k w = z}.Finite :=
    (finite_inter_ball T (k + 1) z (δ ^ k)).subset fun w ⟨hwZ, hpw⟩ ↦
      ⟨hwZ, by simpa [mem_ball, ← hpw] using dist_parentPt_lt T k w⟩
  have hclosed : IsClosed
      (⋃ w ∈ {w ∈ centers T (k + 1) | parentPt T k w = z}, closedCube T (k + 1) w) :=
    hfin.isClosed_biUnion fun w _ ↦ isClosed_closedCube T (k + 1) w
  refine subset_antisymm (closure_minimal (iUnion_subset fun n u hu ↦ ?_) hclosed)
    (iUnion₂_subset fun w hw ↦ closure_minimal (iUnion_subset fun m u hu ↦ ?_)
      (isClosed_closedCube T k z))
  · rcases n with _ | m
    · simp only [Nat.cast_zero, add_zero, ancestor_zero] at hu
      obtain ⟨huZ, rfl⟩ := hu
      exact hclosed.closure_subset (mem_closure_biUnion_children T hδ₇ huZ)
    · have huZ : u ∈ centers T (k + 1 + m) := T.mem_centers_add_succ.1 hu.1
      exact mem_biUnion ⟨ancestor_mem T (k + 1) m huZ, (ancestor_succ' T k m u).symm.trans hu.2⟩
        (mem_closedCube_of_ancestor_eq T huZ rfl)
  · exact mem_closedCube_of_ancestor_eq T (T.mem_centers_add_succ.2 hu.1)
      ((ancestor_succ' T k m u).trans ((congrArg (parentPt T k) hu.2).trans hw.2))

end TauCeti.DyadicSystem.Construction.NetTree
