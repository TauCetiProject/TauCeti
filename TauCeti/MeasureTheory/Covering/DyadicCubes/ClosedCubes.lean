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
of the `DyadicSystem` are built. The results are stated for the scale `scale = 1 / 8`.

## Main results

* `TauCeti.DyadicSystem.Construction.NetTree.closedCube_subset_ball`: `closedCube T k z` lies in
  `B(z, 2 * scale ^ k)`.
* `TauCeti.DyadicSystem.Construction.NetTree.exists_mem_closedCube`: the closed cubes of level `k`
  cover `X`.
* `TauCeti.DyadicSystem.Construction.NetTree.ball_subset_closedCube`: for `z ∈ centers T k`,
  `B(z, scale ^ k / 3) ⊆ closedCube T k z`.
* `TauCeti.DyadicSystem.Construction.NetTree.closedCube_eq_biUnion_children`:
  `closedCube T k z` is the union of `closedCube T (k + 1) w` over the children `w` of `z`.

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

public section

open Metric Set Filter

namespace TauCeti.DyadicSystem.Construction

/-- The scale `1 / 8` of the nets from which the dyadic cubes are built. -/
noncomputable def scale : ℝ := 1 / 8

/-- The scale is `1 / 8`. -/
theorem scale_eq : scale = 1 / 8 :=
  (rfl)

/-- The scale is positive. -/
theorem scale_pos : (0 : ℝ) < scale := by rw [scale_eq]; norm_num

/-- The scale is less than `1`. -/
theorem scale_lt_one : scale < (1 : ℝ) := by rw [scale_eq]; norm_num

namespace NetTree

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- `scale ^ (k + n) → 0` as `n → ∞`. -/
private theorem tendsto_scale_zpow_add (k : ℤ) :
    Tendsto (fun n : ℕ ↦ scale ^ (k + (n : ℤ))) atTop (nhds 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ scale ^ k * scale ^ n) atTop (nhds (scale ^ k * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one scale_pos.le scale_lt_one).const_mul _
  simpa only [mul_zero, ← zpow_natCast, ← zpow_add₀ scale_pos.ne'] using h0

/-- For the scale `1 / 8`, the ancestor bound `scale ^ k / (1 - scale)` is `(8 / 7) * scale ^ k`. -/
private theorem scale_zpow_div_one_sub (k : ℤ) :
    scale ^ k / (1 - scale) = (8 / 7 : ℝ) * scale ^ k := by
  rw [div_eq_mul_inv, mul_comm, scale_eq]; norm_num

/-- Preliminary closed cube: closure of all descendants of `(k, z)`. -/
def closedCube (T : NetTree X δ) (k : ℤ) (z : X) : Set X :=
  closure (⋃ n : ℕ, {w ∈ centers T (k + n) | ancestor T k n w = z})

/-- `closedCube T k z` is the closure of the descendants of `(k, z)`. -/
theorem closedCube_def (T : NetTree X δ) (k : ℤ) (z : X) :
    closedCube T k z = closure (⋃ n : ℕ, {w ∈ centers T (k + n) | ancestor T k n w = z}) :=
  (rfl)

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

/-- The preliminary closed cube `closedCube T k z` lies in the closed ball of radius
`(8 / 7) * scale ^ k` around `z`. -/
theorem closedCube_subset_closedBall (T : NetTree X scale) (k : ℤ) (z : X) :
    closedCube T k z ⊆ closedBall z ((8 / 7 : ℝ) * scale ^ k) := by
  refine closure_minimal ?_ isClosed_closedBall
  refine iUnion_subset fun n w hw ↦ ?_
  rw [mem_closedBall, ← hw.2, ← scale_zpow_div_one_sub]
  exact (dist_ancestor_lt T scale_lt_one k n w).le

/-- The preliminary closed cube `closedCube T k z` lies in the ball of radius
`2 * scale ^ k` around `z`. -/
theorem closedCube_subset_ball (T : NetTree X scale) (k : ℤ) (z : X) :
    closedCube T k z ⊆ ball z (2 * scale ^ k) :=
  (closedCube_subset_closedBall T k z).trans
    (closedBall_subset_ball (by linarith [zpow_pos scale_pos k]))

/-- For `z ∈ centers T k`, the ball of radius `scale ^ k / 3` around `z` misses the preliminary
closed cube of every other point `z'` at level `k`. -/
theorem disjoint_ball_closedCube (T : NetTree X scale) {k : ℤ} {z z' : X} (hz : z ∈ centers T k)
    (hne : z' ≠ z) : Disjoint (ball z ((1 / 3) * scale ^ k)) (closedCube T k z') := by
  rw [Set.disjoint_left]; intro x hx hxbar
  obtain ⟨w, hw_ball, hw_desc⟩ := mem_closure_iff_nhds.1 hxbar _ (isOpen_ball.mem_nhds hx)
  obtain ⟨n, hwZ, hwanc⟩ := mem_iUnion.1 hw_desc
  exact hne (hwanc.symm.trans
    (ancestor_eq_of_dist_lt T (by rw [scale_eq]; norm_num) hwZ hz (mem_ball.1 hw_ball)))

/-- Each point lies in only finitely many level-`k` preliminary closed cubes. -/
theorem finite_mem_closedCube (T : NetTree X scale) (k : ℤ) (x : X) :
    {z ∈ centers T k | x ∈ closedCube T k z}.Finite :=
  (finite_inter_ball T k x (2 * scale ^ k)).subset
    fun z ⟨hzZ, hxq⟩ ↦
      ⟨hzZ, by simpa [mem_ball, dist_comm] using closedCube_subset_ball T k z hxq⟩

/-- The level-`k` preliminary closed cubes cover `X`. -/
theorem exists_mem_closedCube (T : NetTree X scale) (k : ℤ) (x : X) :
    ∃ z ∈ centers T k, x ∈ closedCube T k z := by
  classical
  choose w hwZ hwd using fun n : ℕ ↦ T.exists_mem_dist_lt (k + n) x
  let a : ℕ → X := fun n ↦ ancestor T k n (w n)
  have ha_sub : ∀ n, a n ∈ centers T k ∩ ball x (3 * scale ^ k) := fun n ↦ by
    refine ⟨ancestor_mem T k n (hwZ n), ?_⟩
    have hpow : scale ^ (k + (n : ℕ)) ≤ scale ^ k :=
      zpow_le_zpow_right_of_le_one₀ scale_pos scale_lt_one.le (by omega)
    rw [mem_ball, dist_comm]
    have hanc := dist_ancestor_lt T scale_lt_one k n (w n)
    rw [scale_zpow_div_one_sub] at hanc
    linarith [hwd n, hanc, dist_triangle x (w n) (a n), zpow_pos scale_pos k]
  obtain ⟨z, ⟨hzZ, -⟩, hinf⟩ := Set.infinite_univ.exists_infinite_fiber_of_mapsTo (f := a)
    (fun n _ ↦ ha_sub n) (finite_inter_ball T k x (3 * scale ^ k))
  refine ⟨z, hzZ, Metric.mem_closure_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_scale_zpow_add k).eventually_lt_const hε)
  obtain ⟨n, ⟨-, hn_mem⟩, hnN⟩ := hinf.exists_gt N
  refine ⟨w n, mem_iUnion.2 ⟨n, hwZ n, hn_mem⟩, (hwd n).trans ?_⟩
  exact hN n hnN.le

/-- For `z ∈ centers T k`, the ball of radius `scale ^ k / 3` around `z` lies in
`closedCube T k z`. -/
theorem ball_subset_closedCube (T : NetTree X scale) {k : ℤ} {z : X} (hz : z ∈ centers T k) :
    ball z ((1 / 3) * scale ^ k) ⊆ closedCube T k z := by
  intro x hx
  obtain ⟨z', -, hxq⟩ := exists_mem_closedCube T k x
  by_cases h : z' = z
  · rwa [← h]
  · exact absurd hxq (Set.disjoint_left.1 (disjoint_ball_closedCube T hz h) hx)

/-- Every `z ∈ centers k` lies in the closure of the descendants of its children at level
`k + 1`. -/
private theorem mem_closure_children_descendants (T : NetTree X scale) {k : ℤ} {z : X}
    (hz : z ∈ centers T k) :
    z ∈ closure (⋃ w ∈ {w ∈ centers T (k + 1) | parentPt T k w = z},
      ⋃ m : ℕ, {u ∈ centers T (k + 1 + m) | ancestor T (k + 1) m u = w}) := by
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  have hδ : 0 < min ε ((1 / 3) * scale ^ k) := lt_min hε (by linarith [zpow_pos scale_pos k])
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    ((tendsto_scale_zpow_add (k + 1)).eventually_lt_const hδ)
  obtain ⟨hmε, hmk⟩ := lt_min_iff.1 (hm m le_rfl)
  obtain ⟨v, hvZ, hvd⟩ := T.exists_mem_dist_lt (k + 1 + m) z
  have hanc : parentPt T k (ancestor T (k + 1) m v) = z := by
    rw [← ancestor_succ']
    exact ancestor_eq_of_dist_lt T (by rw [scale_eq]; norm_num)
      (T.mem_centers_add_succ.2 hvZ) hz
      (by rw [dist_comm]; exact hvd.trans hmk)
  exact ⟨v, mem_biUnion ⟨ancestor_mem T (k + 1) m hvZ, hanc⟩
    (mem_iUnion.2 ⟨m, hvZ, rfl⟩), hvd.trans hmε⟩

/-- `closedCube T k z` is the union of `closedCube T (k + 1) w` over the children `w` of
`z`. -/
theorem closedCube_eq_biUnion_children (T : NetTree X scale) (k : ℤ) (z : X) :
    closedCube T k z =
      ⋃ w ∈ {w ∈ centers T (k + 1) | parentPt T k w = z}, closedCube T (k + 1) w := by
  set C : Set X := {w ∈ centers T (k + 1) | parentPt T k w = z}
  have hC_fin : C.Finite :=
    (finite_inter_ball T (k + 1) z (scale ^ k)).subset
      fun w ⟨hwZ, hpw⟩ ↦
        ⟨hwZ, by simpa [mem_ball, ← hpw] using dist_parentPt_lt T k w⟩
  have hcl : (⋃ w ∈ C, closedCube T (k + 1) w) =
      closure
        (⋃ w ∈ C, ⋃ m : ℕ, {u ∈ centers T (k + 1 + m) | ancestor T (k + 1) m u = w}) :=
    (hC_fin.closure_biUnion
      (f := fun w ↦
        ⋃ m : ℕ, {u ∈ centers T (k + 1 + m) | ancestor T (k + 1) m u = w})).symm
  rw [hcl]
  refine subset_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · refine iUnion_subset fun n u hu ↦ ?_
    rcases n with _ | m
    · simp only [Nat.cast_zero, add_zero, ancestor_zero] at hu
      exact hu.2 ▸ mem_closure_children_descendants T (hu.2 ▸ hu.1)
    · have huZ : u ∈ centers T (k + 1 + m) := T.mem_centers_add_succ.1 hu.1
      have hanc : parentPt T k (ancestor T (k + 1) m u) = z :=
        (ancestor_succ' T k m u).symm.trans hu.2
      exact subset_closure (mem_biUnion ⟨ancestor_mem T (k + 1) m huZ, hanc⟩
        (mem_iUnion.2 ⟨m, huZ, rfl⟩))
  · refine iUnion₂_subset fun w hw ↦ iUnion_subset fun m u hu ↦
      mem_iUnion.2 ⟨m + 1, T.mem_centers_add_succ.2 hu.1, ?_⟩
    exact (ancestor_succ' T k m u).trans ((congrArg (parentPt T k) hu.2).trans hw.2)

end TauCeti.DyadicSystem.Construction.NetTree

