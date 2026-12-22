/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Trajectory.LeftContinuous
import TauCeti.Dynamics.HardSphere.Trajectory.SingleCollision
import TauCeti.Dynamics.HardSphere.Trajectory.Symmetries
import TauCeti.Dynamics.HardSphere.Trajectory.Gluing
import TauCeti.Dynamics.HardSphere.Trajectory.Uniqueness

/-!
# Examples: the trajectory of a head-on collision

Two spheres of diameter `ε = 1` in `ℝᵈ`, at `2e` and `0` at time `0` for a unit vector `e`, with
velocities `−e` and `0`, collide at time `1` and exchange their velocities
(`TauCeti.Examples.HardSphere.headOn`).

* **A trajectory with a collision.** This motion is a hard-sphere trajectory on `ℝ`
  (`TauCeti.Examples.HardSphere.isTrajectory_headOn`), and the spheres are at contact at time `1`
  only (`TauCeti.Examples.HardSphere.contactPairs_headOn_nonempty_iff`).
* **Gluing.** A trajectory on `[0, 2]` from the initial state of this motion and a trajectory on
  `[1, 3]` with the same state at time `1` glue to a trajectory on `[0, 3]`, which ends at the
  positions `e` and `−2e` (`TauCeti.Examples.HardSphere.glue_headOn`).
* **Time reversal.** The reversed motion is at `e` and `−2e` with velocities `0` and `e` at time
  `−3`, and at `2e` and `0` with velocities `e` and `0` at time `0`
  (`TauCeti.Examples.HardSphere.reversal_headOn`).
* **Boost.** Boosted by `e` it is the collision, still at time `1`, of a sphere at rest at `2e` with
  a sphere of velocity `e` (`TauCeti.Examples.HardSphere.boost_headOn`).
* **Non-example.** Changing the sign of the velocities without the contact scattering does not
  reverse a trajectory: `t ↦ (X(−t), −V(−t))` has an incoming contact at time `−1`, so it is not a
  trajectory but a left-continuous one
  (`TauCeti.Examples.HardSphere.negVelocities_headOn`).
* **The left-continuous convention.** The incoming path of the collision has the velocities `−e`,
  `0` up to and including time `1`, and `0`, `−e` after it
  (`TauCeti.Examples.HardSphere.contactScatter_headOn`).
* **Only the times of `J` count.** A path of one sphere that stays at `0`, with recorded velocity
  `u` before time `0` and `0` from then on, is a trajectory on `[0, 1]`, and its incoming state at
  time `0` has velocity `0` (`TauCeti.Examples.HardSphere.isTrajectory_outside`).
-/

public section

noncomputable section

namespace TauCeti.Examples.HardSphere

open Set TauCeti.HardSphere FlatPositionSpace _root_.HardSphere

variable {d : ℕ} {e : EuclideanSpace ℝ (Fin d)}

/-- The motion of two spheres of diameter `1` that start at `2e` and `0` with velocities `−e` and
`0`, for a unit vector `e`: at time `1` they collide and exchange their velocities. -/
def headOn (e : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  if t < 1 then ![((2 - t) • e, -e), (0, 0)] else ![(e, 0), ((1 - t) • e, -e)]

theorem headOn_of_lt {t : ℝ} (ht : t < 1) : headOn e t = ![((2 - t) • e, -e), (0, 0)] := by
  simp [headOn, ht]

theorem headOn_of_ge {t : ℝ} (ht : 1 ≤ t) : headOn e t = ![(e, 0), ((1 - t) • e, -e)] := by
  simp [headOn, ht.not_gt]

/-- The state at the collision time: positions `e` and `0`, velocities `0` and `−e`. -/
theorem headOn_one : headOn e 1 = ![(e, 0), (0, -e)] := by
  simp [headOn_of_ge le_rfl]

/-- Membership in the hard-core sets of two spheres is a condition on one distance. -/
private theorem mem_openHardCoreSet_two_iff
    {Z : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    Z ∈ openHardCoreSet 1 2 ↔ 1 < ‖(Z 0).1 - (Z 1).1‖ := by
  rw [mem_openHardCoreSet_iff_norm]
  refine ⟨fun h ↦ h (by decide), fun h i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, h, by simpa [norm_sub_rev] using h, absurd rfl hij]

private theorem contactPairs_headOn_one (he : ‖e‖ = 1) :
    contactPairs 1 (headOn e 1) = {s(0, 1)} := by
  ext p
  induction p using Sym2.ind with
  | mk i j =>
    rw [mk_mem_contactPairs, mem_singleton_iff, headOn_one]
    fin_cases i <;> fin_cases j <;> simp [dist_eq_norm, Sym2.eq_swap, he]

private theorem isContactMatching_headOn_one (he : ‖e‖ = 1) :
    IsContactMatching 1 (headOn e 1) :=
  isContactMatching_of_subsingleton (contactPairs_headOn_one he ▸ subsingleton_singleton)

private theorem normalVelocity_headOn_one (he : ‖e‖ = 1) :
    normalVelocity d 1 (headOn e 1) 0 1 = 1 := by
  simp [normalVelocity_def, headOn_one, he]

/-- The contact scattering of the state at the collision time gives the velocities `−e` and `0` of
the spheres before the collision. -/
theorem contactScatter_headOn_one (he : ‖e‖ = 1) :
    contactScatter d 1 (headOn e 1) = ![(e, -e), (0, 0)] := by
  have h := contactScatter_pair (d := d) (isContactMatching_headOn_one he)
    (i := 0) (j := 1) (by rw [contactPairs_headOn_one he]; exact mem_singleton _)
  have hν : contactNormal d 1 (headOn e 1 0).1 (headOn e 1 1).1 = e := by simp [headOn_one]
  rw [hν, scatter_apply] at h
  simp only [headOn_one, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, neg_neg,
    real_inner_self_eq_norm_sq, he, one_pow, one_smul, neg_add_cancel, Prod.mk.injEq] at h
  rw [headOn_one]
  refine funext (Fin.forall_fin_two.2 ⟨Prod.ext ?_ h.1, Prod.ext ?_ h.2⟩) <;>
    rw [contactScatter_fst] <;> rfl

/-- **Check: the head-on collision is a trajectory on `ℝ`.** -/
theorem isTrajectory_headOn (he : ‖e‖ = 1) : IsTrajectory d 1 univ (headOn e) := by
  have hW : headOn e 1 ∈ hardCoreSet 1 2 := by
    rw [mem_hardCoreSet_iff_norm, headOn_one]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have h := isTrajectory_freeFlow_ite (J := univ) (d := d) (ε := 1) hW
    (isContactMatching_headOn_one he) (fun i j hij ↦ ?_) (fun t _ ht ↦ ?_) (fun t _ ht ↦ ?_)
  · have h' := h.comp_add_right (-1)
    rw [preimage_univ] at h'
    convert h' using 1
    funext t
    rcases lt_or_ge t 1 with ht | ht
    · rw [ite_eq_left (by linarith), contactScatter_headOn_one he, headOn_of_lt ht]
      refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · simp only [freeFlow_apply, Matrix.cons_val_zero, cover_euclidean]
        refine Prod.ext ?_ rfl
        module
      · simp
    · rw [ite_eq_right (by linarith), headOn_one, headOn_of_ge ht]
      refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · simp
      · simp only [freeFlow_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, cover_euclidean]
        refine Prod.ext ?_ rfl
        module
  · -- The contact is outgoing.
    have hij' := contactPairs_headOn_one he ▸ hij
    rcases Sym2.eq_iff.1 (mem_singleton_iff.1 hij') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [normalVelocity_headOn_one he]
      exact one_pos
    · rw [normalVelocity_swap, normalVelocity_headOn_one he]
      exact one_pos
  · -- Before the collision the distance is `1 − t`.
    rw [mem_openHardCoreSet_two_iff, contactScatter_headOn_one he]
    have : e + t • -e = (1 - t) • e := by module
    simp only [freeFlow_apply, Matrix.cons_val_zero, Matrix.cons_val_one, cover_euclidean,
      smul_zero, add_zero, sub_zero, this, norm_smul, he, mul_one, Real.norm_eq_abs]
    exact (by linarith : 1 < 1 - t).trans_le (le_abs_self _)
  · -- After the collision the distance is `1 + t`.
    rw [mem_openHardCoreSet_two_iff, headOn_one]
    have : e - t • -e = (1 + t) • e := by module
    simp only [freeFlow_apply, Matrix.cons_val_zero, Matrix.cons_val_one, cover_euclidean,
      smul_zero, add_zero, zero_add, this, norm_smul, he, mul_one, Real.norm_eq_abs]
    exact (by linarith : 1 < 1 + t).trans_le (le_abs_self _)

/-- **Check: the spheres are at contact at time `1` only.** -/
theorem contactPairs_headOn_nonempty_iff (he : ‖e‖ = 1) {t : ℝ} :
    (contactPairs 1 (headOn e t)).Nonempty ↔ t = 1 := by
  refine ⟨fun h ↦ by_contra fun ht ↦ ?_, ?_⟩
  · refine h.ne_empty ((contactPairs_eq_empty_iff_mem_openHardCoreSet
      ((isTrajectory_headOn he).mem_hardCoreSet t (mem_univ t))).2 ?_)
    rw [mem_openHardCoreSet_two_iff]
    rcases lt_or_gt_of_ne ht with ht | ht
    · simp only [headOn_of_lt ht, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, norm_smul,
        he, mul_one, Real.norm_eq_abs]
      exact (by linarith : 1 < 2 - t).trans_le (le_abs_self _)
    · have : e - (1 - t) • e = t • e := by module
      simp only [headOn_of_ge ht.le, Matrix.cons_val_zero, Matrix.cons_val_one, this, norm_smul,
        he, mul_one, Real.norm_eq_abs]
      exact ht.trans_le (le_abs_self _)
  · rintro rfl
    rw [contactPairs_headOn_one he]
    exact singleton_nonempty _

/-- **Check: gluing at the head-on collision.** Let `γ` be a trajectory on `[0, 2]` with the state
of the head-on collision at time `0`, and `γ'` a trajectory on `[1, 3]` with the state of `γ` at
time `1`. The two glue at time `1` to a trajectory on `[0, 3]`, which ends at the positions `e` and
`−2e` with velocities `0` and `−e`. -/
theorem glue_headOn (he : ‖e‖ = 1)
    {γ γ' : ℝ → Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hγ : IsTrajectory d 1 (Icc 0 2) γ) (hγ' : IsTrajectory d 1 (Icc 1 3) γ')
    (h₀ : γ 0 = headOn e 0) (h₁ : γ 1 = γ' 1) :
    IsTrajectory d 1 (Icc 0 3) (fun t ↦ if t ≤ 1 then γ t else γ' t) ∧
      γ' 3 = ![(e, 0), ((-2 : ℝ) • e, -e)] := by
  have hglue := (hγ.mono (Icc_subset_Icc_right one_le_two)).glue hγ' h₁
  refine ⟨hglue, ?_⟩
  have h := hglue.eqOn ordConnected_Icc ((isTrajectory_headOn he).mono (subset_univ _))
    (show (0 : ℝ) ∈ Icc 0 3 by norm_num) (by simpa using h₀)
    (show (3 : ℝ) ∈ Icc 0 3 by norm_num)
  rw [headOn_of_ge (by norm_num : (1 : ℝ) ≤ 3)] at h
  norm_num at h ⊢
  exact h

/-- **Check: the reversed head-on collision** is a trajectory on `ℝ`, at the positions `e`, `−2e`
with velocities `0`, `e` at time `−3`, and at the positions `2e`, `0` with velocities `e`, `0` at
time `0`. -/
theorem reversal_headOn (he : ‖e‖ = 1) :
    IsTrajectory d 1 univ (fun t ↦ reversal d 1 (headOn e (-t))) ∧
      reversal d 1 (headOn e (- -3)) = ![(e, 0), ((-2 : ℝ) • e, e)] ∧
      reversal d 1 (headOn e (-0)) = ![((2 : ℝ) • e, e), (0, 0)] := by
  have hempty {t : ℝ} (ht : t ≠ 1) : contactPairs 1 (headOn e t) = ∅ :=
    not_nonempty_iff_eq_empty.1 ((contactPairs_headOn_nonempty_iff he).not.2 ht)
  refine ⟨(isTrajectory_headOn he).reversal ordConnected_univ, ?_, ?_⟩
  · rw [neg_neg, reversal_eq_negVelocities_comp, Function.comp_apply,
      contactScatter_of_contactPairs_eq_empty (hempty (by norm_num)), headOn_of_ge (by norm_num)]
    refine funext (Fin.forall_fin_two.2 ⟨by simp, ?_⟩)
    norm_num
  · rw [neg_zero, reversal_eq_negVelocities_comp, Function.comp_apply,
      contactScatter_of_contactPairs_eq_empty (hempty zero_ne_one), headOn_of_lt zero_lt_one]
    exact funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)

/-- **Check: the head-on collision boosted by `e`** is a trajectory on `ℝ`. Before time `1` the
first sphere is at rest at `2e` and the second one is at `t e` with velocity `e`; from time `1` on
the first sphere is at `(1 + t) e` with velocity `e` and the second one is at rest at `e`. -/
theorem boost_headOn (he : ‖e‖ = 1) :
    IsTrajectory d 1 univ (fun t ↦
        if t < 1 then ![((2 : ℝ) • e, 0), (t • e, e)] else ![((1 + t) • e, e), (e, 0)]) := by
  convert (isTrajectory_headOn he).boost ordConnected_univ e using 1
  funext t
  rcases lt_or_ge t 1 with ht | ht
  · rw [headOn_of_lt ht, ite_eq_left ht]
    refine funext (Fin.forall_fin_two.2 ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩) <;>
      simp only [translatePositions_apply, boostVelocities_apply, cover_euclidean,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> module
  · rw [headOn_of_ge ht, ite_eq_right ht.not_gt]
    refine funext (Fin.forall_fin_two.2 ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩) <;>
      simp only [translatePositions_apply, boostVelocities_apply, cover_euclidean,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> module

/-- **Non-example: the naive time reversal** `t ↦ (X(−t), −V(−t))` of the head-on collision is not a
trajectory, since its contact at time `−1` is incoming. It is a left-continuous trajectory. -/
theorem negVelocities_headOn (he : ‖e‖ = 1) :
    ¬ IsTrajectory d 1 univ (fun t ↦ negVelocities (headOn e (-t))) ∧
      IsLeftContinuousTrajectory d 1 univ (fun t ↦ negVelocities (headOn e (-t))) := by
  refine ⟨fun h ↦ ?_, (isTrajectory_headOn he).negVelocities_comp_neg⟩
  have hpos := h.normalVelocity_pos (-1) (mem_univ _) 0 1 (by
    rw [neg_neg, contactPairs_congr (Z' := headOn e 1) fun i ↦ by rw [negVelocities_apply],
      contactPairs_headOn_one he]
    exact mem_singleton _)
  rw [neg_neg, normalVelocity_def] at hpos
  simp [headOn_one, he] at hpos
  linarith

/-- **Check: the left-continuous convention at the head-on collision.** The path `t ↦ σ_M Z(t)` is a
left-continuous trajectory with the incoming velocities `−e`, `0` up to and including the collision
time `1`, and the velocities `0`, `−e` after it. -/
theorem contactScatter_headOn (he : ‖e‖ = 1) :
    IsLeftContinuousTrajectory d 1 univ (fun t ↦ contactScatter d 1 (headOn e t)) ∧
      ∀ t, contactScatter d 1 (headOn e t) =
        if t ≤ 1 then ![((2 - t) • e, -e), (0, 0)] else ![(e, 0), ((1 - t) • e, -e)] := by
  refine ⟨(isTrajectory_headOn he).isLeftContinuousTrajectory_contactScatter ordConnected_univ,
    fun t ↦ ?_⟩
  rcases eq_or_ne t 1 with rfl | ht
  · rw [contactScatter_headOn_one he]
    norm_num
  · rw [contactScatter_of_contactPairs_eq_empty
      (not_nonempty_iff_eq_empty.1 ((contactPairs_headOn_nonempty_iff he).not.2 ht))]
    simp only [headOn, ht.le_iff_lt]

/-- **Check: only the values at the times of `J` count.** One sphere is at `0` for all times, with
recorded velocity `0` from time `0` on and `u` before. This is a trajectory on `[0, 1]`,
and its incoming state at time `0` has velocity `0`, not the left limit `u` of the velocities at
times outside `[0, 1]`. -/
theorem isTrajectory_outside (u : EuclideanSpace ℝ (Fin d)) :
    let Z : ℝ → Fin 1 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun t _ ↦ (0, if t < 0 then u else 0)
    IsTrajectory d 1 (Icc 0 1) Z ∧ contactScatter d 1 (Z 0) 0 = (0, 0) := by
  intro Z
  have h : IsTrajectory d 1 (Icc 0 1) fun t ↦ freeFlow d (EuclideanSpace ℝ (Fin d)) 1 t (Z 0) :=
    isTrajectory_freeFlow fun t _ ↦ by
      rw [mem_openHardCoreSet_iff_norm]
      exact fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  refine ⟨h.congr ordConnected_Icc fun t ht ↦ funext fun i ↦ ?_, ?_⟩
  · simp [Z, ht.1.not_gt]
  · have h0 : contactPairs (1 : ℝ) (Z 0) = ∅ := by
      ext p
      induction p using Sym2.ind with
      | mk i j => simp [mk_mem_contactPairs, Subsingleton.elim i j]
    rw [contactScatter_of_contactPairs_eq_empty h0]
    simp [Z]

end TauCeti.Examples.HardSphere
