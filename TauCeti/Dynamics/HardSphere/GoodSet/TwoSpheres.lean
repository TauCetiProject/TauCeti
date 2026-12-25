/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.GoodSet.Breakdown
public import TauCeti.Dynamics.HardSphere.TwoBody.Collision.Time
import Mathlib.Tactic.FinCases
import TauCeti.Dynamics.HardSphere.Configurations.Contact.SignedScatter
import TauCeti.Dynamics.HardSphere.FreeFlow.Euclidean
import TauCeti.Dynamics.HardSphere.Trajectory.SingleCollision

/-!
# The good configurations of two hard spheres in Euclidean space

Two hard spheres of diameter `ε ≥ 0` in Euclidean space with relative position `a` and relative
velocity `u` are a good configuration if and only if they do not overlap, `ε ≤ ‖a‖`, a contact is
outgoing, and the line `a + t u` is not tangent to the sphere of radius `ε`
(`TauCeti.HardSphere.mem_goodSet_two_iff`). The tangency may lie in the past or in the future. In
terms of the reduced discriminant `D` of `TauCeti.HardSphere.collisionDiscriminant`, the line is
tangent when `u ≠ 0` and `D = 0`; for a tangency at a time in `[0, s]` this is
`TauCeti.HardSphere.HasGrazingBy`. A tangency in the future makes the dynamics break down
(`TauCeti.HardSphere.breaksDown_of_collisionDiscriminant_eq_zero`).

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1 (the pathological trajectories).
-/

public section

open Filter Set Topology

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {d : ℕ} {ε : ℝ} {Z W : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}

private theorem fst_sub_freeFlow (t : ℝ) :
    (freeFlow d (EuclideanSpace ℝ (Fin d)) 2 t Z 0).1 -
      (freeFlow d (EuclideanSpace ℝ (Fin d)) 2 t Z 1).1 =
        (Z 0).1 - (Z 1).1 + t • ((Z 0).2 - (Z 1).2) := by
  simp only [freeFlow_euclidean_apply]
  module

private theorem freeFlow_mem_openHardCoreSet_iff (t : ℝ) :
    freeFlow d (EuclideanSpace ℝ (Fin d)) 2 t Z ∈ openHardCoreSet ε 2 ↔
      ε < ‖(Z 0).1 - (Z 1).1 + t • ((Z 0).2 - (Z 1).2)‖ := by
  rw [mem_openHardCoreSet_two_iff, fst_sub_freeFlow]

/-- Two spheres with an outgoing contact follow the trajectory with this collision at time `0`. -/
private theorem isTrajectory_of_outgoing (hε : 0 < ε) (hW : ‖(W 0).1 - (W 1).1‖ = ε)
    (hout : 0 < inner ℝ ((W 0).1 - (W 1).1) ((W 0).2 - (W 1).2)) :
    IsTrajectory d ε univ fun t ↦
      freeFlow d (EuclideanSpace ℝ (Fin d)) 2 t (if t < 0 then contactScatter d ε W else W) := by
  have hmem : s(0, 1) ∈ contactPairs ε W :=
    mk_mem_contactPairs.2 ⟨by decide, (dist_eq_norm _ _).trans hW⟩
  have hn : 0 < normalVelocity d ε W 0 1 := by
    rw [normalVelocity_euclidean]
    positivity
  -- A state in contact moves freely without contact at the times with the sign of `⟪a, v⟫`.
  have key {a v : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = ε) {t : ℝ} (ht : 0 < t * inner ℝ a v) :
      ε < ‖a + t • v‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [norm_add_smul_sq_real_inner, ha]
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖v‖)]
  refine isTrajectory_freeFlow_ite (mem_hardCoreSet_two_iff.2 hW.ge)
    (isContactMatching_fin_two ε W) (fun i j hij ↦ ?_) (fun t _ ht ↦ ?_) fun t _ ht ↦ ?_
  · have hne := (mk_mem_contactPairs.1 hij).1
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hne, hn, normalVelocity_swap (d := d) ε W 0 1 ▸ hn, absurd rfl hne]
  · have hn' := normalVelocity_contactScatter (d := d) (isContactMatching_fin_two ε W) hmem
    rw [normalVelocity_euclidean, normalVelocity_euclidean] at hn'
    rw [freeFlow_mem_openHardCoreSet_iff]
    simp only [contactScatter_fst] at hn' ⊢
    refine key hW (mul_pos_of_neg_of_neg ht ?_)
    have : 0 < ε⁻¹ := inv_pos.2 hε
    nlinarith
  · exact (freeFlow_mem_openHardCoreSet_iff t).2 (key hW (mul_pos ht hout))

/-- **A grazing contact in the future.** The dynamics of two spheres of diameter `ε ≥ 0` in
Euclidean space breaks down if the reduced discriminant of their relative motion vanishes and the
time of tangency is positive. -/
theorem breaksDown_of_collisionDiscriminant_eq_zero (hε : 0 ≤ ε)
    (hD : collisionDiscriminant ε ((Z 0).1 - (Z 1).1) ((Z 0).2 - (Z 1).2) = 0)
    (hT : 0 < collisionTime ε ((Z 0).1 - (Z 1).1) ((Z 0).2 - (Z 1).2)) : BreaksDown d ε Z := by
  have hu : (Z 0).2 - (Z 1).2 ≠ 0 := fun h ↦ by simp [h, collisionTime_def] at hT
  set a := (Z 0).1 - (Z 1).1
  set u := (Z 0).2 - (Z 1).2
  set T := collisionTime ε a u
  have hin : inner ℝ (a + T • u) u = 0 := by
    rw [← collisionPoint_def, inner_collisionPoint_velocity ε a hu, hD, Real.sqrt_zero, neg_zero]
  have hnorm : ‖a + T • u‖ = ε := by
    rw [← collisionPoint_def, norm_collisionPoint hε hu hD.ge]
  refine breaksDown_iff.2 ⟨T, hT, fun t ↦ freeFlow d _ 2 t Z, by simp, fun b hb ↦
    isTrajectory_freeFlow fun t ht ↦ (freeFlow_mem_openHardCoreSet_iff t).2 ?_,
    .inr ⟨_, ((freeFlow d (EuclideanSpace ℝ (Fin d)) 2).continuous continuous_id
      continuous_const).tendsto T |>.mono_left nhdsWithin_le_nhds, .inr ⟨0, 1, ?_, ?_⟩⟩⟩
  · refine lt_norm_add_smul_of_collisionDiscriminant_lt ?_
    rw [hD]
    exact sq_pos_iff.2 fun h ↦ (ht.2.trans_lt hb).ne
      ((strictMono_inner_add_smul_self_right a (norm_ne_zero_iff.2 hu)).injective
        (h.trans hin.symm))
  · exact mk_mem_contactPairs.2 ⟨by decide, by rw [dist_eq_norm, id, fst_sub_freeFlow, hnorm]⟩
  · rw [normalVelocity_euclidean, id, fst_sub_freeFlow, freeFlow_snd, freeFlow_snd, hin, mul_zero]

/-- The reversal of two spheres that are not in contact negates the velocities. -/
private theorem reversal_two (ha : ε ≤ ‖(Z 0).1 - (Z 1).1‖) (h : ‖(Z 0).1 - (Z 1).1‖ ≠ ε) :
    reversal d ε Z = negVelocities Z :=
  reversal_eq_negVelocities_of_contactPairs_eq_empty
    ((contactPairs_eq_empty_iff_mem_openHardCoreSet (mem_hardCoreSet_two_iff.2 ha)).2
      (mem_openHardCoreSet_two_iff.2 (ha.lt_of_ne' h)))

/-- Two spheres that move apart are good, unless their line of motion is tangent. -/
private theorem mem_goodSet_two_of_inner_pos (hε : 0 ≤ ε) (ha : ε ≤ ‖(Z 0).1 - (Z 1).1‖)
    (hi : 0 < inner ℝ ((Z 0).1 - (Z 1).1) ((Z 0).2 - (Z 1).2))
    (hD : 0 < collisionDiscriminant ε ((Z 0).1 - (Z 1).1) ((Z 0).2 - (Z 1).2)) :
    Z ∈ goodSet ε 2 := by
  set a := (Z 0).1 - (Z 1).1
  set u := (Z 0).2 - (Z 1).2
  have hε' : 0 < ε := by
    -- Two points do not have a positive discriminant, by the Cauchy–Schwarz inequality.
    refine hε.lt_of_ne fun h0 ↦ hD.not_ge ?_
    rw [collisionDiscriminant_def, ← h0]
    nlinarith [real_inner_mul_inner_self_le a u, real_inner_self_eq_norm_sq a,
      real_inner_self_eq_norm_sq u]
  -- The last contact was at the time `-T`.
  set T := collisionTime ε a (-u)
  have hu : -u ≠ 0 := neg_ne_zero.2 (ne_zero_of_collisionDiscriminant_pos hD)
  have hD' : 0 < collisionDiscriminant ε a (-u) := by rwa [collisionDiscriminant_neg_velocity]
  have hT : 0 ≤ T := collisionTime_nonneg hε ha (by rw [inner_neg_right]; linarith)
  set W := freeFlow d (EuclideanSpace ℝ (Fin d)) 2 (-T) Z
  have hWa : (W 0).1 - (W 1).1 = collisionPoint ε a (-u) := by
    rw [fst_sub_freeFlow, collisionPoint_def, smul_neg, neg_smul]
  have hWu : (W 0).2 - (W 1).2 = u := by rw [freeFlow_snd, freeFlow_snd]
  have hγ := isTrajectory_of_outgoing (W := W) hε'
    (by rw [hWa, norm_collisionPoint hε hu hD'.le]) (by
      have h := inner_collisionPoint_velocity ε a hu
      rw [inner_neg_right, neg_inj] at h
      rw [hWa, hWu, h]
      exact Real.sqrt_pos.2 hD')
  have h := hγ.mem_goodSet T
  simp only [hT.not_gt, ↓reduceIte] at h
  rwa [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply] at h

private theorem negVelocities_snd_sub (Z : Fin 2 → EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d)) :
    (negVelocities Z 0).2 - (negVelocities Z 1).2 = -((Z 0).2 - (Z 1).2) := by
  simp only [negVelocities_apply]
  abel

/-- The line of relative motion of a good configuration of two spheres is not tangent. -/
private theorem collisionDiscriminant_ne_zero_of_mem_goodSet (hε : 0 ≤ ε) (hZ : Z ∈ goodSet ε 2)
    (hout : ‖(Z 0).1 - (Z 1).1‖ = ε → 0 < inner ℝ ((Z 0).1 - (Z 1).1) ((Z 0).2 - (Z 1).2))
    (hu : (Z 0).2 - (Z 1).2 ≠ 0) :
    collisionDiscriminant ε ((Z 0).1 - (Z 1).1) ((Z 0).2 - (Z 1).2) ≠ 0 := by
  intro hD
  rcases lt_trichotomy (collisionTime ε ((Z 0).1 - (Z 1).1) ((Z 0).2 - (Z 1).2)) 0 with
    hT | hT | hT
  · -- The grazing contact lies in the past: the reversed motion breaks down.
    have hne : ‖(Z 0).1 - (Z 1).1‖ ≠ ε := by
      intro h
      have := hout h
      rw [collisionDiscriminant_eq_inner_sq_of_norm_eq h] at hD
      exact this.ne' (pow_eq_zero_iff two_ne_zero |>.1 hD)
    refine not_breaksDown_of_mem_goodSet (reversal_mem_goodSet_iff.2 hZ) ?_
    rw [reversal_two (mem_hardCoreSet_two_iff.1 (goodSet_subset_hardCoreSet hZ)) hne]
    refine breaksDown_of_collisionDiscriminant_eq_zero hε ?_ ?_
    · rw [negVelocities_snd_sub, collisionDiscriminant_neg_velocity]
      simpa only [negVelocities_apply] using hD
    · rw [negVelocities_snd_sub, collisionTime_neg_velocity]
      simp only [negVelocities_apply]
      rw [collisionTime_def, hD, Real.sqrt_zero, sub_zero, neg_div] at hT
      rw [hD, Real.sqrt_zero, sub_zero]
      linarith
  · -- The contact at time `0` is not grazing.
    have h1 := inner_collisionPoint_velocity ε ((Z 0).1 - (Z 1).1) hu
    have h2 := norm_collisionPoint hε hu hD.ge
    rw [collisionPoint_eq_self_of_collisionTime_eq_zero hT] at h1 h2
    rw [hD, Real.sqrt_zero, neg_zero] at h1
    exact (hout h2).ne' h1
  · exact not_breaksDown_of_mem_goodSet hZ
      (breaksDown_of_collisionDiscriminant_eq_zero hε hD hT)

/-- Two spheres that do not overlap, whose contact is outgoing and whose line of relative motion is
not tangent, are a good configuration. -/
private theorem mem_goodSet_two (hε : 0 ≤ ε) (ha : ε ≤ ‖(Z 0).1 - (Z 1).1‖)
    (hout : ‖(Z 0).1 - (Z 1).1‖ = ε → 0 < inner ℝ ((Z 0).1 - (Z 1).1) ((Z 0).2 - (Z 1).2))
    (hD : ¬ ((Z 0).2 - (Z 1).2 ≠ 0 ∧
      collisionDiscriminant ε ((Z 0).1 - (Z 1).1) ((Z 0).2 - (Z 1).2) = 0)) :
    Z ∈ goodSet ε 2 := by
  have hfree (h : ∀ t : ℝ, ε < ‖(Z 0).1 - (Z 1).1 + t • ((Z 0).2 - (Z 1).2)‖) :
      Z ∈ goodSet ε 2 := mem_goodSet_iff.2 ⟨_, isTrajectory_freeFlow fun t _ ↦
        (freeFlow_mem_openHardCoreSet_iff t).2 (h t), Flow.map_zero_apply _ Z⟩
  by_cases hu : (Z 0).2 - (Z 1).2 = 0
  · refine hfree fun t ↦ ?_
    rw [hu, smul_zero, add_zero]
    exact ha.lt_of_ne fun h ↦ by simpa [hu] using hout h.symm
  rcases lt_trichotomy
    (collisionDiscriminant ε ((Z 0).1 - (Z 1).1) ((Z 0).2 - (Z 1).2)) 0 with hD' | hD' | hD'
  · exact hfree fun t ↦ lt_norm_add_smul_of_collisionDiscriminant_lt (hD'.trans_le (sq_nonneg _))
  · exact absurd ⟨hu, hD'⟩ hD
  rcases lt_trichotomy (inner ℝ ((Z 0).1 - (Z 1).1) ((Z 0).2 - (Z 1).2)) 0 with hi | hi | hi
  · -- The spheres approach: reverse the motion.
    have hne : ‖(Z 0).1 - (Z 1).1‖ ≠ ε := fun h ↦ hi.not_gt (hout h)
    rw [← reversal_mem_goodSet_iff, reversal_two ha hne]
    refine mem_goodSet_two_of_inner_pos hε ?_ ?_ ?_
    · simpa only [negVelocities_apply] using ha
    · rw [negVelocities_snd_sub, inner_neg_right]
      simpa only [negVelocities_apply, neg_pos] using hi
    · rw [negVelocities_snd_sub, collisionDiscriminant_neg_velocity]
      simpa only [negVelocities_apply] using hD'
  · -- An orthogonal motion from outside the sphere has no positive discriminant.
    rw [collisionDiscriminant_def, hi] at hD'
    have := mul_nonneg (sq_nonneg ‖(Z 0).2 - (Z 1).2‖)
      (sub_nonneg.2 (pow_le_pow_left₀ hε ha 2))
    linarith
  · exact mem_goodSet_two_of_inner_pos hε ha hi hD'

/-- **The good configurations of two hard spheres** of diameter `ε ≥ 0` in Euclidean space: the
spheres do not overlap, a contact is outgoing, and the line of their relative motion is not tangent
to the sphere of radius `ε`. -/
theorem mem_goodSet_two_iff (hε : 0 ≤ ε) :
    Z ∈ goodSet ε 2 ↔ ε ≤ ‖(Z 0).1 - (Z 1).1‖ ∧
      (‖(Z 0).1 - (Z 1).1‖ = ε → 0 < inner ℝ ((Z 0).1 - (Z 1).1) ((Z 0).2 - (Z 1).2)) ∧
      ¬ ((Z 0).2 - (Z 1).2 ≠ 0 ∧
        collisionDiscriminant ε ((Z 0).1 - (Z 1).1) ((Z 0).2 - (Z 1).2) = 0) := by
  constructor
  · intro hZ
    have hout (h : ‖(Z 0).1 - (Z 1).1‖ = ε) :
        0 < inner ℝ ((Z 0).1 - (Z 1).1) ((Z 0).2 - (Z 1).2) := by
      have := normalVelocity_pos_of_mem_goodSet hZ
        (mk_mem_contactPairs.2 ⟨by decide, (dist_eq_norm _ _).trans h⟩)
      rw [normalVelocity_euclidean] at this
      exact pos_of_mul_pos_right this (inv_nonneg.2 hε)
    refine ⟨mem_hardCoreSet_two_iff.1 (goodSet_subset_hardCoreSet hZ), hout, ?_⟩
    exact fun h ↦ collisionDiscriminant_ne_zero_of_mem_goodSet hε hZ hout h.1 h.2
  · exact fun ⟨ha, hout, hD⟩ ↦ mem_goodSet_two hε ha hout hD

end TauCeti.HardSphere
