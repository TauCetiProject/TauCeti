/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Trajectory.Basic
import TauCeti.Dynamics.HardSphere.Configurations.Contact.SignedScatter
import TauCeti.Dynamics.HardSphere.Trajectory.Gluing
import TauCeti.Dynamics.HardSphere.Trajectory.Symmetries

/-!
# Hard-sphere trajectories with a single collision

Let `W` be a weakly separated state whose contact pairs form a matching and are outgoing. If the
free motion of `W` is strictly separated at positive times and that of its contact scattering
`σ_M W` at negative times, then the path that follows the free motion of `σ_M W` before time `0` and
that of `W` from time `0` on is a hard-sphere trajectory
(`TauCeti.HardSphere.isTrajectory_ite_freeFlow`). Free motion from the outgoing state `W`
(`TauCeti.HardSphere.isTrajectory_freeFlow_of_outgoing`) and free motion into the contact
(`TauCeti.HardSphere.isTrajectory_freeFlow_contactScatter`) are its two halves. These trajectories
show that the notion of trajectory is not empty in the presence of contacts, and describe the motion
of two spheres.
-/

public section

open Filter Set

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureTheory.MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] {ε : ℝ} {J : Set ℝ}
  {W : Fin N → X × EuclideanSpace ℝ (Fin d)}

/-- **Free motion from an outgoing contact state**: if the contact pairs of `W` form a matching and
are outgoing, and the free motion of `W` is strictly separated at the positive times of `J`, it is a
trajectory on a set `J` of nonnegative times. -/
theorem isTrajectory_freeFlow_of_outgoing (hJ : J ⊆ Ici 0) (hW : W ∈ hardCoreSet ε N)
    (hM : IsContactMatching ε W)
    (hout : ∀ i j, s(i, j) ∈ contactPairs ε W → 0 < normalVelocity d ε W i j)
    (h : ∀ t ∈ J, 0 < t → freeFlow d X N t W ∈ openHardCoreSet ε N) :
    IsTrajectory d ε J fun t ↦ freeFlow d X N t W := by
  have hpos : IsTrajectory d ε (J ∩ Ioi 0) fun t ↦ freeFlow d X N t W :=
    isTrajectory_freeFlow fun t ht ↦ h t ht.1 ht.2
  have hcont : Continuous fun t ↦ freeFlow d X N t W :=
    (freeFlow d X N).continuous continuous_id continuous_const
  have hcase : ∀ t ∈ J, t = 0 ∨ t ∈ J ∩ Ioi 0 := fun t ht ↦
    (hJ ht : (0 : ℝ) ≤ t).eq_or_lt.imp Eq.symm fun h ↦ ⟨ht, h⟩
  refine
    { mem_hardCoreSet := fun t ht ↦ ?_
      fst_eq_add_cover_integral := fun s _ t _ _ i ↦ ?_
      exists_snd_eq := ⟨∅, empty_subset _, fun _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ i ↦ by
        simp only [freeFlow_snd]⟩
      isContactMatching := fun t ht ↦ ?_
      normalVelocity_pos := fun t ht ↦ ?_
      continuousWithinAt_Ioi := fun t _ ↦ hcont.continuousWithinAt
      tendsto_contactScatter := fun t ht ↦ ?_ }
  · rcases hcase t ht with rfl | ht
    exacts [by simpa only [Flow.map_zero_apply] using hW, hpos.mem_hardCoreSet t ht]
  · simp only [freeFlow_apply, intervalIntegral.integral_const, add_assoc, ← map_add, ← add_smul,
      add_sub_cancel]
  · rcases hcase t ht with rfl | ht
    exacts [by simpa only [Flow.map_zero_apply] using hM, hpos.isContactMatching t ht]
  · rcases hcase t ht with rfl | ht
    exacts [by simpa only [Flow.map_zero_apply] using hout, hpos.normalVelocity_pos t ht]
  · rcases hcase t ht with rfl | ht'
    · -- There are no times of `J` before `0`.
      have : J ∩ Iio 0 = ∅ := by
        ext r
        simp only [mem_inter_iff, mem_Iio, mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun hr ↦ hJ hr
      rw [this, nhdsWithin_empty]
      exact tendsto_bot
    · rw [contactScatter_of_contactPairs_eq_empty
        ((contactPairs_eq_empty_iff_mem_openHardCoreSet (hpos.mem_hardCoreSet t ht')).2
          (h t ht ht'.2))]
      exact hcont.continuousAt.continuousWithinAt.tendsto

/-- **Free motion into a contact**: if the contact pairs of `W` form a matching and are outgoing,
and the free motion of its contact scattering `σ_M W` is strictly separated at the negative times of
an order-connected set `J` of nonpositive times, then this motion before time `0`, with the state
`W` at time `0`, is a trajectory on `J`. -/
theorem isTrajectory_freeFlow_contactScatter (hJ : J.OrdConnected) (hJ₀ : J ⊆ Iic 0)
    (hW : W ∈ hardCoreSet ε N) (hM : IsContactMatching ε W)
    (hout : ∀ i j, s(i, j) ∈ contactPairs ε W → 0 < normalVelocity d ε W i j)
    (h : ∀ t ∈ J, t < 0 → freeFlow d X N t (contactScatter d ε W) ∈ openHardCoreSet ε N) :
    IsTrajectory d ε J fun t ↦
      if t < 0 then freeFlow d X N t (contactScatter d ε W) else W := by
  -- This is the time reversal of the free motion from the reversed state `ℛ W`, which is outgoing.
  have hflow (t : ℝ) : freeFlow d X N t (contactScatter d ε W) =
      negVelocities (freeFlow d X N (-t) (reversal d ε W)) := by
    rw [reversal_eq_negVelocities_comp, Function.comp_apply]
    funext i
    simp
  have hpairs : contactPairs ε (reversal d ε W) = contactPairs ε W :=
    contactPairs_congr fun i ↦ reversal_fst ε W i
  have hR : IsTrajectory d ε (Neg.neg ⁻¹' J) fun t ↦ freeFlow d X N t (reversal d ε W) := by
    refine isTrajectory_freeFlow_of_outgoing (fun t ht ↦ neg_nonpos.1 (hJ₀ ht)) (by simpa using hW)
      ((isContactMatching_congr fun i ↦ reversal_fst ε W i).2 hM) (fun i j hij ↦ ?_)
      fun t ht ht₀ ↦ ?_
    · rw [hpairs] at hij
      rw [normalVelocity_reversal, normalVelocity_contactScatter hM hij, neg_neg]
      exact hout i j hij
    · have h' := h (-t) ht (neg_lt_zero.2 ht₀)
      rwa [hflow, neg_neg, ← mem_preimage, preimage_negVelocities_openHardCoreSet] at h'
  have h' := hR.reversal (hJ.preimage_anti fun _ _ h ↦ neg_le_neg h)
  rw [← preimage_comp, neg_comp_neg, preimage_id] at h'
  refine h'.congr hJ fun t ht ↦ ?_
  rcases (hJ₀ ht : t ≤ 0).eq_or_lt with rfl | ht₀
  · simp
  · have hopen := h t ht ht₀
    have hempty := (contactPairs_eq_empty_iff_mem_openHardCoreSet
      (openHardCoreSet_subset_hardCoreSet hopen)).2 hopen
    rw [hflow, contactPairs_negVelocities] at hempty
    simp only [ht₀, ↓reduceIte, hflow]
    exact (congrFun (reversal_eq_negVelocities_comp ε) _).trans
      (congrArg negVelocities (contactScatter_of_contactPairs_eq_empty hempty))

/-- **A single collision is a trajectory.** Let `W` be a weakly separated state whose contact pairs
form a matching and are outgoing. If the free motion of `W` is strictly separated at the positive
times of an order-connected `J`, and that of its contact scattering `σ_M W` at the negative times of
`J`, then the path that follows the latter before time `0` and the former from time `0` on is a
trajectory on `J`. -/
theorem isTrajectory_ite_freeFlow (hJ : J.OrdConnected) (hW : W ∈ hardCoreSet ε N)
    (hM : IsContactMatching ε W)
    (hout : ∀ i j, s(i, j) ∈ contactPairs ε W → 0 < normalVelocity d ε W i j)
    (hneg : ∀ t ∈ J, t < 0 → freeFlow d X N t (contactScatter d ε W) ∈ openHardCoreSet ε N)
    (hpos : ∀ t ∈ J, 0 < t → freeFlow d X N t W ∈ openHardCoreSet ε N) :
    IsTrajectory d ε J fun t ↦
      freeFlow d X N t (if t < 0 then contactScatter d ε W else W) := by
  refine isTrajectory_of_Iic_of_Ici (b := 0) hJ ?_ ?_
  · refine (isTrajectory_freeFlow_contactScatter
      (hJ.inter ordConnected_Iic) inter_subset_right hW hM hout
      fun t ht ↦ hneg t ht.1).congr (hJ.inter ordConnected_Iic) fun t ht ↦ ?_
    rcases (ht.2 : t ≤ 0).eq_or_lt with rfl | ht₀
    · simp
    · simp [ht₀]
  · refine (isTrajectory_freeFlow_of_outgoing (J := J ∩ Ici 0) inter_subset_right hW hM hout
      fun t ht ↦ hpos t ht.1).congr (hJ.inter ordConnected_Ici) fun t ht ↦ ?_
    simp [(ht.2 : (0 : ℝ) ≤ t).not_gt]

end TauCeti.HardSphere
