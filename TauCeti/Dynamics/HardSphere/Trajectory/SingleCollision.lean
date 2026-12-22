/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Trajectory.Basic

/-!
# Hard-sphere trajectories with a single collision

Let `W` be a weakly separated state whose contact pairs form a matching and are outgoing. If the
free motion of `W` is strictly separated at the positive times of a set `J` and that of its contact
scattering `σ_M W` at the negative times of `J`, then the path that follows the free motion of
`σ_M W` before time `0` and that of `W` from time `0` on is a hard-sphere trajectory on `J`
(`TauCeti.HardSphere.isTrajectory_freeFlow_ite`). On a set of nonnegative times this is the free
motion from the outgoing state `W` (`TauCeti.HardSphere.isTrajectory_freeFlow_of_outgoing`). These
trajectories show that the notion of trajectory is not empty in the presence of contacts, and
describe the motion of two spheres.
-/

public section

open Filter MeasureTheory Set Topology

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

/-- Between the times `0` and `a`, the velocities of the free motion of `U` before time `0` and of
`V` from time `0` on are those of the side of `0` where `a` lies. -/
private theorem integral_freeFlow_ite_snd (U V : Fin N → X × EuclideanSpace ℝ (Fin d)) (a : ℝ)
    (i : Fin N) :
    IntervalIntegrable (fun r ↦ (freeFlow d X N r (if r < 0 then U else V) i).2) volume 0 a ∧
      ∫ r in 0..a, (freeFlow d X N r (if r < 0 then U else V) i).2 =
        a • ((if a < 0 then U else V) i).2 := by
  have hc : EqOn (fun _ ↦ ((if a < 0 then U else V) i).2)
      (fun r ↦ (freeFlow d X N r (if r < 0 then U else V) i).2) (uIoo 0 a) := by
    intro r hr
    have hra : r < 0 ↔ a < 0 := by
      rcases le_total 0 a with h | h
      · rw [uIoo_of_le h] at hr
        exact iff_of_false hr.1.le.not_gt h.not_gt
      · rw [uIoo_of_ge h] at hr
        exact iff_of_true hr.2 (hr.1.trans hr.2)
    simp only [freeFlow_snd, hra]
  refine ⟨intervalIntegrable_const.congr_uIoo hc, ?_⟩
  rw [← intervalIntegral.integral_congr_uIoo hc, intervalIntegral.integral_const, sub_zero]

/-- Along the free motion of `U` before time `0` and of `V` from time `0` on, where `U` and `V` have
the same positions, the positions are the time integrals of the velocities. -/
private theorem freeFlow_ite_fst_eq {U V : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, (U i).1 = (V i).1) (s t : ℝ) (i : Fin N) :
    (freeFlow d X N t (if t < 0 then U else V) i).1 =
      (freeFlow d X N s (if s < 0 then U else V) i).1 +
        cover (∫ r in s..t, (freeFlow d X N r (if r < 0 then U else V) i).2) := by
  have hx (t : ℝ) : (freeFlow d X N t (if t < 0 then U else V) i).1 =
      (V i).1 + cover (t • ((if t < 0 then U else V) i).2) := by
    rw [freeFlow_apply]
    split_ifs
    exacts [by rw [h], rfl]
  rw [hx, hx, ← intervalIntegral.integral_interval_sub_left (integral_freeFlow_ite_snd U V t i).1
    (integral_freeFlow_ite_snd U V s i).1, (integral_freeFlow_ite_snd U V t i).2,
    (integral_freeFlow_ite_snd U V s i).2, map_sub]
  abel

/-- Just after a time `t`, the free motion of `U` before time `0` and of `V` from time `0` on is the
free motion of the state of the side of `t`. -/
private theorem eventually_freeFlow_ite_nhdsGE (U V : Fin N → X × EuclideanSpace ℝ (Fin d))
    (t : ℝ) : ∀ᶠ r in 𝓝[≥] t, freeFlow d X N r (if r < 0 then U else V) =
      freeFlow d X N r (if t < 0 then U else V) := by
  rcases lt_or_ge t 0 with ht | ht
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with r (hr : r < 0)
    simp only [hr, ht, ↓reduceIte]
  · filter_upwards [self_mem_nhdsWithin] with r (hr : t ≤ r)
    simp only [(ht.trans hr).not_gt, ht.not_gt, ↓reduceIte]

/-- Just before a time `t`, the free motion of `U` before time `0` and of `V` from time `0` on is
the free motion of `U` if `t ≤ 0`, and of `V` otherwise. -/
private theorem eventually_freeFlow_ite_nhdsLT (U V : Fin N → X × EuclideanSpace ℝ (Fin d))
    (t : ℝ) : ∀ᶠ r in 𝓝[<] t, freeFlow d X N r (if t ≤ 0 then U else V) =
      freeFlow d X N r (if r < 0 then U else V) := by
  rcases le_or_gt t 0 with ht | ht
  · filter_upwards [self_mem_nhdsWithin] with r (hr : r < t)
    simp only [hr.trans_le ht, ht, ↓reduceIte]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with r (hr : 0 < r)
    simp only [hr.le.not_gt, ht.not_ge, ↓reduceIte]

/-- **A single collision is a trajectory.** Let `W` be a weakly separated state whose contact pairs
form a matching and are outgoing. If the free motion of `W` is strictly separated at the positive
times of `J`, and that of its contact scattering `σ_M W` at the negative times of `J`, then the path
that follows the latter before time `0` and the former from time `0` on is a trajectory on `J`. -/
theorem isTrajectory_freeFlow_ite (hW : W ∈ hardCoreSet ε N) (hM : IsContactMatching ε W)
    (hout : ∀ i j, s(i, j) ∈ contactPairs ε W → 0 < normalVelocity d ε W i j)
    (hneg : ∀ t ∈ J, t < 0 → freeFlow d X N t (contactScatter d ε W) ∈ openHardCoreSet ε N)
    (hpos : ∀ t ∈ J, 0 < t → freeFlow d X N t W ∈ openHardCoreSet ε N) :
    IsTrajectory d ε J fun t ↦
      freeFlow d X N t (if t < 0 then contactScatter d ε W else W) := by
  have hzero : freeFlow d X N 0 (if (0 : ℝ) < 0 then contactScatter d ε W else W) = W := by simp
  -- Away from time `0` there are no contacts.
  have hopen (t : ℝ) (ht : t ∈ J) (h0 : t ≠ 0) :
      freeFlow d X N t (if t < 0 then contactScatter d ε W else W) ∈ openHardCoreSet ε N := by
    rcases h0.lt_or_gt with h | h
    · simpa only [h, ↓reduceIte] using hneg t ht h
    · simpa only [h.le.not_gt, ↓reduceIte] using hpos t ht h
  have hpairs (t : ℝ) (ht : t ∈ J) (h0 : t ≠ 0) :
      contactPairs ε (freeFlow d X N t (if t < 0 then contactScatter d ε W else W)) = ∅ :=
    (contactPairs_eq_empty_iff_mem_openHardCoreSet
      (openHardCoreSet_subset_hardCoreSet (hopen t ht h0))).2 (hopen t ht h0)
  have hcont (V₀ : Fin N → X × EuclideanSpace ℝ (Fin d)) : Continuous fun r ↦ freeFlow d X N r V₀ :=
    (freeFlow d X N).continuous continuous_id continuous_const
  refine
    { mem_hardCoreSet := fun t ht ↦ ?_
      fst_eq_add_cover_integral := fun s _ t _ _ ↦ freeFlow_ite_fst_eq (contactScatter_fst ε W) s t
      exists_snd_eq := ⟨J ∩ {0}, inter_subset_left, fun _ _ ↦ (finite_singleton 0).subset
        (inter_subset_left.trans inter_subset_right), fun I hI hIc hIT s hs t ht i ↦ ?_⟩
      isContactMatching := fun t ht ↦ ?_
      normalVelocity_pos := fun t ht ↦ ?_
      continuousWithinAt_Ioi := fun t _ ↦ (hcont _).continuousWithinAt.congr_of_eventuallyEq
        (nhdsWithin_mono t (inter_subset_right.trans Ioi_subset_Ici_self)
          (eventually_freeFlow_ite_nhdsGE _ _ t)) rfl
      tendsto_contactScatter := fun t ht ↦ ?_ }
  · rcases eq_or_ne t 0 with rfl | h0
    exacts [by rw [hzero]; exact hW, openHardCoreSet_subset_hardCoreSet (hopen t ht h0)]
  · -- `I` avoids `0`, so it lies on one side of `0`.
    have h0 : (0 : ℝ) ∉ I := fun h ↦ disjoint_left.1 hIT h ⟨hI h, rfl⟩
    have hst : s < 0 ↔ t < 0 :=
      ⟨fun h ↦ not_le.1 fun h' ↦ h0 (hIc.out hs ht ⟨h.le, h'⟩),
        fun h ↦ not_le.1 fun h' ↦ h0 (hIc.out ht hs ⟨h.le, h'⟩)⟩
    simp only [freeFlow_snd, hst]
  · rcases eq_or_ne t 0 with rfl | h0
    exacts [by rw [hzero]; exact hM,
      isContactMatching_of_subsingleton (hpairs t ht h0 ▸ subsingleton_empty)]
  · rcases eq_or_ne t 0 with rfl | h0
    exacts [by rw [hzero]; exact hout, fun i j hij ↦ by simp [hpairs t ht h0] at hij]
  · have hlim := (((hcont _).tendsto t).mono_left nhdsWithin_le_nhds).congr'
      (nhdsWithin_mono t (inter_subset_right (s := J))
        (eventually_freeFlow_ite_nhdsLT (contactScatter d ε W) W t))
    convert hlim using 2
    rcases eq_or_ne t 0 with rfl | h0
    · simp
    · rw [contactScatter_of_contactPairs_eq_empty (hpairs t ht h0)]
      rcases h0.lt_or_gt with h | h
      · simp only [h, h.le, ↓reduceIte]
      · simp only [h.le.not_gt, h.not_ge, ↓reduceIte]

end TauCeti.HardSphere
