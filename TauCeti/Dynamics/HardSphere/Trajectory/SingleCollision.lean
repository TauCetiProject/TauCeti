/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Trajectory.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Dynamics.HardSphere.Configurations.Contact.SignedScatter
import TauCeti.Dynamics.HardSphere.FreeFlow.Euclidean
import TauCeti.Order.Interval.Set.UnorderedInterval

/-!
# Hard-sphere trajectories with a single collision

Let `W` be a weakly separated state whose contact pairs form a matching and are outgoing. If the
free motion of `W` is strictly separated at the positive times of a set `J` and that of its contact
scattering `σ_M W` at the negative times of `J`, then the path that follows the free motion of
`σ_M W` before time `0` and that of `W` from time `0` on is a hard-sphere trajectory on `J`
(`TauCeti.HardSphere.isTrajectory_freeFlow_ite`). So there are trajectories with
contacts. For two spheres in `ℝᵈ` in outgoing contact the separation holds at all times
(`TauCeti.HardSphere.isTrajectory_freeFlow_ite_fin_two`).
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureTheory.MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] {ε : ℝ} {J : Set ℝ}
  {W : Fin N → X × EuclideanSpace ℝ (Fin d)}

/-- The velocities of the free motion of `U` before time `0` and of `V` from time `0` on are
interval integrable between `0` and `a`, and their integral is `a` times the velocity of `U` if
`a < 0`, and of `V` otherwise. -/
private theorem integral_freeFlow_ite_snd (U V : Fin N → X × EuclideanSpace ℝ (Fin d)) (a : ℝ)
    (i : Fin N) :
    IntervalIntegrable (fun r ↦ (freeFlow d X N r (if r < 0 then U else V) i).2) volume 0 a ∧
      ∫ r in 0..a, (freeFlow d X N r (if r < 0 then U else V) i).2 =
        a • ((if a < 0 then U else V) i).2 := by
  have hc : EqOn (fun _ ↦ ((if a < 0 then U else V) i).2)
      (fun r ↦ (freeFlow d X N r (if r < 0 then U else V) i).2) (uIoo 0 a) := by
    intro r hr
    simp only [freeFlow_snd, lt_iff_lt_of_mem_uIoo hr]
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

/-- Along the free motion of `U` before time `0` and of `V` from time `0` on, the velocities are
constant on every order-connected set of times that avoids `0`. -/
private theorem freeFlow_ite_snd_eq (U V : Fin N → X × EuclideanSpace ℝ (Fin d)) {I : Set ℝ}
    (hI : I.OrdConnected) (h0 : (0 : ℝ) ∉ I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (i : Fin N) :
    (freeFlow d X N s (if s < 0 then U else V) i).2 =
      (freeFlow d X N t (if t < 0 then U else V) i).2 := by
  have hst : s < 0 ↔ t < 0 :=
    ⟨fun h ↦ not_le.1 fun h' ↦ h0 (hI.out hs ht ⟨h.le, h'⟩),
      fun h ↦ not_le.1 fun h' ↦ h0 (hI.out ht hs ⟨h.le, h'⟩)⟩
  simp only [freeFlow_snd, hst]

/-- If the free motion of `U` is strictly separated at the negative times of `J`, and that of `V` at
the positive ones, then the motion along `U` before time `0` and along `V` from time `0` on is
strictly separated at the nonzero times of `J`. -/
private theorem freeFlow_ite_mem_openHardCoreSet {U V : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hneg : ∀ t ∈ J, t < 0 → freeFlow d X N t U ∈ openHardCoreSet ε N)
    (hpos : ∀ t ∈ J, 0 < t → freeFlow d X N t V ∈ openHardCoreSet ε N) {t : ℝ} (ht : t ∈ J)
    (h0 : t ≠ 0) : freeFlow d X N t (if t < 0 then U else V) ∈ openHardCoreSet ε N := by
  rcases h0.lt_or_gt with h | h
  · simpa only [h, ↓reduceIte] using hneg t ht h
  · simpa only [h.le.not_gt, ↓reduceIte] using hpos t ht h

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
      freeFlow d X N t (if t < 0 then contactScatter d ε W else W) ∈ openHardCoreSet ε N :=
    freeFlow_ite_mem_openHardCoreSet hneg hpos ht h0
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
        (inter_subset_left.trans inter_subset_right), fun I hI hIc hIT s hs t ht i ↦
        freeFlow_ite_snd_eq _ _ hIc (fun h ↦ disjoint_left.1 hIT h ⟨hI h, rfl⟩) hs ht i⟩
      isContactMatching := fun t ht ↦ ?_
      normalVelocity_pos := fun t ht ↦ ?_
      continuousWithinAt_Ioi := fun t _ ↦ (hcont _).continuousWithinAt.congr_of_eventuallyEq
        (nhdsWithin_mono t (inter_subset_right.trans Ioi_subset_Ici_self)
          (eventually_freeFlow_ite_nhdsGE _ _ t)) rfl
      tendsto_contactScatter := fun t ht ↦ ?_ }
  · rcases eq_or_ne t 0 with rfl | h0
    exacts [by rw [hzero]; exact hW, openHardCoreSet_subset_hardCoreSet (hopen t ht h0)]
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

/-- **The collision of two spheres in Euclidean space.** Let `W` be a state of two spheres at
distance `ε` whose relative position and velocity have a positive inner product. The path that
follows the free motion of the contact scattering of `W` before time `0` and that of `W` from time
`0` on is a trajectory on `ℝ`. -/
theorem isTrajectory_freeFlow_ite_fin_two
    {W : Fin 2 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hW : ‖(W 0).1 - (W 1).1‖ = ε)
    (hout : 0 < inner ℝ ((W 0).1 - (W 1).1) ((W 0).2 - (W 1).2)) :
    IsTrajectory d ε univ fun t ↦
      freeFlow d (EuclideanSpace ℝ (Fin d)) 2 t (if t < 0 then contactScatter d ε W else W) := by
  have hε : 0 < ε := hW ▸ norm_pos_iff.2 fun h ↦ by simp [h] at hout
  have hmem : s(0, 1) ∈ contactPairs ε W :=
    mk_mem_contactPairs.2 ⟨by decide, (dist_eq_norm _ _).trans hW⟩
  have hn : 0 < normalVelocity d ε W 0 1 := by
    rw [normalVelocity_euclidean]
    positivity
  refine isTrajectory_freeFlow_ite (mem_hardCoreSet_two_iff.2 hW.ge)
    (isContactMatching_fin_two ε W) (fun i j hij ↦ ?_) (fun t _ ht ↦ ?_) fun t _ ht ↦ ?_
  · have hne := (mk_mem_contactPairs.1 hij).1
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hne, hn, normalVelocity_swap (d := d) ε W 0 1 ▸ hn, absurd rfl hne]
  · have hn' := normalVelocity_contactScatter (d := d) (isContactMatching_fin_two ε W) hmem
    rw [normalVelocity_euclidean, normalVelocity_euclidean] at hn'
    rw [freeFlow_mem_openHardCoreSet_two_iff]
    simp only [contactScatter_fst] at hn' ⊢
    refine hW.symm.trans_lt (norm_lt_norm_add_smul_of_mul_inner_pos (mul_pos_of_neg_of_neg ht ?_))
    have : 0 < ε⁻¹ := inv_pos.2 hε
    nlinarith
  · exact (freeFlow_mem_openHardCoreSet_two_iff t).2
      (hW.symm.trans_lt (norm_lt_norm_add_smul_of_mul_inner_pos (mul_pos ht hout)))

end TauCeti.HardSphere
