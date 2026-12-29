/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Trajectory.Basic
import TauCeti.Dynamics.HardSphere.Configurations.Contact.SignedScatter

/-!
# Symmetries of hard-sphere trajectories

Hard-sphere trajectories (`TauCeti.HardSphere.IsTrajectory`) are carried to trajectories, for every
diameter `ε`, by

* translations of time, `t ↦ Z(t + c)` (`TauCeti.HardSphere.IsTrajectory.comp_add_right`);
* time reversal, `t ↦ ℛ(Z(−t))`, with the reversal `ℛ(X, V) = (X, −σ_M V)`, on an order-connected
  set of times (`TauCeti.HardSphere.IsTrajectory.reversal`);
* relabelling of the particles (`TauCeti.HardSphere.IsTrajectory.comp_perm`);
* common translations of the positions (`TauCeti.HardSphere.IsTrajectory.translatePositions`);
* Galilean boosts, `(X(t), V(t)) ↦ (X(t) + π(t c), V(t) + c)`, on an order-connected set of times
  (`TauCeti.HardSphere.IsTrajectory.boost`).

Time reversal exchanges the right-continuity of the velocities with the condition on their left
limits. It needs the contact scattering `σ_M` in `ℛ`: at a contact the velocities `−V` are incoming.
On an order-connected set of times, `σ_M` fixes the state of a trajectory away from finitely many
times in every bounded interval
(`TauCeti.HardSphere.IsTrajectory.finite_contactScatter_ne_inter_Icc`), so there `ℛ`
changes the sign of the velocities. Reversing the time and the velocities alone keeps the positions
the time integrals of the velocities (`TauCeti.HardSphere.negVelocities_comp_neg_fst_eq`) and the
velocities piecewise constant (`TauCeti.HardSphere.exists_negVelocities_comp_neg_snd_eq`).

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1 (the hard-sphere dynamics).
* T. Bodineau, I. Gallagher, L. Saint-Raymond, S. Simonella, *Statistical dynamics of a hard
  sphere gas: fluctuating Boltzmann equation and large deviations*, Ann. Math. 198 (2023), §1.1.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] {ε : ℝ} {J : Set ℝ}
  {Z : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d)}

/-! ### Translations of time -/

/-- **Translation of time**: if `Z` is a trajectory on `J`, then `t ↦ Z(t + c)` is a trajectory on
the translated set of times `{t | t + c ∈ J}`. -/
theorem IsTrajectory.comp_add_right (hZ : IsTrajectory d ε J Z) (c : ℝ) :
    IsTrajectory d ε ((· + c) ⁻¹' J) fun t ↦ Z (t + c) where
  mem_hardCoreSet t ht := hZ.mem_hardCoreSet (t + c) ht
  fst_eq_add_cover_integral s hs t ht hst i := by
    rw [hZ.fst_eq_add_cover_integral (s + c) hs (t + c) ht (by gcongr) i,
      intervalIntegral.integral_comp_add_right fun r ↦ (Z r i).2]
  exists_snd_eq := by
    obtain ⟨T, hTJ, hTfin, hT⟩ := hZ.exists_snd_eq
    refine ⟨(· + c) ⁻¹' T, preimage_mono hTJ, fun a b ↦ ?_, fun I hI hIc hIT s hs t ht ↦ ?_⟩
    · refine ((hTfin (a + c) (b + c)).preimage (add_left_injective c).injOn).subset ?_
      exact fun t ht ↦ ⟨ht.1, add_le_add_left ht.2.1 c, add_le_add_left ht.2.2 c⟩
    · have hmem {r : ℝ} : r + c ∈ (· - c) ⁻¹' I ↔ r ∈ I := by simp
      refine hT ((· - c) ⁻¹' I) (fun r hr ↦ ?_)
        (hIc.preimage_mono fun _ _ h ↦ sub_le_sub_right h c)
        (disjoint_left.2 fun r hr hrT ↦ disjoint_left.1 hIT hr ?_) _ (hmem.2 hs) _ (hmem.2 ht)
      · simpa using hI hr
      · simpa using hrT
  isContactMatching t ht := hZ.isContactMatching (t + c) ht
  normalVelocity_pos t ht := hZ.normalVelocity_pos (t + c) ht
  continuousWithinAt_Ioi t ht :=
    (hZ.continuousWithinAt_Ioi (t + c) ht).comp (f := (· + c))
      (continuous_add_const c).continuousWithinAt fun _ hr ↦ ⟨hr.1, add_lt_add_left hr.2 c⟩
  tendsto_contactScatter t ht :=
    (hZ.tendsto_contactScatter (t + c) ht).comp
      ((continuous_add_const c).continuousWithinAt.tendsto_nhdsWithin
        fun _ hr ↦ ⟨hr.1, add_lt_add_left hr.2 c⟩)

/-! ### Relabelling and Galilean symmetries -/

/-- **Relabelling the particles** of a trajectory by a permutation gives a trajectory. -/
theorem IsTrajectory.comp_perm (hZ : IsTrajectory d ε J Z) (e : Equiv.Perm (Fin N)) :
    IsTrajectory d ε J fun t ↦ Z t ∘ e := by
  have hcont : Continuous fun W : Fin N → X × EuclideanSpace ℝ (Fin d) ↦ W ∘ e := by fun_prop
  exact
    { mem_hardCoreSet := fun t ht ↦ (comp_mem_hardCoreSet_iff e _).2 (hZ.mem_hardCoreSet t ht)
      fst_eq_add_cover_integral := fun s hs t ht hst i ↦
        hZ.fst_eq_add_cover_integral s hs t ht hst (e i)
      exists_snd_eq := by
        obtain ⟨T, hTJ, hTfin, hT⟩ := hZ.exists_snd_eq
        exact ⟨T, hTJ, hTfin, fun I hI hIc hIT s hs t ht i ↦ hT I hI hIc hIT s hs t ht (e i)⟩
      isContactMatching := fun t ht ↦ (hZ.isContactMatching t ht).comp e
      normalVelocity_pos := fun t ht i j hij ↦ by
        rw [normalVelocity_comp]
        refine hZ.normalVelocity_pos t ht _ _ ?_
        simpa only [mk_mem_contactPairs, Function.comp_apply, e.injective.ne_iff] using hij
      continuousWithinAt_Ioi := fun t ht ↦
        hcont.continuousAt.comp_continuousWithinAt (hZ.continuousWithinAt_Ioi t ht)
      tendsto_contactScatter := fun t ht ↦ by
        rw [contactScatter_comp]
        exact (hcont.tendsto _).comp (hZ.tendsto_contactScatter t ht) }

/-- **Translating all positions** of a trajectory by a common vector gives a trajectory. -/
theorem IsTrajectory.translatePositions (hZ : IsTrajectory d ε J Z) (y : X) :
    IsTrajectory d ε J fun t ↦ HardSphere.translatePositions y (Z t) := by
  have hcont := continuous_translatePositions (N := N) (V := EuclideanSpace ℝ (Fin d)) y
  exact
    { mem_hardCoreSet := fun t ht ↦
        (translatePositions_mem_hardCoreSet_iff y _).2 (hZ.mem_hardCoreSet t ht)
      fst_eq_add_cover_integral := fun s hs t ht hst i ↦ by
        simp only [translatePositions_apply]
        rw [hZ.fst_eq_add_cover_integral s hs t ht hst i, add_right_comm]
      exists_snd_eq := by simpa only [translatePositions_apply] using hZ.exists_snd_eq
      isContactMatching := fun t ht ↦
        (isContactMatching_translatePositions y _).2 (hZ.isContactMatching t ht)
      normalVelocity_pos := fun t ht i j hij ↦ by
        rw [normalVelocity_translatePositions]
        exact hZ.normalVelocity_pos t ht i j (contactPairs_translatePositions ε y (Z t) ▸ hij)
      continuousWithinAt_Ioi := fun t ht ↦
        hcont.continuousAt.comp_continuousWithinAt (hZ.continuousWithinAt_Ioi t ht)
      tendsto_contactScatter := fun t ht ↦ by
        rw [contactScatter_translatePositions]
        exact (hcont.tendsto _).comp (hZ.tendsto_contactScatter t ht) }

/-- **Galilean boosts**: if `(X(t), V(t))` is a trajectory on an order-connected `J`, then so is
`(X(t) + π(t c), V(t) + c)`, for every velocity `c`. -/
theorem IsTrajectory.boost (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected)
    (c : EuclideanSpace ℝ (Fin d)) :
    IsTrajectory d ε J fun t ↦
      HardSphere.translatePositions (cover (t • c)) (boostVelocities c (Z t)) := by
  have hcover := (lipschitzWith_cover (d := d) (X := X)).continuous
  have hcont : Continuous fun p : ℝ × (Fin N → X × EuclideanSpace ℝ (Fin d)) ↦
      HardSphere.translatePositions (cover (p.1 • c)) (boostVelocities c p.2) :=
    continuous_pi fun i ↦ by
      simp only [translatePositions_apply, boostVelocities_apply]
      fun_prop
  -- The boosted path converges with the path, jointly in time and state.
  have hlim {l : Filter ℝ} {t : ℝ} {W : Fin N → X × EuclideanSpace ℝ (Fin d)} (hl : l ≤ 𝓝 t)
      (h : Tendsto Z l (𝓝 W)) :
      Tendsto (fun r ↦ HardSphere.translatePositions (cover (r • c)) (boostVelocities c (Z r))) l
        (𝓝 (HardSphere.translatePositions (cover (t • c)) (boostVelocities c W))) :=
    (hcont.tendsto (t, W)).comp ((tendsto_id'.2 hl).prodMk_nhds h)
  exact
    { mem_hardCoreSet := fun t ht ↦ (translatePositions_mem_hardCoreSet_iff _ _).2
        ((boostVelocities_mem_hardCoreSet_iff c _).2 (hZ.mem_hardCoreSet t ht))
      fst_eq_add_cover_integral := fun s hs t ht hst i ↦ by
        simp only [translatePositions_apply, boostVelocities_apply]
        rw [intervalIntegral.integral_add (hZ.intervalIntegrable_snd hJ hs ht i)
          intervalIntegrable_const, intervalIntegral.integral_const, sub_smul, map_add, map_sub,
          hZ.fst_eq_add_cover_integral s hs t ht hst i]
        abel
      exists_snd_eq := by
        obtain ⟨T, hTJ, hTfin, hT⟩ := hZ.exists_snd_eq
        refine ⟨T, hTJ, hTfin, fun I hI hIc hIT s hs t ht i ↦ ?_⟩
        simp only [translatePositions_apply, boostVelocities_apply,
          hT I hI hIc hIT s hs t ht i]
      isContactMatching := fun t ht ↦ by simpa using hZ.isContactMatching t ht
      normalVelocity_pos := fun t ht i j hij ↦ by
        rw [normalVelocity_translatePositions, normalVelocity_boostVelocities]
        rw [contactPairs_translatePositions, contactPairs_boostVelocities] at hij
        exact hZ.normalVelocity_pos t ht i j hij
      continuousWithinAt_Ioi := fun t ht ↦
        hlim nhdsWithin_le_nhds (hZ.continuousWithinAt_Ioi t ht)
      tendsto_contactScatter := fun t ht ↦ by
        rw [contactScatter_translatePositions, contactScatter_boostVelocities]
        exact hlim nhdsWithin_le_nhds (hZ.tendsto_contactScatter t ht) }

/-! ### Time reversal -/

/-- If positions are the time integrals of the velocities, they are so after reversing the time and
the velocities. -/
theorem negVelocities_comp_neg_fst_eq
    (h : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → ∀ i,
      (Z t i).1 = (Z s i).1 + cover (∫ r in s..t, (Z r i).2)) :
    ∀ s ∈ Neg.neg ⁻¹' J, ∀ t ∈ Neg.neg ⁻¹' J, s ≤ t → ∀ i,
      (negVelocities (Z (-t)) i).1 =
        (negVelocities (Z (-s)) i).1 + cover (∫ r in s..t, (negVelocities (Z (-r)) i).2) := by
  intro s hs t ht hst i
  simp only [negVelocities_apply]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg fun r ↦ (Z r i).2, map_neg,
    h (-t) ht (-s) hs (neg_le_neg hst) i, add_neg_cancel_right]

omit [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X] [BorelSpace X]
  [FlatPositionSpace d X] in
/-- Piecewise constant velocities stay so after reversing the time and the velocities. -/
theorem exists_negVelocities_comp_neg_snd_eq
    (h : ∃ T ⊆ J, (∀ a b, (T ∩ Icc a b).Finite) ∧
      ∀ I ⊆ J, I.OrdConnected → Disjoint I T → ∀ s ∈ I, ∀ t ∈ I, ∀ i, (Z s i).2 = (Z t i).2) :
    ∃ T ⊆ Neg.neg ⁻¹' J, (∀ a b, (T ∩ Icc a b).Finite) ∧
      ∀ I ⊆ Neg.neg ⁻¹' J, I.OrdConnected → Disjoint I T → ∀ s ∈ I, ∀ t ∈ I, ∀ i,
        (negVelocities (Z (-s)) i).2 = (negVelocities (Z (-t)) i).2 := by
  obtain ⟨T, hTJ, hTfin, hT⟩ := h
  refine ⟨Neg.neg ⁻¹' T, preimage_mono hTJ, fun a b ↦ ?_, fun I hI hIc hIT s hs t ht i ↦ ?_⟩
  · exact ((hTfin (-b) (-a)).preimage neg_injective.injOn).subset fun t ht ↦
      ⟨ht.1, neg_le_neg ht.2.2, neg_le_neg ht.2.1⟩
  · simp only [negVelocities_apply, neg_inj]
    exact hT (Neg.neg ⁻¹' I) (fun r hr ↦ by simpa using hI hr)
      (hIc.preimage_anti fun _ _ h ↦ neg_le_neg h)
      (disjoint_left.2 fun r hr hrT ↦ disjoint_left.1 hIT hr (by simpa using hrT))
      (-s) (by simpa using hs) (-t) (by simpa using ht) i

/-- At a time where the contact scattering fixes the state, the reversal changes the sign of the
velocities. -/
private theorem reversal_eq_negVelocities_of_notMem {r : ℝ} (hr : r ∈ J)
    (h : r ∉ {t ∈ J | contactScatter d ε (Z t) ≠ Z t}) :
    HardSphere.reversal d ε (Z r) = negVelocities (Z r) := by
  rw [reversal_eq_negVelocities_comp, Function.comp_apply, not_not.1 fun h' ↦ h ⟨hr, h'⟩]

/-- Along the reversed path, the positions are the time integrals of the velocities. -/
private theorem IsTrajectory.reversal_fst_eq (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected)
    {s t : ℝ} (hs : -s ∈ J) (ht : -t ∈ J) (hst : s ≤ t) (i : Fin N) :
    (HardSphere.reversal d ε (Z (-t)) i).1 = (HardSphere.reversal d ε (Z (-s)) i).1 +
      cover (∫ r in s..t, (HardSphere.reversal d ε (Z (-r)) i).2) := by
  -- Off finitely many times the reversal changes the sign of the velocities.
  have hint : ∫ r in s..t, (HardSphere.reversal d ε (Z (-r)) i).2 =
      ∫ r in s..t, (negVelocities (Z (-r)) i).2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (((hZ.finite_contactScatter_ne_inter_Icc hJ (-t)
      (-s)).preimage neg_injective.injOn).measure_zero volume)] with r hr hrst
    rw [uIoc_of_le hst] at hrst
    have hr' : -r ∈ Icc (-t) (-s) := ⟨neg_le_neg hrst.2, neg_le_neg hrst.1.le⟩
    rw [reversal_eq_negVelocities_of_notMem (hJ.out ht hs hr') fun h ↦ hr ⟨h, hr'⟩]
  rw [hint, reversal_fst, reversal_fst]
  simpa only [negVelocities_apply] using
    negVelocities_comp_neg_fst_eq hZ.fst_eq_add_cover_integral s hs t ht hst i

/-- A limit of the path at a time, away from that time, gives the limit of the reversed path. -/
private theorem IsTrajectory.tendsto_reversal (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected)
    {A : Set ℝ} {t : ℝ} (ht : t ∉ A) {W : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (h : Tendsto (fun r ↦ Z (-r)) (𝓝[Neg.neg ⁻¹' J ∩ A] t) (𝓝 W)) :
    Tendsto (fun r ↦ HardSphere.reversal d ε (Z (-r))) (𝓝[Neg.neg ⁻¹' J ∩ A] t)
      (𝓝 (negVelocities W)) := by
  refine ((continuous_negVelocities.tendsto W).comp h).congr' ?_
  -- Near `-t` and off it, the contact scattering fixes the states.
  have hev : ∀ᶠ q in 𝓝 (-t), q ∈ {t ∈ J | contactScatter d ε (Z t) ≠ Z t} → q = -t :=
    (eventually_nhdsWithin_iff.1 (eventually_nhdsNE_notMem_of_finite_inter_Icc
      (hZ.finite_contactScatter_ne_inter_Icc hJ) (-t))).mono fun q hq hqS ↦
        by_contra fun hne ↦ hq hne hqS
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((continuous_neg.tendsto t).eventually hev)] with r hr hrS
  exact (reversal_eq_negVelocities_of_notMem (r := -r) hr.1 fun h ↦
    ht (neg_injective (hrS h) ▸ hr.2)).symm

/-- **Time reversal**: if `Z` is a trajectory on an order-connected `J`, then `t ↦ ℛ(Z(−t))` is a
trajectory on `−J`, where `ℛ(X, V) = (X, −σ_M V)` is the reversal of phase points. -/
theorem IsTrajectory.reversal (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected) :
    IsTrajectory d ε (Neg.neg ⁻¹' J) fun t ↦ HardSphere.reversal d ε (Z (-t)) where
  mem_hardCoreSet t ht :=
    (mem_hardCoreSet_congr fun i ↦ reversal_fst ε _ i).2 (hZ.mem_hardCoreSet (-t) ht)
  fst_eq_add_cover_integral s hs t ht hst := hZ.reversal_fst_eq hJ hs ht hst
  exists_snd_eq := by
    -- The incoming path `t ↦ σ_M Z(t)` has constant velocities off the velocity changes of `Z`
    -- and the times where `σ_M` moves the state, and `ℛ = −σ_M`.
    obtain ⟨T, hTJ, hTfin, hT⟩ := hZ.exists_snd_eq
    have h := exists_negVelocities_comp_neg_snd_eq (Z := fun t ↦ contactScatter d ε (Z t))
      ⟨T ∪ {t ∈ J | contactScatter d ε (Z t) ≠ Z t}, union_subset hTJ (sep_subset _ _),
        fun a b ↦ by
          rw [union_inter_distrib_right]
          exact (hTfin a b).union (hZ.finite_contactScatter_ne_inter_Icc hJ a b),
        fun I hI hIc hIT s hs t ht i ↦ by
          have hfix {r : ℝ} (hr : r ∈ I) : contactScatter d ε (Z r) = Z r :=
            not_not.1 fun h ↦ disjoint_left.1 hIT hr (Or.inr ⟨hI hr, h⟩)
          rw [hfix hs, hfix ht]
          exact hT I hI hIc (hIT.mono_right subset_union_left) s hs t ht i⟩
    simpa only [reversal_eq_negVelocities_comp, Function.comp_apply] using h
  isContactMatching t ht := (isContactMatching_congr fun i ↦ (reversal_fst ε _ i).symm).1
    (hZ.isContactMatching (-t) ht)
  normalVelocity_pos t ht i j hij := by
    have hij' : s(i, j) ∈ contactPairs ε (Z (-t)) :=
      contactPairs_congr (fun i ↦ reversal_fst ε (Z (-t)) i) ▸ hij
    rw [normalVelocity_reversal, normalVelocity_contactScatter (hZ.isContactMatching (-t) ht)
      hij', neg_neg]
    exact hZ.normalVelocity_pos (-t) ht i j hij'
  continuousWithinAt_Ioi t ht := by
    -- Rewrite only the limit, the reversal of the state at `-t`.
    rw [ContinuousWithinAt, congrFun (reversal_eq_negVelocities_comp ε) (Z (-t)),
      Function.comp_apply]
    exact hZ.tendsto_reversal hJ self_notMem_Ioi ((hZ.tendsto_contactScatter (-t) ht).comp
      (continuous_neg.continuousWithinAt.tendsto_nhdsWithin fun _ hr ↦ ⟨hr.1, neg_lt_neg hr.2⟩))
  tendsto_contactScatter t ht := by
    -- Rewrite only the limit, the scattered reversal of the state at `-t`.
    rw [congrFun (reversal_eq_negVelocities_comp ε) (Z (-t)), Function.comp_apply,
      contactScatter_negVelocities, contactScatter_contactScatter]
    exact hZ.tendsto_reversal hJ self_notMem_Iio ((hZ.continuousWithinAt_Ioi (-t) ht).tendsto.comp
      (continuous_neg.continuousWithinAt.tendsto_nhdsWithin fun _ hr ↦ ⟨hr.1, neg_lt_neg hr.2⟩))

end TauCeti.HardSphere
