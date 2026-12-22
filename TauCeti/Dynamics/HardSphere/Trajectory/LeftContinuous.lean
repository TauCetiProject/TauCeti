/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Trajectory.Gluing
import TauCeti.Dynamics.HardSphere.Configurations.Contact.SignedScatter
import TauCeti.Dynamics.HardSphere.Trajectory.Symmetries

/-!
# Hard-sphere trajectories with left-continuous velocities

A hard-sphere trajectory (`TauCeti.HardSphere.IsTrajectory`) is right-continuous, and at a contact
its state carries the outgoing velocities. The other convention takes the incoming velocities at a
contact: the state is left-continuous, its contact pairs are incoming, and its right limit is its
contact scattering `σ_M` (`TauCeti.HardSphere.IsLeftContinuousTrajectory`).

The two conventions correspond to each other under `σ_M`, an involution: on an order-connected set
of times, `Z` is a trajectory if and only if `t ↦ σ_M Z(t)` is a left-continuous one
(`TauCeti.HardSphere.isLeftContinuousTrajectory_contactScatter_iff`), and `Y` is a left-continuous
trajectory if and only if `t ↦ σ_M Y(t)` is a trajectory
(`TauCeti.HardSphere.isTrajectory_contactScatter_iff`). The two paths differ exactly at the contact
times (`TauCeti.HardSphere.IsTrajectory.contactScatter_ne_self_iff`), which are finite in number in
every bounded interval (`TauCeti.HardSphere.IsTrajectory.finite_contactTimes`). The velocities of
both paths are constant on every order-connected set of times without contacts
(`TauCeti.HardSphere.IsTrajectory.snd_eq_of_contactPairs_eq_empty`,
`TauCeti.HardSphere.IsTrajectory.contactScatter_snd_eq_of_contactPairs_eq_empty`).

At a time `t` with earlier times in `J`, the state `σ_M Z(t)` is the left limit of `Z` within `J`,
by the definition of a trajectory. At a least time of `J` it is the incoming state that `σ_M`
assigns to `Z(t)`; values of `Z` outside `J` do not enter.

On an order-connected `J` the limits in the definition need only be required of the velocities
(`TauCeti.HardSphere.isLeftContinuousTrajectory_of_snd`), since the positions are continuous.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1 (the reflection law).
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

/-- A **left-continuous hard-sphere trajectory** on a set of times `J` for the diameter `ε`: at
every time of `J` the configuration is weakly separated, positions are the time integrals of the
velocities, the velocities are constant on the order-connected parts of `J` avoiding a locally
finite set of times, the contact pairs form a matching and are incoming, the state is
left-continuous within `J`, and its right limit within `J` is the contact scattering of the state.
The values outside `J` are not constrained. -/
structure IsLeftContinuousTrajectory (d : ℕ) [FlatPositionSpace d X] (ε : ℝ) (J : Set ℝ)
    (Y : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d)) : Prop where
  /-- At every time the configuration lies in the closed hard-core set. -/
  mem_hardCoreSet : ∀ t ∈ J, Y t ∈ hardCoreSet ε N
  /-- Positions are the time integrals of the velocities. -/
  fst_eq_add_cover_integral : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → ∀ i,
    (Y t i).1 = (Y s i).1 + cover (∫ r in s..t, (Y r i).2)
  /-- The velocities are constant on the order-connected parts of `J` that avoid a set of
  collision times finite in every bounded interval. -/
  exists_snd_eq : ∃ T ⊆ J, (∀ a b, (T ∩ Icc a b).Finite) ∧
    ∀ I ⊆ J, I.OrdConnected → Disjoint I T → ∀ s ∈ I, ∀ t ∈ I, ∀ i, (Y s i).2 = (Y t i).2
  /-- At every time the contact pairs form a matching. -/
  isContactMatching : ∀ t ∈ J, IsContactMatching ε (Y t)
  /-- At every time every contact pair is incoming. -/
  normalVelocity_neg : ∀ t ∈ J, ∀ i j, s(i, j) ∈ contactPairs ε (Y t) →
    normalVelocity d ε (Y t) i j < 0
  /-- The state is left-continuous within `J`. -/
  continuousWithinAt_Iio : ∀ t ∈ J, ContinuousWithinAt Y (J ∩ Iio t) t
  /-- The right limit of the state within `J` is its contact scattering. -/
  tendsto_contactScatter : ∀ t ∈ J, Tendsto Y (𝓝[J ∩ Ioi t] t) (𝓝 (contactScatter d ε (Y t)))

variable {ε : ℝ} {J : Set ℝ} {Y Z : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d)}

/-! ### Reversing the time and the velocities -/

/-- If positions are the time integrals of the velocities, they are so after reversing the time and
the velocities. -/
private theorem negVelocities_comp_neg_fst_eq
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
private theorem exists_negVelocities_comp_neg_snd_eq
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

/-- Reversing the time exchanges the two sides of a time within `J`. -/
private theorem tendsto_neg_nhdsWithin {A B : Set ℝ} {t : ℝ} (h : ∀ r ∈ A, -r ∈ B) :
    Tendsto (Neg.neg : ℝ → ℝ) (𝓝[Neg.neg ⁻¹' J ∩ A] t) (𝓝[J ∩ B] (-t)) :=
  continuous_neg.continuousWithinAt.tendsto_nhdsWithin fun r hr ↦ ⟨hr.1, h r hr.2⟩

/-- **Reversing the time and the velocities** of a trajectory gives a left-continuous one. -/
private theorem IsTrajectory.negVelocities_comp_neg (hZ : IsTrajectory d ε J Z) :
    IsLeftContinuousTrajectory d ε (Neg.neg ⁻¹' J) fun t ↦ negVelocities (Z (-t)) where
  mem_hardCoreSet t ht := by simpa using hZ.mem_hardCoreSet (-t) ht
  fst_eq_add_cover_integral := negVelocities_comp_neg_fst_eq hZ.fst_eq_add_cover_integral
  exists_snd_eq := exists_negVelocities_comp_neg_snd_eq hZ.exists_snd_eq
  isContactMatching t ht := (isContactMatching_negVelocities _).2 (hZ.isContactMatching (-t) ht)
  normalVelocity_neg t ht i j hij := by
    rw [normalVelocity_negVelocities, neg_lt_zero]
    exact hZ.normalVelocity_pos (-t) ht i j (contactPairs_negVelocities ε (Z (-t)) ▸ hij)
  continuousWithinAt_Iio t ht := (continuous_negVelocities.tendsto _).comp
    ((hZ.continuousWithinAt_Ioi (-t) ht).tendsto.comp
      (tendsto_neg_nhdsWithin fun _ hr ↦ neg_lt_neg hr))
  tendsto_contactScatter t ht := by
    rw [contactScatter_negVelocities]
    exact (continuous_negVelocities.tendsto _).comp ((hZ.tendsto_contactScatter (-t) ht).comp
      (tendsto_neg_nhdsWithin fun _ hr ↦ neg_lt_neg hr))

/-- **Reversing the time and the velocities** of a left-continuous trajectory gives a trajectory. -/
private theorem IsLeftContinuousTrajectory.negVelocities_comp_neg
    (hY : IsLeftContinuousTrajectory d ε J Y) :
    IsTrajectory d ε (Neg.neg ⁻¹' J) fun t ↦ negVelocities (Y (-t)) where
  mem_hardCoreSet t ht := by simpa using hY.mem_hardCoreSet (-t) ht
  fst_eq_add_cover_integral := negVelocities_comp_neg_fst_eq hY.fst_eq_add_cover_integral
  exists_snd_eq := exists_negVelocities_comp_neg_snd_eq hY.exists_snd_eq
  isContactMatching t ht := (isContactMatching_negVelocities _).2 (hY.isContactMatching (-t) ht)
  normalVelocity_pos t ht i j hij := by
    rw [normalVelocity_negVelocities, neg_pos]
    exact hY.normalVelocity_neg (-t) ht i j (contactPairs_negVelocities ε (Y (-t)) ▸ hij)
  continuousWithinAt_Ioi t ht := (continuous_negVelocities.tendsto _).comp
    ((hY.continuousWithinAt_Iio (-t) ht).tendsto.comp
      (tendsto_neg_nhdsWithin fun _ hr ↦ neg_lt_neg hr))
  tendsto_contactScatter t ht := by
    rw [contactScatter_negVelocities]
    exact (continuous_negVelocities.tendsto _).comp ((hY.tendsto_contactScatter (-t) ht).comp
      (tendsto_neg_nhdsWithin fun _ hr ↦ neg_lt_neg hr))

/-! ### The correspondence of the two conventions -/

/-- **The incoming path of a trajectory** `Z` on an order-connected `J`, `t ↦ σ_M Z(t)`, is a
left-continuous trajectory. -/
theorem IsTrajectory.isLeftContinuousTrajectory (hZ : IsTrajectory d ε J Z)
    (hJ : J.OrdConnected) :
    IsLeftContinuousTrajectory d ε J fun t ↦ contactScatter d ε (Z t) := by
  have h := (hZ.reversal hJ).negVelocities_comp_neg
  rw [← preimage_comp, neg_comp_neg, preimage_id] at h
  simpa only [neg_neg, reversal_eq_negVelocities_comp, Function.comp_apply,
    negVelocities_negVelocities] using h

/-- **The outgoing path of a left-continuous trajectory** `Y` on an order-connected `J`,
`t ↦ σ_M Y(t)`, is a trajectory. -/
theorem IsLeftContinuousTrajectory.isTrajectory (hY : IsLeftContinuousTrajectory d ε J Y)
    (hJ : J.OrdConnected) : IsTrajectory d ε J fun t ↦ contactScatter d ε (Y t) := by
  have h := hY.negVelocities_comp_neg.reversal (hJ.preimage_anti fun _ _ h ↦ neg_le_neg h)
  rw [← preimage_comp, neg_comp_neg, preimage_id] at h
  simpa only [neg_neg, reversal_eq_negVelocities_comp, Function.comp_apply,
    contactScatter_negVelocities, negVelocities_negVelocities] using h

/-- On an order-connected set of times, `Z` is a trajectory exactly when `t ↦ σ_M Z(t)` is a
left-continuous trajectory. -/
theorem isLeftContinuousTrajectory_contactScatter_iff (hJ : J.OrdConnected) :
    IsLeftContinuousTrajectory d ε J (fun t ↦ contactScatter d ε (Z t)) ↔
      IsTrajectory d ε J Z :=
  ⟨fun h ↦ by simpa only [contactScatter_contactScatter] using h.isTrajectory hJ,
    fun h ↦ h.isLeftContinuousTrajectory hJ⟩

/-- On an order-connected set of times, `Y` is a left-continuous trajectory exactly when
`t ↦ σ_M Y(t)` is a trajectory. -/
theorem isTrajectory_contactScatter_iff (hJ : J.OrdConnected) :
    IsTrajectory d ε J (fun t ↦ contactScatter d ε (Y t)) ↔
      IsLeftContinuousTrajectory d ε J Y :=
  ⟨fun h ↦ by simpa only [contactScatter_contactScatter] using h.isLeftContinuousTrajectory hJ,
    fun h ↦ h.isTrajectory hJ⟩

/-! ### Contact times -/

/-- **The two conventions differ exactly at the contact times.** -/
theorem IsTrajectory.contactScatter_ne_self_iff (hZ : IsTrajectory d ε J Z) {t : ℝ} (ht : t ∈ J) :
    contactScatter d ε (Z t) ≠ Z t ↔ (contactPairs ε (Z t)).Nonempty := by
  refine ⟨fun h ↦ ne_empty_iff_nonempty.1 fun h0 ↦
    h (contactScatter_of_contactPairs_eq_empty h0), ?_⟩
  rintro ⟨p, hp⟩ h
  induction p using Sym2.ind with
  | mk i j =>
    -- An outgoing contact becomes incoming under the contact scattering.
    have hpos := hZ.normalVelocity_pos t ht i j hp
    have hneg := normalVelocity_contactScatter (hZ.isContactMatching t ht) hp
    rw [h] at hneg
    linarith

/-- **The contact times of a trajectory** on an order-connected `J` are finite in number in every
bounded interval. -/
theorem IsTrajectory.finite_contactTimes (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected)
    (a b : ℝ) : ({t ∈ J | (contactPairs ε (Z t)).Nonempty} ∩ Icc a b).Finite :=
  (hZ.finite_contactScatter_ne hJ a b).subset fun _ ht ↦
    ⟨⟨ht.1.1, (hZ.contactScatter_ne_self_iff ht.1.1).2 ht.1.2⟩, ht.2⟩

/-- **Every contact is a velocity jump**: at a contact time of a trajectory on an order-connected
`J`, other than the least time of `J`, the velocities are not constant near that time. -/
theorem IsTrajectory.mem_velocityJumps_of_nonempty (hZ : IsTrajectory d ε J Z)
    (hJ : J.OrdConnected) {p t : ℝ} (hp : p ∈ J) (hpt : p < t) (ht : t ∈ J)
    (h : (contactPairs ε (Z t)).Nonempty) : t ∈ velocityJumps J Z :=
  by_contra fun hjump ↦
    (hZ.contactScatter_ne_self_iff ht).2 h (hZ.contactScatter_eq_self hJ hp hpt ht hjump)

/-- The velocities of a trajectory are constant on every order-connected set of times without
contacts. -/
theorem IsTrajectory.snd_eq_of_contactPairs_eq_empty (hZ : IsTrajectory d ε J Z) {I : Set ℝ}
    (hIJ : I ⊆ J) (hI : I.OrdConnected) (hc : ∀ t ∈ I, contactPairs ε (Z t) = ∅) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) (i : Fin N) : (Z s i).2 = (Z t i).2 := by
  rcases le_total s t with hst | hts
  · rw [(hZ.mono hIJ).eq_freeFlow hI hs (fun q hq _ ↦ hc q hq) ht hst, freeFlow_snd]
  · rw [(hZ.mono hIJ).eq_freeFlow hI ht (fun q hq _ ↦ hc q hq) hs hts, freeFlow_snd]

/-- The velocities of the incoming path `t ↦ σ_M Z(t)` of a trajectory are constant on every
order-connected set of times without contacts. -/
theorem IsTrajectory.contactScatter_snd_eq_of_contactPairs_eq_empty (hZ : IsTrajectory d ε J Z)
    {I : Set ℝ} (hIJ : I ⊆ J) (hI : I.OrdConnected) (hc : ∀ t ∈ I, contactPairs ε (Z t) = ∅)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (i : Fin N) :
    (contactScatter d ε (Z s) i).2 = (contactScatter d ε (Z t) i).2 := by
  rw [contactScatter_of_contactPairs_eq_empty (hc s hs),
    contactScatter_of_contactPairs_eq_empty (hc t ht)]
  exact hZ.snd_eq_of_contactPairs_eq_empty hIJ hI hc hs ht i

/-! ### Limits of the velocities are enough -/

/-- If the velocity of the particle `i` is constant on a set `I` of times that contains the open
interval between each of its points and `t`, the position of `i` is continuous within `I` at `t`. -/
private theorem continuousWithinAt_fst {I : Set ℝ} {t : ℝ} {i : Fin N}
    (hfst : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → (Y t i).1 = (Y s i).1 + cover (∫ r in s..t, (Y r i).2))
    (ht : t ∈ J) (hIJ : I ⊆ J) (hI : ∀ r ∈ I, uIoo r t ⊆ I)
    (hconst : ∀ r ∈ I, ∀ q ∈ I, (Y r i).2 = (Y q i).2) :
    ContinuousWithinAt (fun r ↦ (Y r i).1) I t := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · rw [ContinuousWithinAt, nhdsWithin_empty]
    exact tendsto_bot
  -- On `I` the position moves with the constant velocity `v`.
  set v := (Y q i).2
  have hpos : ∀ r ∈ I, (Y r i).1 = (Y t i).1 + cover ((r - t) • v) := by
    intro r hr
    have hv : ∀ p ∈ uIoo r t, (Y p i).2 = v := fun p hp ↦ hconst p (hI r hr hp) q hq
    rcases le_total r t with hrt | htr
    · rw [uIoo_of_le hrt] at hv
      rw [hfst r (hIJ hr) t ht hrt, intervalIntegral.integral_congr_Ioo_of_le hrt hv,
        intervalIntegral.integral_const, add_assoc, ← map_add, ← add_smul]
      simp
    · rw [uIoo_of_ge htr] at hv
      rw [hfst t ht r (hIJ hr) htr, intervalIntegral.integral_congr_Ioo_of_le htr hv,
        intervalIntegral.integral_const]
  have hcover := (lipschitzWith_cover (d := d) (X := X)).continuous
  have hcont : Continuous fun r : ℝ ↦ (Y t i).1 + cover ((r - t) • v) := by fun_prop
  exact hcont.continuousWithinAt.congr hpos (by simp)

/-- A set of times that is finite in every bounded interval avoids a punctured neighbourhood of
every time. -/
private theorem eventually_nhdsNE_notMem {T : Set ℝ} (hT : ∀ a b, (T ∩ Icc a b).Finite) (t : ℝ) :
    ∀ᶠ r in 𝓝[≠] t, r ∉ T := by
  filter_upwards [nhdsNE_le_codiscrete t (hT (t - 1) (t + 1)).compl_mem_codiscrete,
    nhdsWithin_le_nhds (Icc_mem_nhds (sub_one_lt t) (lt_add_one t))] with r hr hr' hrT
  exact hr ⟨hrT, hr'⟩

/-- **Limits of the velocities are enough**: on an order-connected `J`, a path with the first five
properties of a left-continuous trajectory is one as soon as its velocities are left-continuous
within `J` and have the scattered velocities as right limits within `J`. -/
theorem isLeftContinuousTrajectory_of_snd (hJ : J.OrdConnected)
    (hmem : ∀ t ∈ J, Y t ∈ hardCoreSet ε N)
    (hfst : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → ∀ i,
      (Y t i).1 = (Y s i).1 + cover (∫ r in s..t, (Y r i).2))
    (hsnd : ∃ T ⊆ J, (∀ a b, (T ∩ Icc a b).Finite) ∧
      ∀ I ⊆ J, I.OrdConnected → Disjoint I T → ∀ s ∈ I, ∀ t ∈ I, ∀ i, (Y s i).2 = (Y t i).2)
    (hM : ∀ t ∈ J, IsContactMatching ε (Y t))
    (hin : ∀ t ∈ J, ∀ i j, s(i, j) ∈ contactPairs ε (Y t) → normalVelocity d ε (Y t) i j < 0)
    (hleft : ∀ t ∈ J, ∀ i, ContinuousWithinAt (fun r ↦ (Y r i).2) (J ∩ Iio t) t)
    (hright : ∀ t ∈ J, ∀ i, Tendsto (fun r ↦ (Y r i).2) (𝓝[J ∩ Ioi t] t)
      (𝓝 (contactScatter d ε (Y t) i).2)) :
    IsLeftContinuousTrajectory d ε J Y := by
  obtain ⟨T, -, hTfin, hT⟩ := id hsnd
  -- The positions are continuous on each side of a time.
  have hposleft : ∀ t ∈ J, ∀ i, ContinuousWithinAt (fun r ↦ (Y r i).1) (J ∩ Iio t) t := by
    intro t ht i
    obtain ⟨u, hut, hu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (nhdsWithin_mono t (show Iio t ⊆ {t}ᶜ from fun _ hr ↦ ne_of_lt hr)
        (eventually_nhdsNE_notMem hTfin t))
    refine (continuousWithinAt_fst (I := J ∩ Ioo u t) (fun s hs t ht hst ↦ hfst s hs t ht hst i) ht
      inter_subset_left (fun r hr q hq ↦ ?_) fun r hr q hq ↦ hT _ inter_subset_left
        (hJ.inter ordConnected_Ioo) (disjoint_left.2 fun p hp ↦ hu hp.2) r hr q hq i)
      |>.mono_of_mem_nhdsWithin ?_
    · rw [uIoo_of_le hr.2.2.le] at hq
      exact ⟨hJ.out hr.1 ht (Ioo_subset_Icc_self hq), hr.2.1.trans hq.1, hq.2⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hut)]
        with r hr hr' using ⟨hr.1, hr', hr.2⟩
  have hposright : ∀ t ∈ J, ∀ i, ContinuousWithinAt (fun r ↦ (Y r i).1) (J ∩ Ioi t) t := by
    intro t ht i
    obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (nhdsWithin_mono t (show Ioi t ⊆ {t}ᶜ from fun _ hr ↦ ne_of_gt hr)
        (eventually_nhdsNE_notMem hTfin t))
    refine (continuousWithinAt_fst (I := J ∩ Ioo t u) (fun s hs t ht hst ↦ hfst s hs t ht hst i) ht
      inter_subset_left (fun r hr q hq ↦ ?_) fun r hr q hq ↦ hT _ inter_subset_left
        (hJ.inter ordConnected_Ioo) (disjoint_left.2 fun p hp ↦ hu hp.2) r hr q hq i)
      |>.mono_of_mem_nhdsWithin ?_
    · rw [uIoo_of_ge hr.2.1.le] at hq
      exact ⟨hJ.out ht hr.1 (Ioo_subset_Icc_self hq), hq.1, hq.2.trans hr.2.2⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htu)]
        with r hr hr' using ⟨hr.1, hr.2, hr'⟩
  refine ⟨hmem, hfst, hsnd, hM, hin, fun t ht ↦ continuousWithinAt_pi.2 fun i ↦
    (hposleft t ht i).prodMk (hleft t ht i), fun t ht ↦ tendsto_pi_nhds.2 fun i ↦
    Tendsto.prodMk_nhds ?_ (hright t ht i)⟩
  rw [contactScatter_fst]
  exact hposright t ht i

end TauCeti.HardSphere
