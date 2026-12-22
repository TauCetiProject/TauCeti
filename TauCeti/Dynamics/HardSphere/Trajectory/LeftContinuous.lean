/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Trajectory.Basic
import TauCeti.Dynamics.HardSphere.Configurations.Contact.SignedScatter
import TauCeti.Dynamics.HardSphere.Trajectory.Symmetries

/-!
# Hard-sphere trajectories with left-continuous velocities

A hard-sphere trajectory (`TauCeti.HardSphere.IsTrajectory`) is right-continuous, and at a contact
its state carries the outgoing velocities. The other convention takes the incoming velocities at a
contact: the state is left-continuous, its contact pairs are incoming, and its right limit is its
contact scattering `σ_M` (`TauCeti.HardSphere.IsLeftContinuousTrajectory`). This is the convention
of the hard-sphere dynamics of Deng, Hani and Ma.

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
(`TauCeti.HardSphere.isLeftContinuousTrajectory_of_snd`), since the positions are continuous
(`TauCeti.HardSphere.continuousOn_fst_of_exists_snd_eq`).

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1 (the reflection law).
* Y. Deng, Z. Hani, X. Ma, *Long time derivation of the Boltzmann equation from hard sphere
  dynamics*, 2024; arXiv:2408.07818, Definition 1.1 (the left-continuous convention).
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
      (continuous_neg.continuousWithinAt.tendsto_nhdsWithin fun _ hr ↦ ⟨hr.1, neg_lt_neg hr.2⟩))
  tendsto_contactScatter t ht := by
    rw [contactScatter_negVelocities]
    exact (continuous_negVelocities.tendsto _).comp ((hZ.tendsto_contactScatter (-t) ht).comp
      (continuous_neg.continuousWithinAt.tendsto_nhdsWithin fun _ hr ↦ ⟨hr.1, neg_lt_neg hr.2⟩))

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
      (continuous_neg.continuousWithinAt.tendsto_nhdsWithin fun _ hr ↦ ⟨hr.1, neg_lt_neg hr.2⟩))
  tendsto_contactScatter t ht := by
    rw [contactScatter_negVelocities]
    exact (continuous_negVelocities.tendsto _).comp ((hY.tendsto_contactScatter (-t) ht).comp
      (continuous_neg.continuousWithinAt.tendsto_nhdsWithin fun _ hr ↦ ⟨hr.1, neg_lt_neg hr.2⟩))

/-! ### The correspondence of the two conventions -/

/-- **The incoming path of a trajectory** `Z` on an order-connected `J`, `t ↦ σ_M Z(t)`, is a
left-continuous trajectory. -/
theorem IsTrajectory.isLeftContinuousTrajectory_contactScatter (hZ : IsTrajectory d ε J Z)
    (hJ : J.OrdConnected) :
    IsLeftContinuousTrajectory d ε J fun t ↦ contactScatter d ε (Z t) := by
  have h := (hZ.reversal hJ).negVelocities_comp_neg
  rw [← preimage_comp, neg_comp_neg, preimage_id] at h
  simpa only [neg_neg, reversal_eq_negVelocities_comp, Function.comp_apply,
    negVelocities_negVelocities] using h

/-- **The outgoing path of a left-continuous trajectory** `Y` on an order-connected `J`,
`t ↦ σ_M Y(t)`, is a trajectory. -/
theorem IsLeftContinuousTrajectory.isTrajectory_contactScatter
    (hY : IsLeftContinuousTrajectory d ε J Y) (hJ : J.OrdConnected) :
    IsTrajectory d ε J fun t ↦ contactScatter d ε (Y t) := by
  have h := hY.negVelocities_comp_neg.reversal (hJ.preimage_anti fun _ _ h ↦ neg_le_neg h)
  rw [← preimage_comp, neg_comp_neg, preimage_id] at h
  simpa only [neg_neg, reversal_eq_negVelocities_comp, Function.comp_apply,
    contactScatter_negVelocities, negVelocities_negVelocities] using h

/-- On an order-connected set of times, `Z` is a trajectory exactly when `t ↦ σ_M Z(t)` is a
left-continuous trajectory. -/
theorem isLeftContinuousTrajectory_contactScatter_iff (hJ : J.OrdConnected) :
    IsLeftContinuousTrajectory d ε J (fun t ↦ contactScatter d ε (Z t)) ↔
      IsTrajectory d ε J Z :=
  ⟨fun h ↦ by simpa only [contactScatter_contactScatter] using h.isTrajectory_contactScatter hJ,
    fun h ↦ h.isLeftContinuousTrajectory_contactScatter hJ⟩

/-- On an order-connected set of times, `Y` is a left-continuous trajectory exactly when
`t ↦ σ_M Y(t)` is a trajectory. -/
theorem isTrajectory_contactScatter_iff (hJ : J.OrdConnected) :
    IsTrajectory d ε J (fun t ↦ contactScatter d ε (Y t)) ↔
      IsLeftContinuousTrajectory d ε J Y :=
  ⟨fun h ↦ by
    simpa only [contactScatter_contactScatter] using h.isLeftContinuousTrajectory_contactScatter hJ,
    fun h ↦ h.isTrajectory_contactScatter hJ⟩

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
theorem IsTrajectory.mem_velocityJumps_of_contactPairs_nonempty (hZ : IsTrajectory d ε J Z)
    (hJ : J.OrdConnected) {p t : ℝ} (hp : p ∈ J) (hpt : p < t) (ht : t ∈ J)
    (h : (contactPairs ε (Z t)).Nonempty) : t ∈ velocityJumps J Z :=
  by_contra fun hjump ↦
    (hZ.contactScatter_ne_self_iff ht).2 h (hZ.contactScatter_eq_self hJ hp hpt ht hjump)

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
  have hpos := continuousOn_fst_of_exists_snd_eq hJ hfst hsnd
  refine ⟨hmem, hfst, hsnd, hM, hin, fun t ht ↦ continuousWithinAt_pi.2 fun i ↦
    ((hpos i t ht).mono inter_subset_left).prodMk (hleft t ht i),
    fun t ht ↦ tendsto_pi_nhds.2 fun i ↦ Tendsto.prodMk_nhds ?_ (hright t ht i)⟩
  rw [contactScatter_fst]
  exact (hpos i t ht).mono inter_subset_left

end TauCeti.HardSphere
