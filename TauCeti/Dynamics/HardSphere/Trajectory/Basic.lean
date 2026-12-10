/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Dynamics.HardSphere.Configurations.Contact.Scatter
public import TauCeti.Dynamics.HardSphere.Configurations.SignedContact
public import TauCeti.Dynamics.HardSphere.FreeFlow.Basic

/-!
# Hard-sphere trajectories

A **trajectory** of `N` hard spheres of diameter `ε` in a flat position space `X`, on a set of
times `J`, is a path `Z = (X, V) : ℝ → (Fin N → X × E)` such that, at the times of `J`
(`TauCeti.HardSphere.IsTrajectory`):

1. the configuration lies in the closed hard-core set `{‖x_i − x_j‖ ≥ ε}`;
2. positions are the time integrals of the velocities, `x_i(t) = x_i(s) + π(∫_s^t v_i)`;
3. the velocities are constant on every order-connected part of `J` avoiding a set of times that
   is finite in every bounded interval;
4. the contact pairs form a matching;
5. every contact pair is outgoing, `⟨v_i − v_j, ν_ij⟩ > 0`;
6. the state is right-continuous within `J`;
7. the left limit of the state within `J` is its contact scattering `σ_M Z(t)`, so that the
   velocities before a collision are `σ_M` of the velocities after it.

So velocities are right-continuous: at a collision time the state carries the outgoing
velocities. Only the values on `J` are constrained, and nothing is assumed on `ε`.

On an order-connected `J`, a trajectory is a free motion just after each time `t` of `J`,
`Z(r) = S_{r − t} Z(t)` (`TauCeti.HardSphere.IsTrajectory.eventually_eq_freeFlow_nhdsWithin_Ici`),
and just before it the free motion of the scattered state, `Z(r) = S_{r − t}(σ_M Z(t))`
(`TauCeti.HardSphere.IsTrajectory.eventually_eq_freeFlow_contactScatter_nhdsWithin_Iio`), where
`S` is the free flow. A free motion that stays strictly separated is a trajectory
(`TauCeti.HardSphere.isTrajectory_freeFlow`).

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1 (the hard-sphere dynamics).
* T. Bodineau, I. Gallagher, L. Saint-Raymond, S. Simonella, *Statistical dynamics of a hard
  sphere gas: fluctuating Boltzmann equation and large deviations*, Ann. Math. 198 (2023), §1.1.
* Y. Deng, Z. Hani, X. Ma, *Long time derivation of the Boltzmann equation from hard sphere
  dynamics*, 2024, Definition 1.1 (with left-continuous velocities).
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

/-- A **hard-sphere trajectory** on a set of times `J` for the diameter `ε`: at every time of `J`
the configuration is weakly separated, positions are the time integrals of the velocities, the
velocities are constant on the order-connected parts of `J` avoiding a locally finite set of
times, the contact pairs form a matching and are outgoing, the state is right-continuous within
`J`, and its left limit within `J` is the contact scattering of the state. The values outside `J`
are not constrained. -/
structure IsTrajectory (d : ℕ) [FlatPositionSpace d X] (ε : ℝ) (J : Set ℝ)
    (Z : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d)) : Prop where
  /-- At every time the configuration lies in the closed hard-core set. -/
  mem_hardCoreSet : ∀ t ∈ J, Z t ∈ hardCoreSet ε N
  /-- Positions are the time integrals of the velocities. -/
  fst_eq_add_cover_integral : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → ∀ i,
    (Z t i).1 = (Z s i).1 + cover (∫ r in s..t, (Z r i).2)
  /-- The velocities are constant on the order-connected parts of `J` that avoid a set of
  collision times finite in every bounded interval. -/
  exists_snd_eq : ∃ T ⊆ J, (∀ a b, (T ∩ Icc a b).Finite) ∧
    ∀ I ⊆ J, I.OrdConnected → Disjoint I T → ∀ s ∈ I, ∀ t ∈ I, ∀ i, (Z s i).2 = (Z t i).2
  /-- At every time the contact pairs form a matching. -/
  isContactMatching : ∀ t ∈ J, IsContactMatching ε (Z t)
  /-- At every time every contact pair is outgoing. -/
  normalVelocity_pos : ∀ t ∈ J, ∀ i j, s(i, j) ∈ contactPairs ε (Z t) →
    0 < normalVelocity d ε (Z t) i j
  /-- The state is right-continuous within `J`. -/
  continuousWithinAt_Ioi : ∀ t ∈ J, ContinuousWithinAt Z (J ∩ Ioi t) t
  /-- The left limit of the state within `J` is its contact scattering. -/
  tendsto_contactScatter : ∀ t ∈ J, Tendsto Z (𝓝[J ∩ Iio t] t) (𝓝 (contactScatter d ε (Z t)))

variable {ε : ℝ} {J : Set ℝ} {Z : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d)}

/-- **Restriction**: a trajectory on `J` is a trajectory on every subset of `J`. -/
theorem IsTrajectory.mono {J' : Set ℝ} (hZ : IsTrajectory d ε J Z) (hJ' : J' ⊆ J) :
    IsTrajectory d ε J' Z where
  mem_hardCoreSet t ht := hZ.mem_hardCoreSet t (hJ' ht)
  fst_eq_add_cover_integral s hs t ht := hZ.fst_eq_add_cover_integral s (hJ' hs) t (hJ' ht)
  exists_snd_eq := by
    obtain ⟨T, -, hTfin, hT⟩ := hZ.exists_snd_eq
    refine ⟨T ∩ J', inter_subset_right, fun a b ↦ (hTfin a b).subset ?_, ?_⟩
    · exact inter_subset_inter_left _ inter_subset_left
    · intro I hI hIc hIT
      exact hT I (hI.trans hJ') hIc
        (disjoint_left.2 fun q hq hqT ↦ disjoint_left.1 hIT hq ⟨hqT, hI hq⟩)
  isContactMatching t ht := hZ.isContactMatching t (hJ' ht)
  normalVelocity_pos t ht := hZ.normalVelocity_pos t (hJ' ht)
  continuousWithinAt_Ioi t ht :=
    (hZ.continuousWithinAt_Ioi t (hJ' ht)).mono (inter_subset_inter_left _ hJ')
  tendsto_contactScatter t ht :=
    (hZ.tendsto_contactScatter t (hJ' ht)).mono_left
      (nhdsWithin_mono _ (inter_subset_inter_left _ hJ'))

/-- The collision times of a trajectory avoid a punctured neighbourhood of every time. -/
private theorem IsTrajectory.exists_snd_eq_nhdsNE (hZ : IsTrajectory d ε J Z) :
    ∃ T : Set ℝ, (∀ t, ∀ᶠ r in 𝓝[≠] t, r ∉ T) ∧
      ∀ I ⊆ J, I.OrdConnected → Disjoint I T → ∀ s ∈ I, ∀ t ∈ I, ∀ i, (Z s i).2 = (Z t i).2 := by
  obtain ⟨T, -, hTfin, hT⟩ := hZ.exists_snd_eq
  refine ⟨T, fun t ↦ ?_, hT⟩
  have hF := nhdsNE_le_codiscrete t (hTfin (t - 1) (t + 1)).compl_mem_codiscrete
  filter_upwards [hF, nhdsWithin_le_nhds (Icc_mem_nhds (sub_one_lt t) (lt_add_one t))]
    with r hr hr' hrT
  exact hr ⟨hrT, hr'⟩

/-- **Free motion after each time**: just after a time `t` of an order-connected `J`, a trajectory
is the free motion of its state at `t`, `Z(r) = S_{r − t} Z(t)`. -/
theorem IsTrajectory.eventually_eq_freeFlow_nhdsWithin_Ici (hZ : IsTrajectory d ε J Z)
    (hJ : J.OrdConnected) {t : ℝ} (ht : t ∈ J) :
    ∀ᶠ r in 𝓝[J ∩ Ici t] t, Z r = freeFlow d X N (r - t) (Z t) := by
  obtain ⟨T, hTfin, hT⟩ := hZ.exists_snd_eq_nhdsNE
  obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (nhdsWithin_mono t (show Ioi t ⊆ {t}ᶜ from fun _ hr ↦ ne_of_gt hr)
      (hTfin t))
  filter_upwards [inter_mem_nhdsWithin (J ∩ Ici t) (Iio_mem_nhds htu)] with r hr
  obtain ⟨⟨hrJ, htr⟩, hru⟩ := hr
  rcases htr.eq_or_lt with rfl | htr
  · rw [sub_self, Flow.map_zero_apply]
  -- the velocities are constant on `(t, r]`, which avoids the collision times
  have hI : Ioc t r ⊆ J := Ioc_subset_Icc_self.trans (hJ.out ht hrJ)
  have hconst : ∀ q ∈ Ioc t r, ∀ i, (Z q i).2 = (Z r i).2 := fun q hq ↦
    hT _ hI ordConnected_Ioc (disjoint_left.2 fun q hq ↦ hu ⟨hq.1, hq.2.trans_lt hru⟩) q hq r
      ⟨htr, le_rfl⟩
  -- by right-continuity they are the velocities at `t`
  have hv : ∀ i, (Z r i).2 = (Z t i).2 := by
    have : (𝓝[J ∩ Ioi t] t).NeBot := by
      have : (𝓝[Ioo t r] t).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT htr]; infer_instance
      exact this.mono (nhdsWithin_mono _ fun q hq ↦ ⟨hI (Ioo_subset_Ioc_self hq), hq.1⟩)
    intro i
    have hev : ∀ᶠ q in 𝓝[J ∩ Ioi t] t, (Z r i).2 = (Z q i).2 := by
      filter_upwards [inter_mem_nhdsWithin (J ∩ Ioi t) (Iio_mem_nhds htr)] with q hq
      exact (hconst q ⟨hq.1.2, hq.2.le⟩ i).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev)
      ((continuous_snd.tendsto _).comp (tendsto_pi_nhds.1 (hZ.continuousWithinAt_Ioi t ht) i))
  funext i
  rw [freeFlow_apply]
  refine Prod.ext ?_ (hv i)
  rw [hZ.fst_eq_add_cover_integral t ht r hrJ htr.le i,
    intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ (Z t i).2) htr.le
      fun q hq ↦ (hconst q (Ioo_subset_Ioc_self hq) i).trans (hv i),
    intervalIntegral.integral_const]

/-- **Free motion before each time**: just before a time `t` of an order-connected `J`, a
trajectory is the free motion of the contact scattering of its state at `t`,
`Z(r) = S_{r − t}(σ_M Z(t))`. -/
theorem IsTrajectory.eventually_eq_freeFlow_contactScatter_nhdsWithin_Iio
    (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected) {t : ℝ} (ht : t ∈ J) :
    ∀ᶠ r in 𝓝[J ∩ Iio t] t, Z r = freeFlow d X N (r - t) (contactScatter d ε (Z t)) := by
  obtain ⟨T, hTfin, hT⟩ := hZ.exists_snd_eq_nhdsNE
  obtain ⟨u, hut, hu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (nhdsWithin_mono t (show Iio t ⊆ {t}ᶜ from fun _ hr ↦ ne_of_lt hr)
      (hTfin t))
  filter_upwards [inter_mem_nhdsWithin (J ∩ Iio t) (Ioi_mem_nhds hut)] with r hr
  obtain ⟨⟨hrJ, hrt⟩, hur⟩ := hr
  -- the velocities are constant on `[r, t)`, which avoids the collision times
  have hI : Ico r t ⊆ J := Ico_subset_Icc_self.trans (hJ.out hrJ ht)
  have hconst : ∀ q ∈ Ico r t, ∀ i, (Z q i).2 = (Z r i).2 := fun q hq ↦
    hT _ hI ordConnected_Ico (disjoint_left.2 fun q hq ↦ hu ⟨hur.trans_le hq.1, hq.2⟩) q hq r
      ⟨le_rfl, hrt⟩
  -- by the left limit they are the scattered velocities at `t`
  have hv : ∀ i, (Z r i).2 = (contactScatter d ε (Z t) i).2 := by
    have : (𝓝[J ∩ Iio t] t).NeBot := by
      have : (𝓝[Ioo r t] t).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hrt]; infer_instance
      exact this.mono (nhdsWithin_mono _ fun q hq ↦ ⟨hI (Ioo_subset_Ico_self hq), hq.2⟩)
    intro i
    have hev : ∀ᶠ q in 𝓝[J ∩ Iio t] t, (Z r i).2 = (Z q i).2 := by
      filter_upwards [inter_mem_nhdsWithin (J ∩ Iio t) (Ioi_mem_nhds hrt)] with q hq
      exact (hconst q ⟨hq.2.le, hq.1.2⟩ i).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev)
      ((continuous_snd.tendsto _).comp (tendsto_pi_nhds.1 (hZ.tendsto_contactScatter t ht) i))
  funext i
  rw [freeFlow_apply]
  refine Prod.ext ?_ (hv i)
  have hx := hZ.fst_eq_add_cover_integral r hrJ t ht hrt.le i
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ (Z r i).2) hrt.le
      fun q hq ↦ hconst q (Ioo_subset_Ico_self hq) i, intervalIntegral.integral_const] at hx
  rw [contactScatter_fst, ← hv i, hx, add_assoc, ← map_add, ← add_smul,
    sub_add_sub_cancel', sub_self, zero_smul, map_zero, add_zero]

/-- **Free motion without contacts is a trajectory**: a free motion whose configurations are
strictly separated at every time of `J` is a trajectory on `J`. -/
theorem isTrajectory_freeFlow {Z₀ : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (h : ∀ t ∈ J, freeFlow d X N t Z₀ ∈ openHardCoreSet ε N) :
    IsTrajectory d ε J fun t ↦ freeFlow d X N t Z₀ := by
  have hpairs : ∀ t ∈ J, contactPairs ε (freeFlow d X N t Z₀) = ∅ := fun t ht ↦
    (contactPairs_eq_empty_iff_mem_openHardCoreSet (openHardCoreSet_subset_hardCoreSet (h t ht))).2
      (h t ht)
  have hcont : Continuous fun t ↦ freeFlow d X N t Z₀ :=
    (freeFlow d X N).continuous continuous_id continuous_const
  refine
    { mem_hardCoreSet := fun t ht ↦ openHardCoreSet_subset_hardCoreSet (h t ht)
      fst_eq_add_cover_integral := fun s _ t _ _ i ↦ ?_
      exists_snd_eq := ⟨∅, empty_subset _, fun _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ i ↦ by
        simp only [freeFlow_snd]⟩
      isContactMatching := fun t ht ↦
        isContactMatching_of_subsingleton (hpairs t ht ▸ subsingleton_empty)
      normalVelocity_pos := fun t ht i j hij ↦ by simp [hpairs t ht] at hij
      continuousWithinAt_Ioi := fun t _ ↦ hcont.continuousWithinAt
      tendsto_contactScatter := fun t ht ↦ ?_ }
  · simp only [freeFlow_apply, intervalIntegral.integral_const, add_assoc, ← map_add, ← add_smul,
      add_sub_cancel]
  · rw [contactScatter_of_contactPairs_eq_empty (hpairs t ht)]
    exact hcont.continuousAt.continuousWithinAt.tendsto

end TauCeti.HardSphere
