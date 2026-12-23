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
public import TauCeti.Topology.Codiscrete
import TauCeti.Dynamics.HardSphere.Configurations.Contact.SignedScatter
import TauCeti.Order.Interval.Set.UnorderedInterval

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
velocities. Only the values on `J` are constrained, and nothing is assumed on `ε`. On an
order-connected `J`, being a trajectory depends only on these values
(`TauCeti.HardSphere.IsTrajectory.congr`).

On an order-connected `J`, a trajectory is a free motion just after each time `t` of `J`,
`Z(r) = S_{r − t} Z(t)` (`TauCeti.HardSphere.IsTrajectory.eventually_eq_freeFlow_nhdsWithin_Ici`),
and just before it the free motion of the scattered state, `Z(r) = S_{r − t}(σ_M Z(t))`
(`TauCeti.HardSphere.IsTrajectory.eventually_eq_freeFlow_contactScatter_nhdsWithin_Iio`), where
`S` is the free flow; `TauCeti.HardSphere.IsTrajectory.eventually_eq_freeFlow_nhdsWithin` combines
the two. Consequently, a trajectory without contacts after a time `s` is the free motion of its
state at `s` (`TauCeti.HardSphere.IsTrajectory.eq_freeFlow`), so its velocities are constant on
every order-connected set of times without contacts
(`TauCeti.HardSphere.IsTrajectory.snd_eq_of_contactPairs_eq_empty`).

Also on an order-connected `J`, the velocities are interval integrable between times of `J`
(`TauCeti.HardSphere.IsTrajectory.intervalIntegrable_snd`), and their jumps
(`TauCeti.HardSphere.velocityJumps`) are finite in number in every bounded interval
(`TauCeti.HardSphere.IsTrajectory.finite_velocityJumps_inter_Icc`). Away from these jumps and the
least time of `J`, the contact scattering fixes the state
(`TauCeti.HardSphere.IsTrajectory.contactScatter_eq_self`), so it does so away from finitely many
times in every bounded interval
(`TauCeti.HardSphere.IsTrajectory.finite_contactScatter_ne_inter_Icc`). It moves the state
exactly at the contact times (`TauCeti.HardSphere.IsTrajectory.contactScatter_ne_self_iff`), which
are therefore finite in number in every bounded interval
(`TauCeti.HardSphere.IsTrajectory.finite_contactTimes_inter_Icc`).
Positions that are the time integrals of piecewise constant velocities are continuous on an
order-connected `J` (`TauCeti.HardSphere.continuousOn_fst_of_exists_snd_eq`), in particular along a
trajectory (`TauCeti.HardSphere.IsTrajectory.continuousOn_fst`).
A free motion that stays strictly separated is a trajectory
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

/-- Being a trajectory on an order-connected set of times depends only on the values at these
times. -/
theorem IsTrajectory.congr {Z' : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected) (h : EqOn Z Z' J) :
    IsTrajectory d ε J Z' where
  mem_hardCoreSet t ht := h ht ▸ hZ.mem_hardCoreSet t ht
  fst_eq_add_cover_integral s hs t ht hst i := by
    rw [← h hs, ← h ht, hZ.fst_eq_add_cover_integral s hs t ht hst i]
    congr 2
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    simp only [h (hJ.uIcc_subset hs ht hr)]
  exists_snd_eq := by
    obtain ⟨T, hTJ, hTfin, hT⟩ := hZ.exists_snd_eq
    refine ⟨T, hTJ, hTfin, fun I hI hIc hIT s hs t ht i ↦ ?_⟩
    rw [← h (hI hs), ← h (hI ht)]
    exact hT I hI hIc hIT s hs t ht i
  isContactMatching t ht := h ht ▸ hZ.isContactMatching t ht
  normalVelocity_pos t ht := h ht ▸ hZ.normalVelocity_pos t ht
  continuousWithinAt_Ioi t ht :=
    (hZ.continuousWithinAt_Ioi t ht).congr (fun _ hr ↦ (h hr.1).symm) (h ht).symm
  tendsto_contactScatter t ht := by
    rw [← h ht]
    exact (hZ.tendsto_contactScatter t ht).congr'
      (eventually_of_mem self_mem_nhdsWithin fun _ hr ↦ h hr.1)

/-- The collision times of a trajectory avoid a punctured neighbourhood of every time. -/
private theorem IsTrajectory.exists_snd_eq_nhdsNE (hZ : IsTrajectory d ε J Z) :
    ∃ T : Set ℝ, (∀ t, ∀ᶠ r in 𝓝[≠] t, r ∉ T) ∧
      ∀ I ⊆ J, I.OrdConnected → Disjoint I T → ∀ s ∈ I, ∀ t ∈ I, ∀ i, (Z s i).2 = (Z t i).2 := by
  obtain ⟨T, -, hTfin, hT⟩ := hZ.exists_snd_eq
  exact ⟨T, eventually_nhdsNE_notMem_of_finite_inter_Icc hTfin, hT⟩

/-- A velocity that a path eventually has along a nontrivial filter is the velocity of the limit
of the path along that filter. -/
private theorem snd_eq_of_tendsto {ι Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V]
    [T2Space V] {l : Filter ℝ} [l.NeBot] {Z : ℝ → ι → Y × V} {W : ι → Y × V} {v : V} {i : ι}
    (hZ : Tendsto Z l (𝓝 W)) (hv : ∀ᶠ q in l, (Z q i).2 = v) : v = (W i).2 :=
  tendsto_nhds_unique (tendsto_const_nhds.congr' (hv.mono fun _ h ↦ h.symm))
    ((continuous_snd.tendsto _).comp (tendsto_pi_nhds.1 hZ i))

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
  have hv (i : Fin N) : (Z r i).2 = (Z t i).2 :=
    snd_eq_of_tendsto (l := 𝓝[>] t)
      ((hZ.continuousWithinAt_Ioi t ht).tendsto.mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsGT htr) fun q hq ↦ ⟨hI (Ioo_subset_Ioc_self hq), hq.1⟩)))
      (eventually_of_mem (Ioo_mem_nhdsGT htr) fun q hq ↦ hconst q (Ioo_subset_Ioc_self hq) i)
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
  have hv (i : Fin N) : (Z r i).2 = (contactScatter d ε (Z t) i).2 :=
    snd_eq_of_tendsto (l := 𝓝[<] t)
      ((hZ.tendsto_contactScatter t ht).mono_left (nhdsWithin_le_of_mem
        (mem_of_superset (Ioo_mem_nhdsLT hrt) fun q hq ↦ ⟨hI (Ioo_subset_Ico_self hq), hq.2⟩)))
      (eventually_of_mem (Ioo_mem_nhdsLT hrt) fun q hq ↦ hconst q (Ioo_subset_Ico_self hq) i)
  funext i
  rw [freeFlow_apply]
  refine Prod.ext ?_ (hv i)
  have hx := hZ.fst_eq_add_cover_integral r hrJ t ht hrt.le i
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ (Z r i).2) hrt.le
      fun q hq ↦ hconst q (Ioo_subset_Ico_self hq) i, intervalIntegral.integral_const] at hx
  rw [contactScatter_fst, ← hv i, hx]
  -- the two displacements add up to `(t - r) + (r - t) = 0`
  simp [add_assoc, ← map_add, ← add_smul]

/-- **Free motion around each time**: near a time `t` of an order-connected `J`, a trajectory is
the free motion of its state at `t` after `t` and of the contact scattering of that state before
`t`. -/
theorem IsTrajectory.eventually_eq_freeFlow_nhdsWithin (hZ : IsTrajectory d ε J Z)
    (hJ : J.OrdConnected) {t : ℝ} (ht : t ∈ J) :
    ∀ᶠ r in 𝓝[J] t,
      Z r = freeFlow d X N (r - t) (if r < t then contactScatter d ε (Z t) else Z t) := by
  rw [← nhdsWithinLT_sup_nhdsWithinGE, eventually_sup]
  constructor
  · filter_upwards [hZ.eventually_eq_freeFlow_contactScatter_nhdsWithin_Iio hJ ht,
      self_mem_nhdsWithin] with r hr hrt
    rwa [ite_eq_left (show r < t from hrt.2)]
  · filter_upwards [hZ.eventually_eq_freeFlow_nhdsWithin_Ici hJ ht, self_mem_nhdsWithin]
      with r hr hrt
    rwa [ite_eq_right (not_lt.2 hrt.2)]

/-- **The velocities of a trajectory are interval integrable** between any two times of an
order-connected set of times. -/
theorem IsTrajectory.intervalIntegrable_snd (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (i : Fin N) :
    IntervalIntegrable (fun r ↦ (Z r i).2) volume s t := by
  refine hJ.isPreconnected.induction₂
    (fun a b ↦ IntervalIntegrable (fun r ↦ (Z r i).2) volume a b) (fun a ha ↦ ?_)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun _ _ _ _ h ↦ h.symm) hs ht
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhdsWithin_iff.1 (hZ.eventually_eq_freeFlow_nhdsWithin hJ ha)
  filter_upwards [inter_mem_nhdsWithin J (Metric.ball_mem_nhds a hδ)] with b hb
  -- Between `a` and a nearby time `b` the velocity is constant.
  have hsub : uIcc a b ⊆ Metric.ball a δ ∩ J := subset_inter
    ((convex_ball a δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ) hb.2)
    (hJ.uIcc_subset ha hb.1)
  refine IntervalIntegrable.congr_uIoo (intervalIntegrable_const
    (c := ((if b < a then contactScatter d ε (Z a) else Z a) i).2)) fun r hr ↦ ?_
  have h : Z r = freeFlow d X N (r - a) (if r < a then contactScatter d ε (Z a) else Z a) :=
    hball (hsub (uIoo_subset_uIcc_self hr))
  simp only [h, freeFlow_snd, lt_iff_lt_of_mem_uIoo hr]

/-- The **velocity jumps** of a path on `J`: the times of `J` near which the velocities within `J`
are not constant. -/
def velocityJumps (J : Set ℝ) (Z : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d)) : Set ℝ :=
  {t ∈ J | ¬ ∀ᶠ r in 𝓝[J] t, ∀ i, (Z r i).2 = (Z t i).2}

omit [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X] [BorelSpace X]
  [FlatPositionSpace d X] in
@[simp]
theorem mem_velocityJumps_iff {t : ℝ} :
    t ∈ velocityJumps J Z ↔ t ∈ J ∧ ¬ ∀ᶠ r in 𝓝[J] t, ∀ i, (Z r i).2 = (Z t i).2 :=
  Iff.rfl

omit [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X] [BorelSpace X]
  [FlatPositionSpace d X] in
/-- The velocity jumps of a path on `J` are times of `J`. -/
theorem velocityJumps_subset : velocityJumps J Z ⊆ J :=
  sep_subset _ _

/-- **The velocities of a trajectory** on an order-connected `J` **jump finitely often in bounded
time.** -/
theorem IsTrajectory.finite_velocityJumps_inter_Icc (hZ : IsTrajectory d ε J Z)
    (hJ : J.OrdConnected) (a b : ℝ) : (velocityJumps J Z ∩ Icc a b).Finite := by
  obtain ⟨T, -, hTfin, hT⟩ := hZ.exists_snd_eq
  refine (hTfin a b).subset fun t ht ↦
    ⟨by_contra fun htT ↦ (mem_velocityJumps_iff.1 ht.1).2 ?_, ht.2⟩
  -- Near a time outside `T` there are no times of `T`.
  have hev : ∀ᶠ r in 𝓝 t, r ∉ T := by
    rw [← nhdsNE_sup_pure, eventually_sup, eventually_pure]
    exact ⟨eventually_nhdsNE_notMem_of_finite_inter_Icc hTfin t, htT⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [inter_mem_nhdsWithin J (Metric.ball_mem_nhds t hδ)] with r hr
  exact hT (J ∩ Metric.ball t δ) inter_subset_left (hJ.inter (convex_ball t δ).ordConnected)
    (disjoint_left.2 fun q hq ↦ hball q hq.2) r hr t
    ⟨velocityJumps_subset ht.1, Metric.mem_ball_self hδ⟩

/-- At a time of an order-connected `J` that is neither the least time of `J` nor a velocity jump,
the contact scattering fixes the state of a trajectory. -/
theorem IsTrajectory.contactScatter_eq_self (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected)
    {p t : ℝ} (hp : p ∈ J) (hpt : p < t) (ht : t ∈ J) (hjump : t ∉ velocityJumps J Z) :
    contactScatter d ε (Z t) = Z t := by
  have hne : (𝓝[J ∩ Iio t] t).NeBot := by
    refine NeBot.mono (nhdsLT_neBot_of_exists_lt ⟨p, hpt⟩) (nhdsWithin_le_of_mem ?_)
    exact mem_of_superset (Ioo_mem_nhdsLT hpt) fun r hr ↦ ⟨hJ.out hp ht (Ioo_subset_Icc_self hr),
      hr.2⟩
  have hev : ∀ᶠ r in 𝓝[J] t, ∀ i, (Z r i).2 = (Z t i).2 :=
    by_contra fun h ↦ hjump (mem_velocityJumps_iff.2 ⟨ht, h⟩)
  obtain ⟨r, hr, hr'⟩ := ((hev.filter_mono (nhdsWithin_mono t inter_subset_left)).and
    (hZ.eventually_eq_freeFlow_contactScatter_nhdsWithin_Iio hJ ht)).exists
  refine funext fun i ↦ Prod.ext (contactScatter_fst ε _ i) ?_
  rw [← hr i, hr', freeFlow_snd]

/-- **The contact scattering fixes the state of a trajectory** on an order-connected `J` away from
finitely many times in every bounded interval. -/
theorem IsTrajectory.finite_contactScatter_ne_inter_Icc (hZ : IsTrajectory d ε J Z)
    (hJ : J.OrdConnected) (a b : ℝ) :
    ({t ∈ J | contactScatter d ε (Z t) ≠ Z t} ∩ Icc a b).Finite := by
  -- The exceptional times are velocity jumps, or the least time of `J`.
  have hleast : {t ∈ J | ∀ p ∈ J, t ≤ p}.Finite :=
    Subsingleton.finite fun s hs t ht ↦ le_antisymm (hs.2 t ht.1) (ht.2 s hs.1)
  refine ((hZ.finite_velocityJumps_inter_Icc hJ a b).union hleast).subset fun t ht ↦ ?_
  by_cases h : ∀ p ∈ J, t ≤ p
  · exact Or.inr ⟨ht.1.1, h⟩
  · push Not at h
    obtain ⟨p, hp, hpt⟩ := h
    exact Or.inl ⟨by_contra fun hjump ↦ ht.1.2 (hZ.contactScatter_eq_self hJ hp hpt ht.1.1 hjump),
      ht.2⟩

/-- **Free motion between contacts**: on an order-connected `J`, a trajectory that has no contact
at the times of `J` after `s` is the free motion of its state at `s` from `s` on,
`Z(t) = S_{t − s} Z(s)`. Restrict a trajectory with `TauCeti.HardSphere.IsTrajectory.mono` to
apply this on an interval free of contacts. -/
theorem IsTrajectory.eq_freeFlow (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected) {s : ℝ}
    (hs : s ∈ J) (hc : ∀ q ∈ J, s < q → contactPairs ε (Z q) = ∅) {t : ℝ} (ht : t ∈ J)
    (hst : s ≤ t) : Z t = freeFlow d X N (t - s) (Z s) := by
  -- `S_{-r} Z(r)` is locally constant on the times of `J` from `s` on
  have hK : (J ∩ Ici s).OrdConnected := hJ.inter ordConnected_Ici
  have key : freeFlow d X N (-s) (Z s) = freeFlow d X N (-t) (Z t) := by
    refine hK.isPreconnected.induction₂ (fun a b ↦ freeFlow d X N (-a) (Z a) =
      freeFlow d X N (-b) (Z b)) (fun a ha ↦ ?_) (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
      (fun _ _ _ _ h ↦ h.symm) ⟨hs, le_rfl⟩ ⟨ht, hst⟩
    filter_upwards [nhdsWithin_mono a inter_subset_left
      (hZ.eventually_eq_freeFlow_nhdsWithin hJ ha.1), self_mem_nhdsWithin] with r hr hrK
    rw [hr, ← Flow.map_add, show -r + (r - a) = -a by ring]
    split_ifs with hra
    · rw [contactScatter_of_contactPairs_eq_empty (hc a ha.1 (hrK.2.trans_lt hra))]
    · rfl
  rw [sub_eq_add_neg, Flow.map_add, key, ← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]

/-- The velocities of a trajectory are constant on every order-connected set of times without
contacts. -/
theorem IsTrajectory.snd_eq_of_contactPairs_eq_empty (hZ : IsTrajectory d ε J Z) {I : Set ℝ}
    (hIJ : I ⊆ J) (hI : I.OrdConnected) (hc : ∀ t ∈ I, contactPairs ε (Z t) = ∅) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) (i : Fin N) : (Z s i).2 = (Z t i).2 := by
  rcases le_total s t with hst | hts
  · rw [(hZ.mono hIJ).eq_freeFlow hI hs (fun q hq _ ↦ hc q hq) ht hst, freeFlow_snd]
  · rw [(hZ.mono hIJ).eq_freeFlow hI ht (fun q hq _ ↦ hc q hq) hs hts, freeFlow_snd]

/-- **The contact scattering moves the state of a trajectory exactly at the contact times.** -/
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
theorem IsTrajectory.finite_contactTimes_inter_Icc (hZ : IsTrajectory d ε J Z)
    (hJ : J.OrdConnected) (a b : ℝ) :
    ({t ∈ J | (contactPairs ε (Z t)).Nonempty} ∩ Icc a b).Finite :=
  (hZ.finite_contactScatter_ne_inter_Icc hJ a b).subset fun _ ht ↦
    ⟨⟨ht.1.1, (hZ.contactScatter_ne_self_iff ht.1.1).2 ht.1.2⟩, ht.2⟩

/-- **Every contact is a velocity jump**: at a contact time of a trajectory on an order-connected
`J`, other than the least time of `J`, the velocities are not constant near that time. -/
theorem IsTrajectory.mem_velocityJumps_of_contactPairs_nonempty (hZ : IsTrajectory d ε J Z)
    (hJ : J.OrdConnected) {p t : ℝ} (hp : p ∈ J) (hpt : p < t) (ht : t ∈ J)
    (h : (contactPairs ε (Z t)).Nonempty) : t ∈ velocityJumps J Z :=
  by_contra fun hjump ↦
    (hZ.contactScatter_ne_self_iff ht).2 h (hZ.contactScatter_eq_self hJ hp hpt ht hjump)

/-- If the velocity of the particle `i` is constant on a set `I` of times that contains the open
interval between each of its points and `t`, the position of `i` is continuous within `I` at `t`. -/
private theorem continuousWithinAt_fst {I : Set ℝ} {t : ℝ} {i : Fin N}
    (hfst : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → (Z t i).1 = (Z s i).1 + cover (∫ r in s..t, (Z r i).2))
    (ht : t ∈ J) (hIJ : I ⊆ J) (hI : ∀ r ∈ I, uIoo r t ⊆ I)
    (hconst : ∀ r ∈ I, ∀ q ∈ I, (Z r i).2 = (Z q i).2) :
    ContinuousWithinAt (fun r ↦ (Z r i).1) I t := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · rw [ContinuousWithinAt, nhdsWithin_empty]
    exact tendsto_bot
  -- On `I` the position moves with the constant velocity `v`.
  set v := (Z q i).2
  have hpos : ∀ r ∈ I, (Z r i).1 = (Z t i).1 + cover ((r - t) • v) := by
    intro r hr
    have hv : ∀ p ∈ uIoo r t, (Z p i).2 = v := fun p hp ↦ hconst p (hI r hr hp) q hq
    rcases le_total r t with hrt | htr
    · rw [uIoo_of_le hrt] at hv
      rw [hfst r (hIJ hr) t ht hrt, intervalIntegral.integral_congr_Ioo_of_le hrt hv,
        intervalIntegral.integral_const, add_assoc, ← map_add, ← add_smul]
      simp
    · rw [uIoo_of_ge htr] at hv
      rw [hfst t ht r (hIJ hr) htr, intervalIntegral.integral_congr_Ioo_of_le htr hv,
        intervalIntegral.integral_const]
  have hcover := (lipschitzWith_cover (d := d) (X := X)).continuous
  have hcont : Continuous fun r : ℝ ↦ (Z t i).1 + cover ((r - t) • v) := by fun_prop
  exact hcont.continuousWithinAt.congr hpos (by simp)

/-- **Continuity of positions**: on an order-connected `J`, if the positions are the time integrals
of velocities that are constant on the order-connected parts of `J` avoiding a set of times finite
in every bounded interval, then the positions are continuous on `J`. -/
theorem continuousOn_fst_of_exists_snd_eq (hJ : J.OrdConnected)
    (hfst : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → ∀ i,
      (Z t i).1 = (Z s i).1 + cover (∫ r in s..t, (Z r i).2))
    (hsnd : ∃ T ⊆ J, (∀ a b, (T ∩ Icc a b).Finite) ∧
      ∀ I ⊆ J, I.OrdConnected → Disjoint I T → ∀ s ∈ I, ∀ t ∈ I, ∀ i, (Z s i).2 = (Z t i).2)
    (i : Fin N) : ContinuousOn (fun r ↦ (Z r i).1) J := by
  obtain ⟨T, -, hTfin, hT⟩ := hsnd
  intro t ht
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhdsWithin_iff.1 (eventually_nhdsNE_notMem_of_finite_inter_Icc hTfin t)
  -- On each side `A` of `t`, the times of `J` within `δ` avoid `T`, so the velocity is constant.
  have hside (A : Set ℝ) (hA : A.OrdConnected) (htA : t ∉ A) (hAt : ∀ r ∈ A, uIoo r t ⊆ A) :
      ContinuousWithinAt (fun r ↦ (Z r i).1) (J ∩ Metric.ball t δ ∩ A) t :=
    continuousWithinAt_fst (fun s hs t ht hst ↦ hfst s hs t ht hst i) ht
      (inter_subset_left.trans inter_subset_left)
      (fun r hr q hq ↦ ⟨⟨hJ.uIcc_subset hr.1.1 ht (uIoo_subset_uIcc_self hq),
        (convex_ball t δ).ordConnected.uIcc_subset hr.1.2 (Metric.mem_ball_self hδ)
          (uIoo_subset_uIcc_self hq)⟩, hAt r hr.2 hq⟩)
      fun r hr q hq ↦ hT _ (inter_subset_left.trans inter_subset_left)
        ((hJ.inter (convex_ball t δ).ordConnected).inter hA)
        (disjoint_left.2 fun p hp ↦ hball ⟨hp.1.2, fun hpt ↦ htA (mem_singleton_iff.1 hpt ▸ hp.2)⟩)
        r hr q hq i
  have hleft := hside (Iio t) ordConnected_Iio self_notMem_Iio fun r hr q hq ↦ by
    rw [uIoo_of_le (le_of_lt hr)] at hq
    exact hq.2
  have hright := hside (Ioi t) ordConnected_Ioi self_notMem_Ioi fun r hr q hq ↦ by
    rw [uIoo_of_ge (le_of_lt hr)] at hq
    exact hq.1
  refine (continuousWithinAt_insert_self.2 (hleft.union hright)).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)]
    with r hr hrb
  rcases lt_trichotomy r t with hrt | rfl | hrt
  exacts [Or.inr (Or.inl ⟨⟨hr, hrb⟩, hrt⟩), Or.inl rfl, Or.inr (Or.inr ⟨⟨hr, hrb⟩, hrt⟩)]

/-- **Continuity of positions**: along a trajectory on an order-connected `J`, every position is
continuous on `J`. -/
theorem IsTrajectory.continuousOn_fst (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected)
    (i : Fin N) : ContinuousOn (fun t ↦ (Z t i).1) J :=
  continuousOn_fst_of_exists_snd_eq hJ hZ.fst_eq_add_cover_integral hZ.exists_snd_eq i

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
