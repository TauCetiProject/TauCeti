/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Trajectory.Basic
import TauCeti.Dynamics.HardSphere.Trajectory.Uniqueness

/-!
# Gluing hard-sphere trajectories

Being a hard-sphere trajectory on an order-connected set of times `J`
(`TauCeti.HardSphere.IsTrajectory`) depends only on the values at the times of `J`
(`TauCeti.HardSphere.IsTrajectory.congr`) and is a local condition:

* a path that is a trajectory on the times of `J` up to `b` and on the times of `J` from `b` on is a
  trajectory on `J` (`TauCeti.HardSphere.isTrajectory_of_Iic_of_Ici`), so trajectories on `[a, b]`
  and `[b, c]` that agree at `b` glue to a trajectory on `[a, c]`
  (`TauCeti.HardSphere.IsTrajectory.glue`);
* a path that is a trajectory on `J ∩ [a, b]` for all `a ≤ b` is a trajectory on `J`
  (`TauCeti.HardSphere.isTrajectory_of_forall_Icc`). With uniqueness, trajectories through a state
  on all bounded parts of `J` give one on `J`
  (`TauCeti.HardSphere.exists_isTrajectory_of_forall_Icc`), in particular on `ℝ`.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] {ε : ℝ} {J : Set ℝ}
  {Z Z' : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d)}

/-- Being a trajectory on an order-connected set of times depends only on the values at these
times. -/
theorem IsTrajectory.congr (hZ : IsTrajectory d ε J Z) (hJ : J.OrdConnected) (h : EqOn Z Z' J) :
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

/-! ### Gluing at one time -/

omit [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X] [BorelSpace X]
  [FlatPositionSpace d X] in
/-- Velocities that are piecewise constant before and after a time `b` are piecewise constant. -/
private theorem exists_snd_eq_of_Iic_of_Ici {b : ℝ}
    (h₁ : ∃ T ⊆ J ∩ Iic b, (∀ a c, (T ∩ Icc a c).Finite) ∧ ∀ I ⊆ J ∩ Iic b, I.OrdConnected →
      Disjoint I T → ∀ s ∈ I, ∀ t ∈ I, ∀ i, (Z s i).2 = (Z t i).2)
    (h₂ : ∃ T ⊆ J ∩ Ici b, (∀ a c, (T ∩ Icc a c).Finite) ∧ ∀ I ⊆ J ∩ Ici b, I.OrdConnected →
      Disjoint I T → ∀ s ∈ I, ∀ t ∈ I, ∀ i, (Z s i).2 = (Z t i).2) :
    ∃ T ⊆ J, (∀ a c, (T ∩ Icc a c).Finite) ∧ ∀ I ⊆ J, I.OrdConnected →
      Disjoint I T → ∀ s ∈ I, ∀ t ∈ I, ∀ i, (Z s i).2 = (Z t i).2 := by
  obtain ⟨T₁, hTJ₁, hTfin₁, hT₁⟩ := h₁
  obtain ⟨T₂, hTJ₂, hTfin₂, hT₂⟩ := h₂
  refine ⟨T₁ ∪ T₂ ∪ (J ∩ {b}), union_subset (union_subset (hTJ₁.trans inter_subset_left)
    (hTJ₂.trans inter_subset_left)) inter_subset_left, fun a c ↦ ?_, fun I hI hIc hIT ↦ ?_⟩
  · rw [union_inter_distrib_right, union_inter_distrib_right]
    exact ((hTfin₁ a c).union (hTfin₂ a c)).union
      ((finite_singleton b).subset (inter_subset_left.trans inter_subset_right))
  · rw [disjoint_union_right, disjoint_union_right] at hIT
    have hb : b ∉ I := fun hb ↦ disjoint_left.1 hIT.2 hb ⟨hI hb, rfl⟩
    -- `I` lies on one side of `b`.
    by_cases hside : I ⊆ Iic b
    · exact hT₁ I (subset_inter hI hside) hIc hIT.1.1
    · obtain ⟨c, hc, hcb⟩ := not_subset.1 hside
      refine hT₂ I (subset_inter hI fun r hr ↦ ?_) hIc hIT.1.2
      exact le_of_not_gt fun hrb ↦ hb (hIc.out hr hc ⟨hrb.le, (not_le.1 hcb).le⟩)

/-- **Being a trajectory is local at a time `b`**: a path that is a trajectory on the times up to
`b` and on the times from `b` on of an order-connected set `J` is a trajectory on `J`. -/
theorem isTrajectory_of_Iic_of_Ici (hJ : J.OrdConnected) {b : ℝ}
    (h₁ : IsTrajectory d ε (J ∩ Iic b) Z) (h₂ : IsTrajectory d ε (J ∩ Ici b) Z) :
    IsTrajectory d ε J Z where
  mem_hardCoreSet t ht := (le_total t b).elim (fun h ↦ h₁.mem_hardCoreSet t ⟨ht, h⟩)
    fun h ↦ h₂.mem_hardCoreSet t ⟨ht, h⟩
  fst_eq_add_cover_integral s hs t ht hst i := by
    rcases le_total t b with htb | hbt
    · exact h₁.fst_eq_add_cover_integral s ⟨hs, hst.trans htb⟩ t ⟨ht, htb⟩ hst i
    rcases le_total b s with hbs | hsb
    · exact h₂.fst_eq_add_cover_integral s ⟨hs, hbs⟩ t ⟨ht, hbt⟩ hst i
    have hb : b ∈ J := hJ.out hs ht ⟨hsb, hbt⟩
    rw [h₂.fst_eq_add_cover_integral b ⟨hb, le_rfl⟩ t ⟨ht, hbt⟩ hbt i,
      h₁.fst_eq_add_cover_integral s ⟨hs, hsb⟩ b ⟨hb, le_rfl⟩ hsb i, add_assoc, ← map_add,
      intervalIntegral.integral_add_adjacent_intervals
        (h₁.intervalIntegrable_snd (hJ.inter ordConnected_Iic) ⟨hs, hsb⟩ ⟨hb, le_rfl⟩ i)
        (h₂.intervalIntegrable_snd (hJ.inter ordConnected_Ici) ⟨hb, le_rfl⟩ ⟨ht, hbt⟩ i)]
  exists_snd_eq := exists_snd_eq_of_Iic_of_Ici h₁.exists_snd_eq h₂.exists_snd_eq
  isContactMatching t ht := (le_total t b).elim (fun h ↦ h₁.isContactMatching t ⟨ht, h⟩)
    fun h ↦ h₂.isContactMatching t ⟨ht, h⟩
  normalVelocity_pos t ht := (le_total t b).elim (fun h ↦ h₁.normalVelocity_pos t ⟨ht, h⟩)
    fun h ↦ h₂.normalVelocity_pos t ⟨ht, h⟩
  continuousWithinAt_Ioi t ht := by
    rcases lt_or_ge t b with htb | hbt
    · refine (h₁.continuousWithinAt_Ioi t ⟨ht, htb.le⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)]
        with r hr hrb
      exact ⟨⟨hr.1, le_of_lt hrb⟩, hr.2⟩
    · exact (h₂.continuousWithinAt_Ioi t ⟨ht, hbt⟩).mono fun r hr ↦
        ⟨⟨hr.1, hbt.trans (le_of_lt hr.2)⟩, hr.2⟩
  tendsto_contactScatter t ht := by
    rcases le_or_gt t b with htb | hbt
    · exact (h₁.tendsto_contactScatter t ⟨ht, htb⟩).mono_left (nhdsWithin_mono t fun r hr ↦
        ⟨⟨hr.1, (le_of_lt hr.2).trans htb⟩, hr.2⟩)
    · refine (h₂.tendsto_contactScatter t ⟨ht, hbt.le⟩).mono_left (nhdsWithin_le_of_mem ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hbt)]
        with r hr hrb
      exact ⟨⟨hr.1, le_of_lt hrb⟩, hr.2⟩

/-- **Gluing of trajectories**: trajectories on `[a, b]` and on `[b, c]` that agree at `b` form a
trajectory on `[a, c]`. -/
theorem IsTrajectory.glue {a b c : ℝ} (hZ : IsTrajectory d ε (Icc a b) Z)
    (hZ' : IsTrajectory d ε (Icc b c) Z') (h : Z b = Z' b) :
    IsTrajectory d ε (Icc a c) fun t ↦ if t ≤ b then Z t else Z' t := by
  refine isTrajectory_of_Iic_of_Ici (b := b) ordConnected_Icc ?_ ?_
  · refine (hZ.mono fun t (ht : t ∈ Icc a c ∩ Iic b) ↦ ⟨ht.1.1, ht.2⟩).congr
      (ordConnected_Icc.inter ordConnected_Iic) fun t ht ↦ ?_
    simp only [show t ≤ b from ht.2, ↓reduceIte]
  · refine (hZ'.mono fun t (ht : t ∈ Icc a c ∩ Ici b) ↦ ⟨ht.2, ht.1.2⟩).congr
      (ordConnected_Icc.inter ordConnected_Ici) fun t ht ↦ ?_
    rcases (show b ≤ t from ht.2).eq_or_lt with rfl | hbt
    · simp only [le_refl, ↓reduceIte, h]
    · simp only [hbt.not_ge, ↓reduceIte]

/-! ### Trajectories on all bounded parts of a set of times -/

/-- **Being a trajectory is a condition on bounded sets of times**: a path that is a trajectory on
`J ∩ [a, b]` for all `a` and `b` is a trajectory on `J`. -/
theorem isTrajectory_of_forall_Icc (hJ : J.OrdConnected)
    (h : ∀ a b, IsTrajectory d ε (J ∩ Icc a b) Z) : IsTrajectory d ε J Z := by
  have hself (t : ℝ) (ht : t ∈ J) : t ∈ J ∩ Icc (t - 1) (t + 1) :=
    ⟨ht, (sub_one_lt t).le, (lt_add_one t).le⟩
  have hnhds (t : ℝ) (A : Set ℝ) :
      𝓝[J ∩ Icc (t - 1) (t + 1) ∩ A] t = 𝓝[J ∩ A] t := by
    rw [inter_right_comm]
    exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
      (Icc_mem_nhds (sub_one_lt t) (lt_add_one t)))
  refine
    { mem_hardCoreSet := fun t ht ↦ (h _ _).mem_hardCoreSet t (hself t ht)
      fst_eq_add_cover_integral := fun s hs t ht hst ↦
        (h s t).fst_eq_add_cover_integral s ⟨hs, le_rfl, hst⟩ t ⟨ht, hst, le_rfl⟩ hst
      exists_snd_eq := ⟨velocityJumps J Z, velocityJumps_subset, fun a b ↦ ?_,
        fun I hI hIc hIT s hs t ht ↦ ?_⟩
      isContactMatching := fun t ht ↦ (h _ _).isContactMatching t (hself t ht)
      normalVelocity_pos := fun t ht ↦ (h _ _).normalVelocity_pos t (hself t ht)
      continuousWithinAt_Ioi := fun t ht ↦ ?_
      tendsto_contactScatter := fun t ht ↦ ?_ }
  · refine ((h (a - 1) (b + 1)).finite_velocityJumps_inter_Icc
      (hJ.inter ordConnected_Icc) a b).subset ?_
    rintro t ⟨ht, hta, htb⟩
    obtain ⟨htJ, hjump⟩ := mem_velocityJumps_iff.1 ht
    refine ⟨mem_velocityJumps_iff.2 ⟨⟨htJ, by linarith, by linarith⟩, fun hev ↦ hjump ?_⟩, hta, htb⟩
    rwa [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
      (Icc_mem_nhds (by linarith) (by linarith)))] at hev
  · -- On `I` the velocities are locally constant.
    refine hIc.isPreconnected.induction₂ (fun a b ↦ ∀ i, (Z a i).2 = (Z b i).2) (fun a ha ↦ ?_)
      (fun _ _ _ _ _ _ h₁ h₂ i ↦ (h₁ i).trans (h₂ i)) (fun _ _ _ _ h i ↦ (h i).symm) hs ht
    have hev : ∀ᶠ r in 𝓝[J] a, ∀ i, (Z r i).2 = (Z a i).2 :=
      by_contra fun hev ↦ disjoint_left.1 hIT ha (mem_velocityJumps_iff.2 ⟨hI ha, hev⟩)
    exact (hev.filter_mono (nhdsWithin_mono a hI)).mono fun r hr i ↦ (hr i).symm
  · have := (h _ _).continuousWithinAt_Ioi t (hself t ht)
    rwa [ContinuousWithinAt, hnhds] at this
  · have := (h _ _).tendsto_contactScatter t (hself t ht)
    rwa [hnhds] at this

/-- **Trajectories on bounded times give a trajectory on all times**: if for all `a ≤ t₀ ≤ b` some
trajectory on `J ∩ [a, b]` passes through the state `W` at time `t₀`, then some trajectory on `J`
does. By uniqueness the given trajectories agree where they are both defined. -/
theorem exists_isTrajectory_of_forall_Icc (hJ : J.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    {W : Fin N → X × EuclideanSpace ℝ (Fin d)}
    (h : ∀ a b, a ≤ t₀ → t₀ ≤ b → ∃ γ, IsTrajectory d ε (J ∩ Icc a b) γ ∧ γ t₀ = W) :
    ∃ γ, IsTrajectory d ε J γ ∧ γ t₀ = W := by
  choose! γ hγ hγ₀ using h
  -- The value at `t` of the trajectory on the times between `t₀` and `t`.
  let Γ : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d) := fun t ↦ γ (min t₀ t) (max t₀ t) t
  have hΓ {a b : ℝ} (ha : a ≤ t₀) (hb : t₀ ≤ b) : EqOn (γ a b) Γ (J ∩ Icc a b) := by
    intro t ht
    have hsub : J ∩ Icc (min t₀ t) (max t₀ t) ⊆ J ∩ Icc a b :=
      inter_subset_inter_right _ (Icc_subset_Icc (le_min ha ht.2.1) (max_le hb ht.2.2))
    exact ((hγ a b ha hb).mono hsub).eqOn (hJ.inter ordConnected_Icc)
      (hγ _ _ (min_le_left _ _) (le_max_left _ _))
      ⟨ht₀, min_le_left _ _, le_max_left _ _⟩
      ((hγ₀ a b ha hb).trans (hγ₀ _ _ (min_le_left _ _) (le_max_left _ _)).symm)
      ⟨ht.1, min_le_right _ _, le_max_right _ _⟩
  refine ⟨Γ, isTrajectory_of_forall_Icc hJ fun a b ↦ ?_,
    hγ₀ _ _ (min_le_left _ _) (le_max_left _ _)⟩
  exact ((hγ (min a t₀) (max b t₀) (min_le_right _ _) (le_max_right _ _)).congr
    (hJ.inter ordConnected_Icc) (hΓ (min_le_right _ _) (le_max_right _ _))).mono
    (inter_subset_inter_right _ (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)))

end TauCeti.HardSphere
