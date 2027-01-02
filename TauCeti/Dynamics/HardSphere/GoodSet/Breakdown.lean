/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.GoodSet.Basic
import TauCeti.Dynamics.HardSphere.Configurations.Contact.SignedScatter
import TauCeti.Dynamics.HardSphere.FreeFlow.Contact
import TauCeti.Dynamics.HardSphere.Trajectory.Gluing
import TauCeti.Dynamics.HardSphere.Trajectory.SingleCollision
import TauCeti.Dynamics.HardSphere.Trajectory.Symmetries
import TauCeti.Dynamics.HardSphere.Trajectory.Uniqueness

/-!
# Which hard-sphere configurations are not good

Hard-sphere dynamics **breaks down** after a configuration `Z` if the trajectory that starts at `Z`
exists up to a time `T > 0`, but either has infinitely many contact times before `T`, or tends at
`T` to a configuration with a grazing contact or with a sphere that touches two others
(`TauCeti.HardSphere.BreaksDown`).

A configuration of the hard-core set is good, that is, some trajectory for all times passes through
it, if and only if its contact pairs form a matching and are outgoing and the dynamics breaks down
neither after it nor after its time reversal
(`TauCeti.HardSphere.mem_goodSet_iff_not_breaksDown`). So the bad configurations are those with a
triple, grazing or incoming contact, and those whose motion breaks down in the past or in the
future. Nothing is assumed on the diameter `ε`.

The proof extends a trajectory on `[0, T)` with finitely many contact times past `T`. After its last
contact it is a free motion, so it has a limit at `T`. If the contacts of the limit form a matching
and none is grazing, they are incoming, the scattered limit has outgoing contacts only, and its free
motion is strictly separated for a short time.

## Main results

* `TauCeti.HardSphere.IsTrajectory.not_breaksDown`: the dynamics does not break down along a
  trajectory on `[0, ∞)`.
* `TauCeti.HardSphere.exists_isTrajectory_Ici_iff`: a trajectory on `[0, ∞)` starts at `Z` if and
  only if the contacts of `Z` form a matching and are outgoing and the dynamics does not break down
  after `Z`.
* `TauCeti.HardSphere.mem_goodSet_iff_not_breaksDown`: the description of the good set.

## References

* I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, Zurich Lectures in Advanced Mathematics, EMS 2013; arXiv:1208.5753v2,
  §4.1, where the grazing contacts, the contacts of more than two particles and the accumulation of
  contact times are the pathologies of the hard-sphere dynamics.
-/

public section

open Filter Set Topology

namespace TauCeti.HardSphere

open _root_.HardSphere FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureTheory.MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X] {ε : ℝ} {Z W : Fin N → X × EuclideanSpace ℝ (Fin d)}

/-! ### Extension of trajectories -/

/-- **Passing through a collision**: if the contact pairs of a weakly separated configuration `W`
form a matching without grazing pairs, and the free motion of `W` is strictly separated just before
time `0`, then this motion continues as a trajectory after time `0`. -/
private theorem exists_isTrajectory_Ioo (hW : W ∈ hardCoreSet ε N) (hM : IsContactMatching ε W)
    (hng : ∀ i j, s(i, j) ∈ contactPairs ε W → normalVelocity d ε W i j ≠ 0) {η : ℝ} (hη : 0 < η)
    (hopen : ∀ t ∈ Ioo (-η) 0, freeFlow d X N t W ∈ openHardCoreSet ε N) :
    ∃ δ > 0, ∃ γ, IsTrajectory d ε (Ioo (-η) δ) γ ∧
      ∀ t ∈ Ioo (-η) 0, γ t = freeFlow d X N t W := by
  have hpos (i : Fin N) : (contactScatter d ε W i).1 = (W i).1 := contactScatter_fst ε W i
  have hW' : contactScatter d ε W ∈ hardCoreSet ε N := (mem_hardCoreSet_congr hpos).2 hW
  -- The contacts of `W` are incoming, so those of the scattered state are outgoing.
  have hout : ∀ i j, s(i, j) ∈ contactPairs ε (contactScatter d ε W) →
      0 < normalVelocity d ε (contactScatter d ε W) i j := by
    intro i j hij
    rw [contactPairs_congr hpos] at hij
    rw [normalVelocity_contactScatter hM hij, neg_pos]
    refine (hng i j hij).lt_of_le (not_lt.1 fun hv ↦ ?_)
    obtain ⟨t, hlt, ht⟩ := ((eventually_dist_freeFlow_lt hij hv).and
      (Ioo_mem_nhdsLT (neg_neg_of_pos hη))).exists
    exact hlt.not_gt (mem_openHardCoreSet_iff.1 (hopen t ht) (mk_mem_contactPairs.1 hij).1)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_freeFlow_mem_openHardCoreSet hW' hout)
  refine ⟨δ, hδ, _, isTrajectory_freeFlow_ite hW' ((isContactMatching_congr hpos).2 hM) hout
    (fun t ht h0 ↦ ?_) (fun t ht h0 ↦ hsub ⟨h0, ht.2⟩), fun t ht ↦ ?_⟩
  · rw [contactScatter_contactScatter]
    exact hopen t ⟨ht.1, h0⟩
  · simp [ht.2]

/-! ### Breakdown -/

/-- Hard-sphere dynamics **breaks down** after the configuration `Z`: for some time `T > 0`, a
trajectory on `[0, T)` starts at `Z` and either has infinitely many contact times, or tends at `T`
to a configuration in which some sphere touches two others or some contact is grazing. As a
trajectory has finitely many contact times in every bounded interval, only its restrictions to
`[0, b]` with `b < T` are asked to be trajectories. -/
def BreaksDown (d : ℕ) [FlatPositionSpace d X] (ε : ℝ)
    (Z : Fin N → X × EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ T > 0, ∃ γ : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d), γ 0 = Z ∧
    (∀ b < T, IsTrajectory d ε (Icc 0 b) γ) ∧
    ({t ∈ Ico 0 T | (contactPairs ε (γ t)).Nonempty}.Infinite ∨
      ∃ W, Tendsto γ (𝓝[<] T) (𝓝 W) ∧ (¬ IsContactMatching ε W ∨
        ∃ i j, s(i, j) ∈ contactPairs ε W ∧ normalVelocity d ε W i j = 0))

/-- The dynamics breaks down after `Z` if some trajectory on `[0, T)` from `Z` has infinitely many
contact times or a limit at `T` with a grazing contact or a sphere that touches two others. -/
theorem breaksDown_iff : BreaksDown d ε Z ↔
    ∃ T > 0, ∃ γ : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d), γ 0 = Z ∧
      (∀ b < T, IsTrajectory d ε (Icc 0 b) γ) ∧
      ({t ∈ Ico 0 T | (contactPairs ε (γ t)).Nonempty}.Infinite ∨
        ∃ W, Tendsto γ (𝓝[<] T) (𝓝 W) ∧ (¬ IsContactMatching ε W ∨
          ∃ i j, s(i, j) ∈ contactPairs ε W ∧ normalVelocity d ε W i j = 0)) := Iff.rfl

/-- The dynamics does not break down along a trajectory on `[0, ∞)`. -/
theorem IsTrajectory.not_breaksDown {γ : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d)}
    (hγ : IsTrajectory d ε (Ici 0) γ) : ¬ BreaksDown d ε (γ 0) := by
  rintro ⟨T, hT, Γ, h0, hΓ, h⟩
  have heq : ∀ t ∈ Ico 0 T, Γ t = γ t := fun t ht ↦
    (hΓ t ht.2).eqOn ordConnected_Icc (hγ.mono Icc_subset_Ici_self) ⟨le_rfl, ht.1⟩ h0 ⟨ht.1, le_rfl⟩
  rcases h with h | ⟨W, hW, h⟩
  · refine h ((hγ.finite_contactTimes_inter_Icc ordConnected_Ici 0 T).subset fun t ht ↦ ?_)
    exact ⟨⟨ht.1.1, heq t ht.1 ▸ ht.2⟩, Ico_subset_Icc_self ht.1⟩
  · have hlim : Tendsto γ (𝓝[<] T) (𝓝 (contactScatter d ε (γ T))) := by
      refine (hγ.tendsto_contactScatter T hT.le).mono_left (nhdsWithin_le_of_mem ?_)
      exact mem_of_superset (Ioo_mem_nhdsLT hT) fun t ht ↦ ⟨ht.1.le, ht.2⟩
    have hWT : W = contactScatter d ε (γ T) := tendsto_nhds_unique hW <| hlim.congr' <| by
      filter_upwards [Ioo_mem_nhdsLT hT] with t ht using (heq t (Ioo_subset_Ico_self ht)).symm
    have hpos (i : Fin N) : (W i).1 = (γ T i).1 := hWT ▸ contactScatter_fst ε _ i
    have hM := hγ.isContactMatching T hT.le
    rcases h with h | ⟨i, j, hij, hv⟩
    · exact h ((isContactMatching_congr hpos).2 hM)
    · rw [contactPairs_congr hpos] at hij
      rw [hWT, normalVelocity_contactScatter hM hij, neg_eq_zero] at hv
      exact (hγ.normalVelocity_pos T hT.le i j hij).ne' hv

/-- The dynamics does not break down after a good configuration. -/
theorem not_breaksDown_of_mem_goodSet (hZ : Z ∈ goodSet ε N) : ¬ BreaksDown d ε Z := by
  obtain ⟨γ, hγ, rfl⟩ := mem_goodSet_iff.1 hZ
  exact (hγ.mono (subset_univ _)).not_breaksDown

/-- If trajectories on all intervals `[0, b]` with `b < T` start at `Z`, then they are restrictions
of one path. -/
private theorem exists_forall_lt_isTrajectory_Icc {T : ℝ} (hT : 0 < T)
    (hb : ∀ b < T, ∃ γ, IsTrajectory d ε (Icc 0 b) γ ∧ γ 0 = Z) :
    ∃ Γ : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d), Γ 0 = Z ∧
      ∀ b < T, IsTrajectory d ε (Icc 0 b) Γ := by
  choose! γ hγ hγ0 using hb
  refine ⟨fun t ↦ γ ((t + T) / 2) t, hγ0 _ (by linarith), fun b hb ↦ ?_⟩
  refine (hγ b hb).congr ordConnected_Icc fun t ht ↦ ?_
  have ht' : (t + T) / 2 < T := by linarith [ht.2]
  refine ((hγ b hb).mono (Icc_subset_Icc_right ht.2)).eqOn ordConnected_Icc
    ((hγ _ ht').mono (Icc_subset_Icc_right ?_)) ⟨le_rfl, ht.1⟩
    ((hγ0 b hb).trans (hγ0 _ ht').symm) ⟨ht.1, le_rfl⟩
  linarith [ht.2]

/-- **The motion after the last contact**: a trajectory on `[0, T)` with finitely many contact times
is, from some time `s < T` on, the free motion of a limit configuration `W` at `T`, without
contacts. -/
private theorem exists_eq_freeFlow_of_finite {T : ℝ} (hT : 0 < T)
    {Γ : ℝ → Fin N → X × EuclideanSpace ℝ (Fin d)} (hΓ : ∀ b < T, IsTrajectory d ε (Icc 0 b) Γ)
    (hfin : {t ∈ Ico 0 T | (contactPairs ε (Γ t)).Nonempty}.Finite) :
    ∃ s ∈ Ico 0 T, ∃ W ∈ hardCoreSet ε N, Tendsto Γ (𝓝[<] T) (𝓝 W) ∧
      ∀ t ∈ Ioo s T, Γ t = freeFlow d X N (t - T) W ∧ Γ t ∈ openHardCoreSet ε N := by
  obtain ⟨s, hs, hmax⟩ := exists_max_image _ id (hfin.insert 0) (insert_nonempty _ _)
  have hsT : s ∈ Ico 0 T := hs.elim (fun h ↦ by rw [h]; exact ⟨le_rfl, hT⟩) fun h ↦ h.1
  have hc (t : ℝ) (ht : t ∈ Ioo s T) : contactPairs ε (Γ t) = ∅ :=
    not_nonempty_iff_eq_empty.1 fun hn ↦
      (hmax t (.inr ⟨⟨hsT.1.trans ht.1.le, ht.2⟩, hn⟩)).not_gt ht.1
  set W := freeFlow d X N (T - s) (Γ s) with hWdef
  have hfree (t : ℝ) (ht : t ∈ Ioo s T) : Γ t = freeFlow d X N (t - T) W := by
    rw [hWdef, ← Flow.map_add, show t - T + (T - s) = t - s by ring]
    exact (hΓ t ht.2).eq_freeFlow ordConnected_Icc ⟨hsT.1, ht.1.le⟩
      (fun q hq hsq ↦ hc q ⟨hsq, hq.2.trans_lt ht.2⟩) ⟨hsT.1.trans ht.1.le, le_rfl⟩ ht.1.le
  have hlim : Tendsto Γ (𝓝[<] T) (𝓝 W) := by
    have hcont : Continuous fun t ↦ freeFlow d X N (t - T) W :=
      (freeFlow d X N).continuous (continuous_sub_right T) continuous_const
    refine ((by simpa using hcont.tendsto T : Tendsto _ _ (𝓝 W)).mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hsT.2] with t ht using (hfree t ht).symm
  have hcore (t : ℝ) (ht : t ∈ Ioo s T) : Γ t ∈ hardCoreSet ε N :=
    (hΓ t ht.2).mem_hardCoreSet t ⟨hsT.1.trans ht.1.le, le_rfl⟩
  exact ⟨s, hsT, W, (isClosed_hardCoreSet ε N).mem_of_tendsto hlim
    (mem_of_superset (Ioo_mem_nhdsLT hsT.2) hcore), hlim, fun t ht ↦ ⟨hfree t ht,
      (contactPairs_eq_empty_iff_mem_openHardCoreSet (hcore t ht)).1 (hc t ht)⟩⟩

/-- **Extension of trajectories**: if trajectories on all intervals `[0, b]` with `b < T` start at
`Z` and the dynamics does not break down after `Z`, then a trajectory on `[0, e]` starts at `Z` for
some `e > T`. -/
private theorem exists_gt_isTrajectory_Icc (h : ¬ BreaksDown d ε Z) {T : ℝ} (hT : 0 < T)
    (hb : ∀ b < T, ∃ γ, IsTrajectory d ε (Icc 0 b) γ ∧ γ 0 = Z) :
    ∃ e > T, ∃ γ, IsTrajectory d ε (Icc 0 e) γ ∧ γ 0 = Z := by
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_forall_lt_isTrajectory_Icc hT hb
  obtain ⟨s, hsT, W, hW, hlim, hfree⟩ := exists_eq_freeFlow_of_finite hT hΓ <|
    not_infinite.1 fun hinf ↦ h ⟨T, hT, Γ, hΓ0, hΓ, .inl hinf⟩
  have hgood : IsContactMatching ε W ∧
      ∀ i j, s(i, j) ∈ contactPairs ε W → normalVelocity d ε W i j ≠ 0 := by
    by_contra hbad
    refine h ⟨T, hT, Γ, hΓ0, hΓ, .inr ⟨W, hlim, ?_⟩⟩
    simpa only [not_and_or, not_forall, not_not, exists_prop] using hbad
  obtain ⟨δ, hδ, P, hP, hPW⟩ := exists_isTrajectory_Ioo hW hgood.1 hgood.2 (sub_pos.2 hsT.2)
    fun t ht ↦ by
      have := hfree (t + T) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [add_sub_cancel_right] at this
      exact this.1 ▸ this.2
  -- Glue the continuation through `T` to the path `Γ` at a time `m` between `s` and `T`.
  obtain ⟨m, hm⟩ := exists_between hsT.2
  have hglue := (hΓ m hm.2).glue (c := T + δ / 2) (Z' := fun t ↦ P (t + -T))
    ((hP.comp_add_right (-T)).mono fun t ht ↦ ⟨by linarith [ht.1, hm.1], by linarith [ht.2]⟩)
    (by rw [hPW _ ⟨by linarith [hm.1], by linarith [hm.2]⟩, (hfree m hm).1, sub_eq_add_neg])
  exact ⟨T + δ / 2, by linarith, _, hglue, by simp [hsT.1.trans hm.1.le, hΓ0]⟩

private theorem exists_isTrajectory_Icc_of_not_breaksDown (hZ : Z ∈ hardCoreSet ε N)
    (hM : IsContactMatching ε Z)
    (hout : ∀ i j, s(i, j) ∈ contactPairs ε Z → 0 < normalVelocity d ε Z i j)
    (h : ¬ BreaksDown d ε Z) (b : ℝ) : ∃ γ, IsTrajectory d ε (Icc 0 b) γ ∧ γ 0 = Z := by
  by_contra hb
  set A : Set ℝ := {b | ∃ γ, IsTrajectory d ε (Icc 0 b) γ ∧ γ 0 = Z}
  have hmono {a c : ℝ} (hc : c ∈ A) (hac : a ≤ c) : a ∈ A :=
    let ⟨γ, hγ, h0⟩ := hc
    ⟨γ, hγ.mono (Icc_subset_Icc_right hac), h0⟩
  have hbdd : BddAbove A := ⟨b, fun c hc ↦ (not_le.1 fun hbc ↦ hb (hmono hc hbc)).le⟩
  obtain ⟨δ, hδ : 0 < δ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_freeFlow_mem_openHardCoreSet hZ hout)
  have hδA : δ / 2 ∈ A := ⟨_, isTrajectory_freeFlow_ite hZ hM hout
    (fun t ht h0 ↦ (h0.not_ge ht.1).elim) (fun t ht h0 ↦ hsub ⟨h0, by linarith [ht.2]⟩), by simp⟩
  obtain ⟨e, he, heA⟩ := exists_gt_isTrajectory_Icc h (T := sSup A)
    ((half_pos hδ).trans_le (le_csSup hbdd hδA)) fun c hc ↦
      let ⟨a, ha, hca⟩ := exists_lt_of_lt_csSup ⟨_, hδA⟩ hc
      hmono ha hca.le
  exact (le_csSup hbdd heA).not_gt he

/-- **Trajectories for all positive times**: a trajectory on `[0, ∞)` starts at `Z` if and only if
`Z` lies in the closed hard-core set, its contact pairs form a matching and are outgoing, and the
dynamics does not break down after `Z`. -/
theorem exists_isTrajectory_Ici_iff : (∃ γ, IsTrajectory d ε (Ici 0) γ ∧ γ 0 = Z) ↔
    Z ∈ hardCoreSet ε N ∧ IsContactMatching ε Z ∧
      (∀ i j, s(i, j) ∈ contactPairs ε Z → 0 < normalVelocity d ε Z i j) ∧
      ¬ BreaksDown d ε Z := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨hγ.mem_hardCoreSet 0 self_mem_Ici, hγ.isContactMatching 0 self_mem_Ici,
      hγ.normalVelocity_pos 0 self_mem_Ici, hγ.not_breaksDown⟩
  · rintro ⟨hZ, hM, hout, h⟩
    refine exists_isTrajectory_of_forall_Icc ordConnected_Ici self_mem_Ici fun a b _ _ ↦ ?_
    obtain ⟨γ, hγ, hγ0⟩ := exists_isTrajectory_Icc_of_not_breaksDown hZ hM hout h b
    exact ⟨γ, hγ.mono fun t ht ↦ ⟨ht.1, ht.2.2⟩, hγ0⟩

/-- **Which configurations are good**: a configuration is good if and only if it lies in the closed
hard-core set, its contact pairs form a matching and are outgoing, and the dynamics breaks down
neither after it nor after its time reversal. -/
theorem mem_goodSet_iff_not_breaksDown : Z ∈ goodSet ε N ↔
    Z ∈ hardCoreSet ε N ∧ IsContactMatching ε Z ∧
      (∀ i j, s(i, j) ∈ contactPairs ε Z → 0 < normalVelocity d ε Z i j) ∧
      ¬ BreaksDown d ε Z ∧ ¬ BreaksDown d ε (reversal d ε Z) := by
  refine ⟨fun hZ ↦ ⟨goodSet_subset_hardCoreSet hZ, isContactMatching_of_mem_goodSet hZ,
    fun _ _ ↦ normalVelocity_pos_of_mem_goodSet hZ, not_breaksDown_of_mem_goodSet hZ,
    not_breaksDown_of_mem_goodSet (reversal_mem_goodSet_iff.2 hZ)⟩, ?_⟩
  rintro ⟨hZ, hM, hout, hfwd, hbwd⟩
  have hpos (i : Fin N) : (reversal d ε Z i).1 = (Z i).1 := reversal_fst ε Z i
  rw [mem_goodSet_iff]
  refine exists_isTrajectory_of_forall_Icc ordConnected_univ (mem_univ 0) fun a b _ _ ↦ ?_
  obtain ⟨γ, hγ, hγ0⟩ := exists_isTrajectory_Icc_of_not_breaksDown hZ hM hout hfwd b
  obtain ⟨γ', hγ', hγ'0⟩ := exists_isTrajectory_Icc_of_not_breaksDown
    ((mem_hardCoreSet_congr hpos).2 hZ) ((isContactMatching_congr hpos).2 hM)
    (fun i j hij ↦ by
      rw [contactPairs_congr hpos] at hij
      rw [normalVelocity_reversal, normalVelocity_contactScatter hM hij, neg_neg]
      exact hout i j hij) hbwd (-a)
  have hback := (hγ'.reversal ordConnected_Icc).mono (J' := Icc a 0)
    fun t ht ↦ ⟨neg_nonneg.2 ht.2, neg_le_neg ht.1⟩
  refine ⟨_, univ_inter (Icc a b) ▸ hback.glue hγ (by simp [hγ0, hγ'0]), ?_⟩
  simp [hγ'0]

end TauCeti.HardSphere
