/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.ForwardRegular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Polygonal billiard trajectories are measurable

The collision data of a polygonal billiard table depend measurably on the initial state. For a
closed set `F ⊆ ℂ` and a compact set `K` of times, the states `(x, v)` with `x + t v ∈ F` for some
`t ∈ K` form a closed set, so for an open interval of times they form a countable union of closed
sets. This gives the measurability of the free flight time
(`TauCeti.PolygonalTable.measurable_flightTime`) and of the set of inward states
(`TauCeti.PolygonalTable.measurableSet_setOf_pointsInward`), and then of the collision states and
times, of the trajectory jointly in time and state
(`TauCeti.PolygonalTable.measurable_trajectory`), of the inward representative and of the set of
forward regular states (`TauCeti.PolygonalTable.measurableSet_setOf_isForwardRegular`).
-/

public section

open Set Topology Filter MeasureTheory

namespace TauCeti

namespace PolygonalTable

variable {T : PolygonalTable}

/-- The states whose straight line meets a closed set at some time of a compact set of times form a
closed set. -/
private theorem isClosed_setOf_exists_mem {F : Set ℂ} (hF : IsClosed F) {K : Set ℝ}
    (hK : IsCompact K) : IsClosed {q : ℂ × Circle | ∃ t ∈ K, q.1 + t * (q.2 : ℂ) ∈ F} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hc : IsClosed {p : K × (ℂ × Circle) | p.2.1 + ((p.1 : ℝ) : ℂ) * (p.2.2 : ℂ) ∈ F} :=
    hF.preimage (by fun_prop)
  convert isClosedMap_snd_of_compactSpace _ hc using 1
  ext q
  simp

/-- The states whose straight line meets a closed set at some time of an open interval form a Borel
set. -/
private theorem measurableSet_setOf_exists_mem_Ioo {F : Set ℂ} (hF : IsClosed F) (a b : ℝ) :
    MeasurableSet {q : ℂ × Circle | ∃ t ∈ Ioo a b, q.1 + t * (q.2 : ℂ) ∈ F} := by
  have h : {q : ℂ × Circle | ∃ t ∈ Ioo a b, q.1 + t * (q.2 : ℂ) ∈ F} =
      ⋃ m : ℕ, {q : ℂ × Circle | ∃ t ∈ Icc (a + 1 / ((m : ℝ) + 1)) (b - 1 / ((m : ℝ) + 1)),
        q.1 + t * (q.2 : ℂ) ∈ F} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨t, ht, hf⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2))
      have h₁ := hm.trans_le (min_le_left _ _)
      have h₂ := hm.trans_le (min_le_right _ _)
      exact ⟨m, t, ⟨by linarith, by linarith⟩, hf⟩
    · rintro ⟨m, t, ht, hf⟩
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hf⟩
  rw [h]
  exact MeasurableSet.iUnion fun m => (isClosed_setOf_exists_mem hF isCompact_Icc).measurableSet

/-- **The inward states form a Borel set.** -/
theorem measurableSet_setOf_pointsInward :
    MeasurableSet {q : ℂ × Circle | T.PointsInward q.1 q.2} := by
  have h : {q : ℂ × Circle | T.PointsInward q.1 q.2} =
      ⋃ m : ℕ, {q : ℂ × Circle | ∃ t ∈ Ioo 0 (1 / ((m : ℝ) + 1)),
        q.1 + t * (q.2 : ℂ) ∈ (interior T.carrier)ᶜ}ᶜ := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff, not_exists, not_and, not_not]
    constructor
    · intro hq
      obtain ⟨δ, hδ, hint⟩ := hq.exists_Ioo
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      exact ⟨m, fun t ht => hint t ⟨ht.1, ht.2.trans hm⟩⟩
    · rintro ⟨m, hm⟩
      rw [pointsInward_iff]
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)] with t ht
        using hm t ht
  rw [h]
  exact MeasurableSet.iUnion fun m =>
    (measurableSet_setOf_exists_mem_Ioo isOpen_interior.isClosed_compl _ _).compl

/-- **The free flight time is a Borel function of the state.** -/
theorem measurable_flightTime : Measurable fun q : ℂ × Circle => T.flightTime q.1 q.2 := by
  refine measurable_of_Iio fun c => ?_
  rcases le_or_gt c 0 with hc | hc
  · convert MeasurableSet.empty using 1
    exact eq_empty_of_forall_notMem fun q hq => (hq.trans_le hc).not_ge (flightTime_nonneg _ _)
  have h : (fun q : ℂ × Circle => T.flightTime q.1 q.2) ⁻¹' Iio c =
      {q : ℂ × Circle | ∃ t ∈ Ioo 0 c, q.1 + t * (q.2 : ℂ) ∈ frontier T.carrier} ∪
        (⋃ m : ℕ, {q : ℂ × Circle | ∃ t ∈ Ioo (0 : ℝ) m,
          q.1 + t * (q.2 : ℂ) ∈ frontier T.carrier})ᶜ := by
    ext q
    simp only [mem_preimage, mem_Iio, mem_union, mem_compl_iff, mem_iUnion, mem_ofPred_eq]
    rcases {t : ℝ | 0 < t ∧ q.1 + t * (q.2 : ℂ) ∈ frontier T.carrier}.eq_empty_or_nonempty with
      he | hne
    · refine iff_of_true (by rwa [flightTime_def, he, Real.sInf_empty]) (Or.inr ?_)
      rintro ⟨m, t, ht, hf⟩
      exact (he ▸ (⟨ht.1, hf⟩ : t ∈ {t : ℝ | 0 < t ∧ _}) : t ∈ (∅ : Set ℝ))
    · have hB : BddBelow {t : ℝ | 0 < t ∧ q.1 + t * (q.2 : ℂ) ∈ frontier T.carrier} :=
        ⟨0, fun t ht => ht.1.le⟩
      rw [flightTime_def, csInf_lt_iff hB hne]
      constructor
      · rintro ⟨t, ⟨ht, hf⟩, htc⟩
        exact Or.inl ⟨t, ⟨ht, htc⟩, hf⟩
      · rintro (⟨t, ht, hf⟩ | hno)
        · exact ⟨t, ⟨ht.1, hf⟩, ht.2⟩
        · obtain ⟨t, ht, hf⟩ := hne
          obtain ⟨m, hm⟩ := exists_nat_gt t
          exact (hno ⟨m, t, ⟨ht, hm⟩, hf⟩).elim
  rw [h]
  exact (measurableSet_setOf_exists_mem_Ioo isClosed_frontier _ _).union
    (MeasurableSet.iUnion fun m => measurableSet_setOf_exists_mem_Ioo isClosed_frontier _ _).compl

/-- The relative interior of a side is a Borel set. -/
theorem measurableSet_sideInterior (s : T.Side) : MeasurableSet (T.sideInterior s) := by
  rw [sideInterior_eq_side_sdiff_vertexSet]
  exact (T.isClosed_side s).measurableSet.diff T.finite_vertexSet.measurableSet

/-- The reflection of a direction at a point is a Borel function of the point and the direction. -/
theorem measurable_reflectAt : Measurable fun q : ℂ × Circle => T.reflectAt q.1 q.2 := by
  intro B hB
  have h : (fun q : ℂ × Circle => T.reflectAt q.1 q.2) ⁻¹' B =
      (⋃ s : T.Side, Prod.fst ⁻¹' T.sideInterior s ∩
        (fun q => Billiard.directionReflection s.direction q.2) ⁻¹' B) ∪
        ((⋃ s : T.Side, Prod.fst ⁻¹' T.sideInterior s)ᶜ ∩ Prod.snd ⁻¹' B) := by
    ext q
    by_cases hq : ∃ s : T.Side, q.1 ∈ T.sideInterior s
    · obtain ⟨s, hs⟩ := hq
      have hiff (t : T.Side) : q.1 ∈ T.sideInterior t ↔ t = s :=
        ⟨fun ht => T.eq_of_mem_sideInterior ht hs, fun ht => ht ▸ hs⟩
      simp [reflectAt_of_mem_sideInterior hs, hiff]
    · rw [not_exists] at hq
      simp [reflectAt_of_forall_notMem hq, hq]
  rw [h]
  refine (MeasurableSet.iUnion fun s => ?_).union (.inter (.compl (.iUnion fun s => ?_)) ?_)
  · exact (measurable_fst (measurableSet_sideInterior s)).inter
      (((Billiard.continuous_directionReflection _).measurable.comp measurable_snd) hB)
  · exact measurable_fst (measurableSet_sideInterior s)
  · exact measurable_snd hB

/-- The state after the next reflection is a Borel function of the state. -/
theorem measurable_bounce : Measurable (T.bounce) := by
  have h : Measurable fun q : ℂ × Circle => T.hitPoint q.1 q.2 := by
    simp only [hitPoint_def]
    exact measurable_fst.add ((Complex.measurable_ofReal.comp measurable_flightTime).mul
      (Circle.measurableEmbedding_coe.measurable.comp measurable_snd))
  refine Measurable.prod (by simpa only [bounce_fst] using h) ?_
  simp only [bounce_snd]
  exact measurable_reflectAt.comp (h.prodMk measurable_snd)

/-- The collision states are Borel functions of the initial state. -/
theorem measurable_collisionState (n : ℕ) : Measurable fun q => T.collisionState q n := by
  induction n with
  | zero =>
    simp only [collisionState_zero]
    exact measurable_id
  | succ n ih =>
    simp only [collisionState_succ]
    exact measurable_bounce.comp ih

/-- The collision times are Borel functions of the initial state. -/
theorem measurable_collisionTime (n : ℕ) : Measurable fun q => T.collisionTime q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [collisionTime_succ]
    exact ih.add (measurable_flightTime.comp (measurable_collisionState n))

/-- The number of reflections up to time `t` is a Borel function of `t` and the initial state. -/
theorem measurable_reflectionCount :
    Measurable fun p : ℝ × (ℂ × Circle) => T.reflectionCount p.2 p.1 := by
  have hle (n : ℕ) : MeasurableSet {p : ℝ × (ℂ × Circle) | T.collisionTime p.2 n ≤ p.1} :=
    measurableSet_le ((measurable_collisionTime n).comp measurable_snd) measurable_fst
  have hsucc (n : ℕ) : (fun p : ℝ × (ℂ × Circle) => T.reflectionCount p.2 p.1) ⁻¹' {n + 1} =
      {p | T.collisionTime p.2 (n + 1) ≤ p.1} \ {p | T.collisionTime p.2 (n + 2) ≤ p.1} := by
    ext ⟨t, q⟩
    refine ⟨fun h => ?_, fun h => reflectionCount_eq ⟨h.1, not_le.1 h.2⟩⟩
    have h : sSup {n | T.collisionTime q n ≤ t} = n + 1 := (reflectionCount_def q t).symm.trans h
    have hB : BddAbove {n | T.collisionTime q n ≤ t} := by
      by_contra hB
      rw [Nat.sSup_of_not_bddAbove hB] at h
      omega
    have hne : {n | T.collisionTime q n ≤ t}.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty.1 hne, sSup_empty] at h
      exact (Nat.succ_ne_zero n h.symm).elim
    refine ⟨h ▸ Nat.sSup_mem hne hB, fun hle => ?_⟩
    have := le_csSup hB hle
    omega
  refine measurable_to_countable' fun n => ?_
  cases n with
  | succ n => exact hsucc n ▸ (hle _).diff (hle _)
  | zero =>
    have h0 : (fun p : ℝ × (ℂ × Circle) => T.reflectionCount p.2 p.1) ⁻¹' {0} =
        (⋃ n, (fun p : ℝ × (ℂ × Circle) => T.reflectionCount p.2 p.1) ⁻¹' {n + 1})ᶜ := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists]
      exact ⟨fun h n => by omega, fun h => Nat.eq_zero_of_not_pos fun hp =>
        h _ (Nat.succ_pred_eq_of_pos hp).symm⟩
    rw [h0]
    exact (MeasurableSet.iUnion fun n => hsucc n ▸ (hle _).diff (hle _)).compl

/-- **The trajectory is a Borel function of time and the initial state.** -/
theorem measurable_trajectory :
    Measurable fun p : ℝ × (ℂ × Circle) => T.trajectory p.2 p.1 := by
  have hs : Measurable fun p : ℝ × (ℂ × Circle) =>
      T.collisionState p.2 (T.reflectionCount p.2 p.1) :=
    (measurable_from_prod_countable_left (f := fun p : (ℂ × Circle) × ℕ =>
      T.collisionState p.1 p.2) measurable_collisionState).comp
        (measurable_snd.prodMk measurable_reflectionCount)
  have ht : Measurable fun p : ℝ × (ℂ × Circle) =>
      T.collisionTime p.2 (T.reflectionCount p.2 p.1) :=
    (measurable_from_prod_countable_left (f := fun p : (ℂ × Circle) × ℕ =>
      T.collisionTime p.1 p.2) measurable_collisionTime).comp
        (measurable_snd.prodMk measurable_reflectionCount)
  simp only [trajectory_def]
  exact ((measurable_fst.comp hs).add
    ((Complex.measurable_ofReal.comp (measurable_fst.sub ht)).mul
      (Circle.measurableEmbedding_coe.measurable.comp (measurable_snd.comp hs)))).prodMk
        (measurable_snd.comp hs)

/-- The inward representative is a Borel function of the state. -/
theorem measurable_inwardRep : Measurable (T.inwardRep) := by
  classical
  have h : T.inwardRep = fun q => if T.PointsInward q.1 q.2 then q
      else (q.1, T.reflectAt q.1 q.2) := by
    funext q
    split_ifs with hq
    · exact hq.inwardRep_eq
    · exact inwardRep_of_not_pointsInward hq
  rw [h]
  exact Measurable.ite measurableSet_setOf_pointsInward measurable_id
    (measurable_fst.prodMk measurable_reflectAt)

/-- **The forward regular states form a Borel set.** -/
theorem measurableSet_setOf_isForwardRegular :
    MeasurableSet {q : ℂ × Circle | T.IsForwardRegular q} := by
  simp only [isForwardRegular_iff, ofPred_and, ofPred_forall]
  exact measurableSet_setOf_pointsInward.inter <| MeasurableSet.iInter fun n =>
    (measurable_fst.comp (measurable_collisionState n)) T.finite_vertexSet.measurableSet.compl

end PolygonalTable

end TauCeti
