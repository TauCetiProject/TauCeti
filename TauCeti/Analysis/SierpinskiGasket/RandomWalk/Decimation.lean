/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Basic
public import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Crossing.Law
import TauCeti.Analysis.SierpinskiGasket.RandomWalk.Excursion
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.Probability.MarkovChain.Recurrence
import TauCeti.Probability.MarkovChain.StrongMarkov.Iterate
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.StoppedValue.Iterate

/-!
# Decimation of the random walk on the Sierpiński gasket

Run the simple random walk on the level-`(n + 1)` graph of the gasket from a vertex `x` of level
`n`, and watch it at its successive disjoint hits of `V_n`. The skeleton is the walk on the
level-`n` graph started at `x`, the durations between those hits are independent with the
crossing-time law `ν`, and the skeleton and the durations are independent of each other
(`map_skeleton_durations_succ`). Every disjoint hit is almost surely finite
(`ae_walkLaw_disjointHits_levelSet_succ_ne_top`).

The one-step form of the same comparison is the excursion law of
`TauCeti.Analysis.SierpinskiGasket.RandomWalk.Excursion`: from a vertex of level `n`, the walk of
level `n + 1` first reaches another vertex of level `n` after a time of law `ν`, independently of
the vertex reached, whose law is one step of the walk of level `n`. Iterating that identity with
the strong Markov property is the theorem
`MeasureTheory.Measure.markovChainLaw_map_prodMk_iterate_stoppedValue_eq_prod`. The stopping time
used there is the first visit to a vertex of level `n` other than the starting point of the path;
after each restart this is the next disjoint hit of `V_n`.

## Main results

* `TauCeti.SierpinskiGasket.ae_walkLaw_disjointHits_levelSet_succ_ne_top`: every disjoint hit of
  `V_n` by the walk of level `n + 1` is finite almost surely.
* `TauCeti.SierpinskiGasket.map_skeleton_durations_succ`: the joint law of the skeleton and the
  durations is the product of the path law of the walk of level `n` and of the infinite power of
  `crossingLaw`.

## References

* M. T. Barlow, *Diffusions on fractals*, in *Lectures on probability theory and statistics*
  (Saint-Flour, 1995), Lecture Notes in Mathematics 1690, Springer, 1998, Lemma 2.15 and the
  paragraph after Lemma 2.16.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal

namespace TauCeti.SierpinskiGasket

variable {n : ℕ}

/-- A vertex of level `n`, as a vertex of level `n + 1`. -/
private def succInclusion (n : ℕ) (x : ↥(vertices n)) : ↥(vertices (n + 1)) :=
  ⟨x, vertices_subset_vertices_succ n x.property⟩

@[simp]
private theorem coe_succInclusion (x : ↥(vertices n)) :
    (succInclusion n x : Plane) = x :=
  (rfl)

private theorem measurable_succInclusion : Measurable (succInclusion n) :=
  measurable_of_countable _

/-- The first time at which a path is at a vertex of level `n` other than its starting point. -/
private def nextLevelHit (n : ℕ) (ω : ℕ → ↥(vertices (n + 1))) : WithTop ℕ :=
  hittingAfter ω (levelSet n (n + 1) \ {ω 0}) 0

private theorem nextLevelHit_eq_of_apply_zero {ω : ℕ → ↥(vertices (n + 1))}
    {x : ↥(vertices (n + 1))} (h : ω 0 = x) :
    nextLevelHit n ω = hittingAfter ω (levelSet n (n + 1) \ {x}) 0 := by
  simp [nextLevelHit, h]

/-- The first visit to a vertex of level `n` other than the starting point is a stopping time. -/
private theorem isStoppingTime_nextLevelHit (n : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ↥(vertices (n + 1)))) (nextLevelHit n) := by
  let V := ↥(vertices (n + 1))
  have hX := Filtration.adapted_piLE (X := fun _ : ℕ ↦ V)
  -- Record the initial position alongside the current one.
  have hpair : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ V))
      (fun (t : ℕ) (ω : ℕ → V) ↦ (ω 0, ω t)) :=
    fun t ↦ (hX.measurable_le t.zero_le).prodMk (hX t)
  have hs := hpair.isStoppingTime_hittingAfter (n := 0)
    (s := {p : V × V | p.2 ∈ levelSet n (n + 1) \ {p.1}}) (toFinite _).measurableSet
  have heq : nextLevelHit n = fun ω : ℕ → V ↦
      hittingAfter (fun t ↦ (ω 0, ω t)) {p : V × V | p.2 ∈ levelSet n (n + 1) \ {p.1}} 0 := by
    funext ω
    rw [nextLevelHit]
    -- Both paths test membership of the same vertices, paired with the initial position.
    rfl
  rw [heq]
  exact hs

private theorem measurable_nextLevelHit (n : ℕ) : Measurable (nextLevelHit n) :=
  (isStoppingTime_nextLevelHit n).measurable'

/-- **Every disjoint hit of `V_n` is finite.** For every level `n` and every starting vertex `x`
of the graph of level `n + 1`, whether or not `x` lies in `V_n`, the simple random walk of level
`n + 1` almost surely makes all its successive disjoint hits of `V_n` in finite time. -/
theorem ae_walkLaw_disjointHits_levelSet_succ_ne_top (x : ↥(vertices (n + 1))) :
    ∀ᵐ ω ∂walkLaw (n + 1) x, ∀ k, disjointHits (levelSet n (n + 1)) ω k ≠ ⊤ := by
  have htop : ∀ z, ∑' w, ENNReal.ofReal ((levelNetwork (n + 1)).cond z w) ≠ ∞ := fun z ↦
    ElectricalNetwork.IsLocallyFiniteNetwork.tsum_ofReal_cond_ne_top
      (ElectricalNetwork.isLocallyFiniteNetwork_of_finite _) z
  have := (levelNetwork (n + 1)).isIrreducible_walk (connected_levelNetwork (n + 1)).preconnected
    htop
  have hinf : ∀ᵐ ω ∂walkLaw (n + 1) x, ∀ y, {k | ω k = y}.Infinite := by
    rw [walkLaw_def]
    exact (Kernel.isRecurrent_of_finite (κ := (levelNetwork (n + 1)).walk) x)
      |>.ae_forall_infinite_setOf_eq (Measure.dirac x)
  filter_upwards [hinf] with ω hinf
  intro k
  induction k with
  | zero =>
    let y := succInclusion n (cornerVertex n 0)
    have hyA : y ∈ levelSet n (n + 1) := mem_levelSet.2 (cornerVertex n 0).property
    obtain ⟨s, hs⟩ := (hinf y).nonempty
    have hle : disjointHits (levelSet n (n + 1)) ω 0 ≤ s := by
      rw [disjointHits_zero]
      exact hittingAfter_le_of_mem (Nat.zero_le s) (hs ▸ hyA)
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle
  | succ k ih =>
    obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast ih
    have hmem : skeleton (levelSet n (n + 1)) ω k ∈ levelSet n (n + 1) := skeleton_mem ih
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (card_neighbors_pos (mem_levelSet.1 hmem))
    have hzv : z ∈ vertices n := mem_vertices_of_mem_neighbors (mem_neighbors_comm.1 hz)
    let z' : ↥(vertices (n + 1)) := ⟨z, monotone_vertices n.le_succ hzv⟩
    have hzA : z' ∈ levelSet n (n + 1) := mem_levelSet.2 hzv
    have hzne : z' ≠ ω t := by
      intro h
      have hz' : (z' : Plane) ∈ neighbors n (ω t : Plane) := by
        simpa [z', skeleton_of_eq ht] using hz
      exact notMem_neighbors_self n (ω t : Plane) (h ▸ hz')
    obtain ⟨s, hs⟩ := (hinf z').exists_gt t
    have hsA : ω s ∈ levelSet n (n + 1) \ {ω t} := ⟨hs.1 ▸ hzA, hs.1 ▸ hzne⟩
    have hle : disjointHits (levelSet n (n + 1)) ω (k + 1) ≤ s := by
      rw [disjointHits_succ_of_eq ht]
      exact hittingAfter_le_of_mem (Nat.succ_le_of_lt hs.2) hsA
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle

/-! ### The one-step joint law -/

private theorem levelSet_succ_eq (n : ℕ) :
    levelSet n (n + 1) = {v : ↥(vertices (n + 1)) | (v : Plane) ∈ vertices n} := by
  ext v
  exact mem_levelSet

/-- The probability that an excursion from a vertex `x` of level `n` ends after `k + 2` steps
at `y`: every excursion from a vertex of level `n` takes at least two steps. -/
private theorem markovChainLaw_hittingAfter_add_two_and_apply_eq (x : ↥(vertices n))
    (y : ↥(vertices (n + 1))) (k : ℕ) :
    markovChainLaw (Measure.dirac (succInclusion n x)) (levelNetwork (n + 1)).walk
        {ω | hittingAfter ω (levelSet n (n + 1) \ {succInclusion n x}) 0 = (k + 2 : ℕ) ∧
          ω (k + 2) = y} =
      ((levelNetwork n).walk x) (succInclusion n ⁻¹' {y}) * crossingLaw {k + 2} := by
  let x' := succInclusion n x
  have hx : (x' : Plane) ∈ vertices n := x.property
  let τ : (ℕ → ↥(vertices (n + 1))) → WithTop ℕ :=
    fun ω ↦ hittingAfter ω (levelSet n (n + 1) \ {x'}) 0
  have hjoint :=
    markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two_and_mem
      (n := n) (x := x') hx k {(y : Plane)}
  rw [← levelSet_succ_eq] at hjoint
  have hsets : {ω | τ ω = (k + 2 : ℕ) ∧ ω (k + 2) = y} =
      {ω : ℕ → ↥(vertices (n + 1)) |
        hittingAfter ω (levelSet n (n + 1) \ {x'}) 0 = (k + 2 : ℕ) ∧
          (ω (k + 2) : Plane) ∈ ({(y : Plane)} : Set Plane)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_singleton_iff]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ congrArg Subtype.val h, Subtype.ext⟩
  have hpre : succInclusion n ⁻¹' {y} =
      {w : ↥(vertices n) | (w : Plane) ∈ ({(y : Plane)} : Set Plane)} := by
    ext w
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    rw [← coe_succInclusion w]
    exact ⟨fun h ↦ congrArg Subtype.val h, Subtype.ext⟩
  have hxeq : (⟨x', hx⟩ : ↥(vertices n)) = x := Subtype.ext (coe_succInclusion x)
  rw [hsets, hjoint, hxeq, hpre, crossingLaw_singleton_add_two, mul_comm]
  congr 2
  ring

/-- The probability that an excursion from a vertex `x` of level `n` ends at `y` at time `t`. -/
private theorem walkLaw_hittingAfter_eq_and_stoppedValue (x : ↥(vertices n))
    (y : ↥(vertices (n + 1))) (t : WithTop ℕ) :
    walkLaw (n + 1) (succInclusion n x)
        {ω | hittingAfter ω (levelSet n (n + 1) \ {succInclusion n x}) 0 = t ∧
          stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k)
            (fun ω ↦ hittingAfter ω (levelSet n (n + 1) \ {succInclusion n x}) 0) ω = y} =
      ((levelNetwork n).walk x) (succInclusion n ⁻¹' {y}) *
        (crossingLaw.map WithTop.some) {t} := by
  let x' := succInclusion n x
  have hx : (x' : Plane) ∈ vertices n := x.property
  let τ : (ℕ → ↥(vertices (n + 1))) → WithTop ℕ :=
    fun ω ↦ hittingAfter ω (levelSet n (n + 1) \ {x'}) 0
  have hμ : walkLaw (n + 1) x' =
      markovChainLaw (Measure.dirac x') (levelNetwork (n + 1)).walk := walkLaw_def _ _
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  induction t using WithTop.recTopCoe with
  | top =>
    have hfin := ae_hittingAfter_vertices_sdiff_singleton_ne_top (n := n) (x := x') hx
    rw [← levelSet_succ_eq, ← hμ] at hfin
    have hsome : (WithTop.some ⁻¹' ({⊤} : Set (WithTop ℕ))) = ∅ := by
      ext k
      simp
    rw [hsome, measure_empty, mul_zero]
    exact measure_mono_null (fun _ h ↦ not_not.2 h.1) (ae_iff.1 hfin)
  | coe m =>
    have hsome : WithTop.some ⁻¹' ({(m : WithTop ℕ)} : Set (WithTop ℕ)) = {m} := by
      ext k
      simp
    refine Eq.trans ?_ (congrArg
      (fun A ↦ ((levelNetwork n).walk x) (succInclusion n ⁻¹' {y}) * crossingLaw A) hsome).symm
    have hstop : {ω | τ ω = m ∧
        stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ ω = y} =
        {ω | τ ω = m ∧ ω m = y} := by
      ext ω
      simp only [mem_ofPred_eq, and_congr_right_iff]
      intro ht
      rw [stoppedValue_of_eq_natCast ht]
    refine (congrArg (walkLaw (n + 1) x') hstop).trans ?_
    rw [hμ]
    by_cases hm : m < 2
    · rw [crossingLaw_singleton_of_lt_two hm, mul_zero]
      have htwo := ae_two_le_hittingAfter_vertices_sdiff_singleton (n := n) (x := x') hx
      rw [← levelSet_succ_eq] at htwo
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 htwo)
      intro h
      have ht : τ ω = m := hω.1
      have h' : (2 : WithTop ℕ) ≤ τ ω := h
      rw [ht] at h'
      exact (not_le.2 hm) (by exact_mod_cast h')
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.1 hm)
      exact markovChainLaw_hittingAfter_add_two_and_apply_eq x y k

/-- The joint law of the exit point and the duration of an excursion, as a product measure. -/
private theorem map_stoppedValue_nextLevelHit_eq_prod (x : ↥(vertices n)) :
    (walkLaw (n + 1) (succInclusion n x)).map
        (fun ω ↦ (stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) (nextLevelHit n) ω,
          nextLevelHit n ω)) =
      (((levelNetwork n).walk x).map (succInclusion n)).prod
        (crossingLaw.map WithTop.some) := by
  let x' := succInclusion n x
  let A : Set ↥(vertices (n + 1)) := levelSet n (n + 1) \ {x'}
  let τ : (ℕ → ↥(vertices (n + 1))) → WithTop ℕ := fun ω ↦ hittingAfter ω A 0
  let μ := walkLaw (n + 1) x'
  have hA : MeasurableSet A := (toFinite _).measurableSet
  have hτ : Measurable τ := measurable_hittingAfter_coord hA 0
  have hY : Measurable (stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ) :=
    measurable_stoppedValue_of_countable (fun k ↦ measurable_pi_apply k) hτ
  have haeτ : nextLevelHit n =ᵐ[μ] τ := by
    filter_upwards [ae_walkLaw_apply_zero x'] with ω hω
    exact nextLevelHit_eq_of_apply_zero hω
  have haeY :
      stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) (nextLevelHit n) =ᵐ[μ]
        stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ := by
    filter_upwards [haeτ] with ω hω
    simp [stoppedValue, hω]
  have hmap :
      μ.map (fun ω ↦ (stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k)
          (nextLevelHit n) ω, nextLevelHit n ω)) =
        μ.map (fun ω ↦ (stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ ω, τ ω)) :=
    Measure.map_congr (haeY.prodMk haeτ)
  rw [hmap]
  refine Measure.ext_of_singleton fun p ↦ ?_
  obtain ⟨y, t⟩ := p
  have hpair : Measurable fun ω ↦
      (stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ ω, τ ω) :=
    hY.prodMk hτ
  rw [Measure.map_apply hpair (measurableSet_singleton _), ← singleton_prod_singleton,
    Measure.prod_prod, Measure.map_apply measurable_succInclusion (measurableSet_singleton _)]
  have hpre : (fun ω ↦ (stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ ω, τ ω)) ⁻¹'
      ({y} ×ˢ {t}) =
      {ω | τ ω = t ∧ stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ ω = y} := by
    ext ω
    simp [and_comm]
  rw [hpre]
  exact walkLaw_hittingAfter_eq_and_stoppedValue x y t

/-! ### Identification of the skeleton with the iterated restarts -/

/-- After time `t`, the next-level hitting time of the restarted path plus `t` is the first later
visit to a vertex of level `n` other than `ω t`. -/
private theorem nextLevelHit_shift_iterate {ω : ℕ → ↥(vertices (n + 1))} {t : ℕ} :
    nextLevelHit n ((shift (↥(vertices (n + 1))))^[t] ω) + t =
      hittingAfter ω (levelSet n (n + 1) \ {ω t}) (t + 1) := by
  set θ := (shift (↥(vertices (n + 1))))^[t] ω
  have hθ0 : θ 0 = ω t := by simp [θ, shift_iterate_apply]
  have hnot : θ 0 ∉ levelSet n (n + 1) \ {θ 0} := by simp
  have hhit : nextLevelHit n θ =
      hittingAfter θ (levelSet n (n + 1) \ {θ 0}) 1 := by
    rw [nextLevelHit, hittingAfter_succ_of_notMem (u := fun k (η : ℕ → _) ↦ η k) hnot]
  rw [hhit]
  have hcoord := hittingAfter_coord_add (α := ↥(vertices (n + 1)))
    (levelSet n (n + 1) \ {θ 0}) 1 t ω
  simpa [θ, hθ0, add_comm t 1] using hcoord.symm

/-- The path remaining after `k` successive restarts at `nextLevelHit`. -/
private def restartedPath (n : ℕ) (ω : ℕ → ↥(vertices (n + 1))) (k : ℕ) :
    ℕ → ↥(vertices (n + 1)) :=
  (stoppedValue (fun m ↦ (shift (↥(vertices (n + 1))))^[m]) (nextLevelHit n))^[k] ω

private theorem restartedPath_def (ω : ℕ → ↥(vertices (n + 1))) (k : ℕ) :
    restartedPath n ω k =
      (stoppedValue (fun m ↦ (shift (↥(vertices (n + 1))))^[m]) (nextLevelHit n))^[k] ω :=
  -- restartedPath names this iterate solely to shorten the induction below.
  (rfl)

private theorem restartedPath_sum {ω : ℕ → ↥(vertices (n + 1))} {k : ℕ}
    (h : ∀ i < k, nextLevelHit n (restartedPath n ω i) ≠ ⊤) :
    restartedPath n ω k =
      (shift (↥(vertices (n + 1))))^[∑ i ∈ Finset.range k,
        (nextLevelHit n (restartedPath n ω i)).untopD 0] ω := by
  unfold restartedPath
  exact iterate_stoppedValue_iterate h

/-- The iterates of the restart at `nextLevelHit` recover the disjoint hits and the restarted path,
as long as the path starts in `V_n` and every disjoint hit is finite. -/
private theorem iterate_nextLevelHit_eq {ω : ℕ → ↥(vertices (n + 1))}
    (h0 : ω 0 ∈ levelSet n (n + 1))
    (hfin : ∀ k, disjointHits (levelSet n (n + 1)) ω k ≠ ⊤) (k : ℕ) :
    (∀ i < k, nextLevelHit n (restartedPath n ω i) ≠ ⊤) ∧
      disjointHits (levelSet n (n + 1)) ω k =
        (∑ i ∈ Finset.range k, (nextLevelHit n (restartedPath n ω i)).untopD 0 : ℕ) := by
  induction k with
  | zero =>
    refine ⟨fun i hi ↦ (Nat.not_lt_zero i hi).elim, ?_⟩
    rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, disjointHits_zero]
    exact hittingAfter_eq_start h0
  | succ k ih =>
    obtain ⟨hf, hs⟩ := ih
    obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast (hfin k)
    have hθ : restartedPath n ω k = (shift (↥(vertices (n + 1))))^[t] ω := by
      rw [restartedPath_sum hf, Nat.cast_inj.1 (hs.symm.trans ht)]
    have hsucc : disjointHits (levelSet n (n + 1)) ω (k + 1) =
        nextLevelHit n (restartedPath n ω k) + t := by
      rw [disjointHits_succ_of_eq ht, hθ, nextLevelHit_shift_iterate]
    have hnext : nextLevelHit n (restartedPath n ω k) ≠ ⊤ := by
      intro htop
      have := hfin (k + 1)
      rw [hsucc, htop, WithTop.top_add] at this
      exact this rfl
    obtain ⟨d, hd⟩ := WithTop.exists_eq_natCast hnext
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · obtain hi' | rfl := Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi)
      · exact hf i hi'
      · exact hnext
    · rw [hsucc, Finset.sum_range_succ, Nat.cast_add, hd, Nat.cast_withTop,
        WithTop.untopD_coe, ← hs, ht, add_comm]
      simp only [Nat.cast_withTop]

/-- If every disjoint hit is finite and the path starts in `V_n`, the skeleton and the durations
are those of the iterated restarts at `nextLevelHit`. -/
private theorem ae_skeleton_durations_eq_iterate (x : ↥(vertices n)) :
    (fun ω ↦ (skeleton (levelSet n (n + 1)) ω, durations (levelSet n (n + 1)) ω)) =ᵐ[
      walkLaw (n + 1) (succInclusion n x)]
    (fun ω ↦ (fun k ↦ restartedPath n ω k 0,
      fun k ↦ (nextLevelHit n (restartedPath n ω k)).untopD 0)) := by
  filter_upwards [ae_walkLaw_apply_zero (succInclusion n x),
    ae_walkLaw_disjointHits_levelSet_succ_ne_top (succInclusion n x)]
    with ω hω hfin
  have h0 : ω 0 ∈ levelSet n (n + 1) := hω ▸ mem_levelSet.2 x.property
  apply Prod.ext <;> funext k
  · dsimp only
    obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast (hfin k)
    have h := iterate_nextLevelHit_eq h0 hfin k
    rw [skeleton_of_eq ht, restartedPath_sum h.1, Nat.cast_inj.1 (h.2.symm.trans ht),
      shift_iterate_apply, zero_add]
  · dsimp only
    have h := iterate_nextLevelHit_eq h0 hfin k
    have h' := iterate_nextLevelHit_eq h0 hfin (k + 1)
    rw [durations_of_eq h.2 h'.2, Finset.sum_range_succ, Nat.add_sub_cancel_left]

/-- **Decimation between successive levels.** For every level `n`, let `x` be a vertex of level
`n` and let `x'` be the same point regarded as a vertex of level `n + 1` (the hypothesis `hx`,
which identifies the starting points on the two graphs). Run the simple random walk of level `n + 1`
from `x'` and watch it at its successive disjoint hits of the vertices of level `n`. The skeleton,
read in the plane, has the law of the walk of level `n` from `x`; the durations are independent
with law `crossingLaw`, the law of the first crossing of the level-`1` triangle; and the skeleton
and the durations are independent of each other. -/
theorem map_skeleton_durations_succ (n : ℕ) (x : ↥(vertices n)) (x' : ↥(vertices (n + 1)))
    (hx : (x' : Plane) = x) :
    (walkLaw (n + 1) x').map (fun ω ↦
        ((fun k ↦ ((skeleton (levelSet n (n + 1)) ω k : ↥(vertices (n + 1))) : Plane)),
          durations (levelSet n (n + 1)) ω)) =
      ((walkLaw n x).map (fun ω k ↦ (ω k : Plane))).prod
        (Measure.infinitePi fun _ : ℕ ↦ crossingLaw) := by
  have hx' : x' = succInclusion n x := Subtype.ext (hx.trans (coe_succInclusion x).symm)
  subst hx'
  let φ : ((ℕ → ↥(vertices (n + 1))) × (ℕ → ℕ)) → (ℕ → Plane) × (ℕ → ℕ) :=
    fun p ↦ ((fun k ↦ (p.1 k : Plane)), p.2)
  have hφ : Measurable φ := by fun_prop
  have hiter := measurable_prodMk_iterate_stoppedValue (α := ↥(vertices (n + 1)))
    (measurable_nextLevelHit n)
  have hgen :=
    Measure.markovChainLaw_map_prodMk_iterate_stoppedValue_eq_prod
      (κ := (levelNetwork (n + 1)).walk) (η := (levelNetwork n).walk)
      (τ := nextLevelHit n) (ι := succInclusion n) (ρ := crossingLaw)
      (Measure.dirac x) (isStoppingTime_nextLevelHit n) measurable_succInclusion
      fun b ↦ by
        simpa [walkLaw_def] using map_stoppedValue_nextLevelHit_eq_prod b
  have hdirac : (Measure.dirac x).map (succInclusion n) = Measure.dirac (succInclusion n x) :=
    Measure.map_dirac' measurable_succInclusion x
  have hleft :
      (walkLaw (n + 1) (succInclusion n x)).map
          (fun ω ↦
            ((fun k ↦ ((skeleton (levelSet n (n + 1)) ω k : ↥(vertices (n + 1))) : Plane)),
              durations (levelSet n (n + 1)) ω)) =
        ((walkLaw (n + 1) (succInclusion n x)).map
          (fun ω ↦ (fun k ↦ (stoppedValue (fun m ↦ (shift (↥(vertices (n + 1))))^[m])
              (nextLevelHit n))^[k] ω 0,
            fun k ↦ (nextLevelHit n
              ((stoppedValue (fun m ↦ (shift (↥(vertices (n + 1))))^[m])
                (nextLevelHit n))^[k] ω)).untopD 0))).map φ := by
    rw [Measure.map_map hφ hiter]
    refine Measure.map_congr ?_
    filter_upwards [ae_skeleton_durations_eq_iterate x] with ω hω
    simp only [restartedPath_def] at hω
    exact congrArg φ hω
  rw [hleft, walkLaw_def, walkLaw_def, ← hdirac, hgen]
  let ψ : (ℕ → ↥(vertices (n + 1))) → ℕ → Plane := fun s k ↦ (s k : Plane)
  have hψ : Measurable ψ := by fun_prop
  have hφeq : φ = Prod.map ψ id := rfl
  rw [hφeq, ← Measure.map_prod_map _ _ hψ measurable_id, Measure.map_id]
  congr 1
  rw [Measure.map_map hψ (by fun_prop)]
  -- The inclusion of a level-`n` vertex into level `n + 1` keeps the same point of the plane.
  rfl

end TauCeti.SierpinskiGasket
