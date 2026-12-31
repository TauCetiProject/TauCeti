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
import TauCeti.Probability.Process.HittingTime.Disjoint.Restart
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Decimation of the random walk on the Sierpiński gasket

Run the simple random walk on the level-`(n + 1)` graph of the gasket from a vertex `x` of level
`n`, and watch it at its successive disjoint hits of `V_n`. The skeleton is the walk on the
level-`n` graph started at `x`, the durations between those hits are independent with the
crossing-time law `ν`, and the skeleton and the durations are independent of each other
(`map_skeleton_durations_succ`). For any two levels, every disjoint hit is almost surely finite
(`ae_walkLaw_disjointHits_levelSet_ne_top`).

The one-step form of the same comparison is the excursion law of
`TauCeti.Analysis.SierpinskiGasket.RandomWalk.Excursion`: from a vertex of level `n`, the walk of
level `n + 1` first reaches another vertex of level `n` after a time of law `ν`, independently of
the vertex reached, whose law is one step of the walk of level `n`. Iterating that identity with
the strong Markov property is the theorem
`MeasureTheory.Measure.markovChainLaw_map_prodMk_iterate_stoppedValue_eq_prod`. The stopping time
used there is the first visit to a vertex of level `n` other than the starting point of the path;
after each restart this is the next disjoint hit of `V_n`.

## Main results

* `TauCeti.SierpinskiGasket.ae_walkLaw_disjointHits_levelSet_ne_top`: for any levels `m` and `n`,
  every disjoint hit of `V_m` by the walk of level `n` is finite almost surely.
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

/-- The inclusion of a vertex of level `n` into level `n + 1` lands in the points of `V_n`. -/
private theorem succInclusion_mem_levelSet (x : ↥(vertices n)) :
    succInclusion n x ∈ levelSet n (n + 1) := by
  rw [mem_levelSet, coe_succInclusion]
  exact x.property

/-- **Every disjoint hit of `V_m` is finite.** For any levels `m` and `n` and every starting
vertex `x` of the graph of level `n`, whether or not `x` lies in `V_m`, the simple random walk of
level `n` almost surely makes all its successive disjoint hits of `V_m` in finite time. -/
theorem ae_walkLaw_disjointHits_levelSet_ne_top (m : ℕ) (x : ↥(vertices n)) :
    ∀ᵐ ω ∂walkLaw n x, ∀ k, disjointHits (levelSet m n) ω k ≠ ⊤ := by
  have htop : ∀ z, ∑' w, ENNReal.ofReal ((levelNetwork n).cond z w) ≠ ∞ := fun z ↦
    ElectricalNetwork.IsLocallyFiniteNetwork.tsum_ofReal_cond_ne_top
      (ElectricalNetwork.isLocallyFiniteNetwork_of_finite _) z
  have := (levelNetwork n).isIrreducible_walk (connected_levelNetwork n).preconnected htop
  have hinf : ∀ᵐ ω ∂walkLaw n x, ∀ y, {k | ω k = y}.Infinite := by
    rw [walkLaw_def]
    exact (Kernel.isRecurrent_of_finite (κ := (levelNetwork n).walk) x)
      |>.ae_forall_infinite_setOf_eq (Measure.dirac x)
  have hA : (levelSet m n).Nontrivial := by
    refine ⟨cornerVertex n 0, cornerVertex_mem_levelSet m n 0,
      cornerVertex n 1, cornerVertex_mem_levelSet m n 1, ?_⟩
    intro h
    have hc := congrArg (fun y : ↥(vertices n) ↦ (y : Plane)) h
    simp only [coe_cornerVertex] at hc
    exact absurd (corner_injective hc) (by decide)
  filter_upwards [hinf] with ω hω
  refine disjointHits_ne_top fun y ↦ ?_
  obtain ⟨z, hz, hzy⟩ := hA.exists_ne y
  refine Set.Infinite.mono (fun t ht ↦ ?_) (hω z)
  rw [Set.mem_ofPred_eq] at ht ⊢
  rw [ht]
  exact ⟨hz, hzy⟩

/-! ### The one-step joint law -/

/-- The probability that an excursion from a vertex `x` of level `n` ends after `k + 2` steps
at `y`: every excursion from a vertex of level `n` takes at least two steps. -/
private theorem markovChainLaw_hittingAfter_add_two_and_apply_eq (x : ↥(vertices n))
    (y : ↥(vertices (n + 1))) (k : ℕ) :
    markovChainLaw (Measure.dirac (succInclusion n x)) (levelNetwork (n + 1)).walk
        {ω | hittingAfter ω (levelSet n (n + 1) \ {succInclusion n x}) 0 = (k + 2 : ℕ) ∧
          ω (k + 2) = y} =
      ((levelNetwork n).walk x) (succInclusion n ⁻¹' {y}) * crossingLaw {k + 2} := by
  let x' := succInclusion n x
  have hx : (x' : Plane) ∈ vertices n := mem_levelSet.1 (succInclusion_mem_levelSet x)
  let τ : (ℕ → ↥(vertices (n + 1))) → WithTop ℕ :=
    fun ω ↦ hittingAfter ω (levelSet n (n + 1) \ {x'}) 0
  have hjoint :=
    markovChainLaw_hittingAfter_vertices_sdiff_singleton_eq_add_two_and_mem
      (n := n) (x := x') hx k {(y : Plane)}
  rw [← levelSet_def] at hjoint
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
  have hx : (x' : Plane) ∈ vertices n := mem_levelSet.1 (succInclusion_mem_levelSet x)
  let τ : (ℕ → ↥(vertices (n + 1))) → WithTop ℕ :=
    fun ω ↦ hittingAfter ω (levelSet n (n + 1) \ {x'}) 0
  have hμ : walkLaw (n + 1) x' =
      markovChainLaw (Measure.dirac x') (levelNetwork (n + 1)).walk := walkLaw_def _ _
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  induction t using WithTop.recTopCoe with
  | top =>
    have hfin := ae_hittingAfter_vertices_sdiff_singleton_ne_top (n := n) (x := x') hx
    rw [← levelSet_def, ← hμ] at hfin
    have hsome : (WithTop.some ⁻¹' ({⊤} : Set (WithTop ℕ))) = ∅ := by
      ext k
      simp
    rw [hsome, measure_empty, mul_zero]
    exact measure_mono_null (fun _ h ↦ not_not.2 h.1) (ae_iff.1 hfin)
  | coe m =>
    rw [← Nat.cast_withTop]
    have hsome : WithTop.some ⁻¹' ({(m : WithTop ℕ)} : Set (WithTop ℕ)) = {m} := by
      ext k
      simp
    -- Express the goal using the local abbreviation τ for the excursion time.
    change (walkLaw (n + 1) x')
      {ω | τ ω = (m : WithTop ℕ) ∧
        stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ ω = y} = _
    have hstop : {ω | τ ω = (m : WithTop ℕ) ∧
        stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ ω = y} =
        {ω | τ ω = m ∧ ω m = y} := by
      ext ω
      simp only [mem_ofPred_eq, and_congr_right_iff]
      intro ht
      rw [stoppedValue_of_eq_natCast ht]
    rw [hsome, hstop, hμ]
    by_cases hm : m < 2
    · rw [crossingLaw_singleton_of_lt_two hm, mul_zero]
      have htwo := ae_two_le_hittingAfter_vertices_sdiff_singleton (n := n) (x := x') hx
      rw [← levelSet_def] at htwo
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 htwo)
      intro h
      have ht : τ ω = m := hω.1
      have h' : (2 : WithTop ℕ) ≤ τ ω := h
      rw [ht] at h'
      exact (not_le.2 hm) (by exact_mod_cast h')
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.1 hm)
      exact markovChainLaw_hittingAfter_add_two_and_apply_eq x y k

/-- The joint law of the exit point and the duration of an excursion, as a product measure. -/
private theorem map_stoppedValue_disjointHits_one_eq_prod (x : ↥(vertices n)) :
    (walkLaw (n + 1) (succInclusion n x)).map
        (fun ω ↦ (stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k)
            (fun η ↦ disjointHits (levelSet n (n + 1)) η 1) ω,
          disjointHits (levelSet n (n + 1)) ω 1)) =
      (((levelNetwork n).walk x).map (succInclusion n)).prod
        (crossingLaw.map WithTop.some) := by
  let x' := succInclusion n x
  let A : Set ↥(vertices (n + 1)) := levelSet n (n + 1) \ {x'}
  let τ : (ℕ → ↥(vertices (n + 1))) → WithTop ℕ := fun ω ↦ hittingAfter ω A 0
  let σ : (ℕ → ↥(vertices (n + 1))) → WithTop ℕ :=
    fun ω ↦ disjointHits (levelSet n (n + 1)) ω 1
  let μ := walkLaw (n + 1) x'
  have hA : MeasurableSet A := (toFinite _).measurableSet
  have hτ : Measurable τ := measurable_hittingAfter_coord hA 0
  have hY : Measurable (stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ) :=
    measurable_stoppedValue_of_countable (fun k ↦ measurable_pi_apply k) hτ
  have haeτ : σ =ᵐ[μ] τ := by
    filter_upwards [ae_walkLaw_apply_zero x'] with ω hω
    exact (disjointHits_one_of_mem (hω ▸ succInclusion_mem_levelSet x)).trans (by rw [hω])
  have haeY :
      stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) σ =ᵐ[μ]
        stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ := by
    filter_upwards [haeτ] with ω hω
    simp [stoppedValue, hω]
  have hmap :
      μ.map (fun ω ↦ (stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k)
          σ ω, σ ω)) =
        μ.map (fun ω ↦ (stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ ω, τ ω)) :=
    Measure.map_congr (haeY.prodMk haeτ)
  -- Rewrite the left-hand side in terms of the local abbreviations σ and μ.
  change μ.map (fun ω ↦
    (stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) σ ω, σ ω)) = _
  rw [hmap]
  refine Measure.ext_of_singleton fun p ↦ ?_
  obtain ⟨y, t⟩ := p
  have hpair : Measurable fun ω ↦
      (stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ ω, τ ω) :=
    hY.prodMk hτ
  rw [Measure.map_apply hpair (measurableSet_singleton _), ← singleton_prod_singleton,
    Measure.prod_prod, Measure.map_apply (measurable_of_countable (succInclusion n))
      (measurableSet_singleton _)]
  have hpre : (fun ω ↦ (stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ ω, τ ω)) ⁻¹'
      ({y} ×ˢ {t}) =
      {ω | τ ω = t ∧ stoppedValue (fun k (ω : ℕ → ↥(vertices (n + 1))) ↦ ω k) τ ω = y} := by
    ext ω
    simp [and_comm]
  rw [hpre]
  exact walkLaw_hittingAfter_eq_and_stoppedValue x y t

/-! ### Identification of the skeleton with the iterated restarts -/

/-- For the walk of level `n + 1` started at a vertex of level `n`, almost surely the skeleton and
the durations are the starting points and the second disjoint hits of the iterated restarts. -/
private theorem ae_skeleton_durations_eq_iterate (x : ↥(vertices n)) :
    (fun ω ↦ (skeleton (levelSet n (n + 1)) ω, durations (levelSet n (n + 1)) ω)) =ᵐ[
      walkLaw (n + 1) (succInclusion n x)]
    (fun ω ↦ (fun k ↦ disjointRestart (levelSet n (n + 1)) ω k 0,
      fun k ↦ (disjointHits (levelSet n (n + 1))
        (disjointRestart (levelSet n (n + 1)) ω k) 1).untopD 0)) := by
  filter_upwards [ae_walkLaw_apply_zero (succInclusion n x),
    ae_walkLaw_disjointHits_levelSet_ne_top (n := n + 1) n (succInclusion n x)]
    with ω hω hfin
  have h0 : ω 0 ∈ levelSet n (n + 1) := hω ▸ succInclusion_mem_levelSet x
  apply Prod.ext <;> funext k
  · exact skeleton_eq_disjointRestart h0 (hfin k)
  · exact durations_eq_disjointRestart h0 (hfin k)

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
  let ψ : (ℕ → ↥(vertices (n + 1))) → ℕ → Plane := fun s k ↦ (s k : Plane)
  have hψ : Measurable ψ := by fun_prop
  let φ : ((ℕ → ↥(vertices (n + 1))) × (ℕ → ℕ)) → (ℕ → Plane) × (ℕ → ℕ) := Prod.map ψ id
  have hφ : Measurable φ := hψ.prodMap measurable_id
  let τ : (ℕ → ↥(vertices (n + 1))) → WithTop ℕ :=
    fun ω ↦ disjointHits (levelSet n (n + 1)) ω 1
  have hiter := measurable_prodMk_iterate_stoppedValue (α := ↥(vertices (n + 1)))
    (τ := τ) (measurable_disjointHits (toFinite _).measurableSet 1)
  have hgen :=
    Measure.markovChainLaw_map_prodMk_iterate_stoppedValue_eq_prod
      (κ := (levelNetwork (n + 1)).walk) (η := (levelNetwork n).walk)
      (τ := τ) (ι := succInclusion n) (ρ := crossingLaw)
      (Measure.dirac x)
      (Filtration.adapted_piLE.isStoppingTime_disjointHits (toFinite _).measurableSet 1)
      (measurable_of_countable (succInclusion n))
      fun b ↦ by
        simpa [walkLaw_def] using map_stoppedValue_disjointHits_one_eq_prod b
  have hdirac : (Measure.dirac x).map (succInclusion n) = Measure.dirac (succInclusion n x) :=
    Measure.map_dirac' (measurable_of_countable (succInclusion n)) x
  have hleft :
      (walkLaw (n + 1) (succInclusion n x)).map
          (fun ω ↦
            ((fun k ↦ ((skeleton (levelSet n (n + 1)) ω k : ↥(vertices (n + 1))) : Plane)),
              durations (levelSet n (n + 1)) ω)) =
        ((walkLaw (n + 1) (succInclusion n x)).map
          (fun ω ↦ (fun k ↦ (stoppedValue (fun m ↦ (shift (↥(vertices (n + 1))))^[m])
              τ)^[k] ω 0,
            fun k ↦ (τ
              ((stoppedValue (fun m ↦ (shift (↥(vertices (n + 1))))^[m])
                τ)^[k] ω)).untopD 0))).map φ := by
    rw [Measure.map_map hφ hiter]
    refine Measure.map_congr ?_
    filter_upwards [ae_skeleton_durations_eq_iterate x] with ω hω
    simp only [disjointRestart_def] at hω
    exact congrArg φ hω
  rw [hleft, walkLaw_def, walkLaw_def, ← hdirac, hgen]
  rw [← Measure.map_prod_map _ _ hψ measurable_id, Measure.map_id]
  congr 1
  rw [Measure.map_map hψ (by fun_prop)]
  simp only [ψ, Function.comp_def, coe_succInclusion]

end TauCeti.SierpinskiGasket
