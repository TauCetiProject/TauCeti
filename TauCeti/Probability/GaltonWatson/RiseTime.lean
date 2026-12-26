/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.RiseTime
public import TauCeti.Probability.GaltonWatson.Regeneration
import TauCeti.MeasureTheory.Constructions.Cylinder.Events

/-!
# Regeneration at the rise times of the forest height

The rise times `σⱼ = TauCeti.forestRiseTime m x j` of the height process above a threshold
`m` are stopping times of the Łukasiewicz walk (`TauCeti.isStoppingTime_forestRiseTime`).
For independent offspring counts with common law `ν`, the gap `σⱼ₊₁ - σⱼ` is the first rise
time of the height restarted at `σⱼ`, so the regeneration of the height at stopping times
makes it independent of the history up to `σⱼ`, with the law of `σ₁`
(`TauCeti.measure_inter_forestRiseTime_succ_lt_add`). In particular
`P(σⱼ < T, σⱼ₊₁ < σⱼ + d) = P(σⱼ < T) P(σ₁ < d) ≤ P(σ₁ < d)`.

This is the bound `F(x) ≤ P(τ₁ < x)` in the proof of Theorem 2.3.1 of Duquesne and Le Gall,
*Random trees, Lévy processes and spatial branching processes*, Astérisque 281 (2002),
pp. 53–57, obtained there from their Lemma 2.3.5.
-/

public section

open MeasureTheory ProbabilityTheory Set Function

namespace TauCeti

open Probability

/-- The restarted height at time `t` after a cut at `i` is known from the walk history at
time `i + t`. -/
theorem measurable_restartedForestHeight (i t : ℕ) :
    Measurable[forestWalkFiltration (i + t)] fun x ↦ restartedForestHeight x i t := by
  rw [forestWalkFiltration_apply, drawFiltration_apply]
  exact (dependsOn_restartedForestHeight i t).measurable_cylinderEvents (finite_Iio _)

/-- The rise times of the height process are stopping times of the Łukasiewicz walk. -/
theorem isStoppingTime_forestRiseTime (m j : ℕ) :
    IsStoppingTime forestWalkFiltration fun x ↦ forestRiseTime m x j := by
  induction j with
  | zero => exact fun n ↦ by simp
  | succ j ih =>
    intro n
    -- `σⱼ₊₁ ≤ n` when `σⱼ = i ≤ n` and the height restarted at `i` exceeds `m` by time `n`.
    have hset : {x | forestRiseTime m x (j + 1) ≤ (n : WithTop ℕ)} = ⋃ i ∈ Finset.range (n + 1),
        ({x | forestRiseTime m x j = i} ∩ ⋃ t ∈ Finset.range (n + 1 - i),
          {x | m < restartedForestHeight x i t}) := by
      ext x
      simp only [mem_ofPred_eq, forestRiseTime_succ_le_iff, mem_iUnion, mem_inter_iff,
        Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨i, t, hi, hn, ht⟩
        exact ⟨i, by omega, hi, t, by omega, ht⟩
      · rintro ⟨i, hin, hi, t, htn, ht⟩
        exact ⟨i, t, hi, by omega, ht⟩
    -- The stopping-time condition is stated with the `WithTop.some` coercion; `hset` uses the
    -- definitionally equal cast `ℕ → WithTop ℕ`.
    refine (congrArg (MeasurableSet[forestWalkFiltration n]) hset).mpr ?_
    refine Finset.measurableSet_biUnion _ fun i hi ↦ ?_
    refine MeasurableSet.inter (forestWalkFiltration.mono (by simp at hi; omega) _
      (ih.measurableSet_eq_of_countable i)) (Finset.measurableSet_biUnion _ fun t ht ↦ ?_)
    exact forestWalkFiltration.mono (by simp at ht; omega) _
      (measurable_restartedForestHeight i t (measurableSet_Ioi (a := m)))

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- **Regeneration at a rise time.** For an event `A` of the history up to the rise time `σⱼ`,
the gap `σⱼ₊₁ - σⱼ` is below `d` on `A` with probability `P(A ∩ {σⱼ < ⊤}) P(σ₁ < d)`: the gap
is independent of `A ∩ {σⱼ < ⊤}` and has the law of `σ₁` there. -/
theorem measure_inter_forestRiseTime_succ_lt_add {m j : ℕ} {A : Set (ℕ → ℕ)}
    (hA : MeasurableSet[(isStoppingTime_forestRiseTime m j).measurableSpace] A) (d : ℕ) :
    Measure.infinitePi (fun _ ↦ ν)
        (A ∩ {x | forestRiseTime m x (j + 1) < forestRiseTime m x j + d}) =
      Measure.infinitePi (fun _ ↦ ν) (A ∩ {x | forestRiseTime m x j ≠ ⊤}) *
        Measure.infinitePi (fun _ ↦ ν) {x | forestRiseTime m x 1 < d} := by
  have hτ := isStoppingTime_forestRiseTime m j
  set A' := A ∩ {x | forestRiseTime m x j ≠ ⊤}
  -- The gap below `d` is an event of the restarted height path.
  set S : Set (ℕ → ℕ) := {h | ∃ t < d, m < h t}
  have hS : MeasurableSet S := by
    have : S = ⋃ t ∈ Iio d, (fun h : ℕ → ℕ ↦ h t) ⁻¹' Ioi m := by
      ext h
      simp [S]
    rw [this]
    exact MeasurableSet.biUnion (to_countable _) fun t _ ↦
      measurable_pi_apply t (measurableSet_Ioi (a := m))
  have hevent : A ∩ {x | forestRiseTime m x (j + 1) < forestRiseTime m x j + d} =
      (fun x ↦ restartedForestHeight x (forestRiseTime m x j).untopA) ⁻¹' S ∩ A' := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, S, A']
    by_cases h : forestRiseTime m x j = ⊤
    · simp [forestRiseTime_succ_of_eq_top h, h]
    obtain ⟨i, hi⟩ : ∃ i : ℕ, forestRiseTime m x j = i := ⟨_, (WithTop.coe_untop _ h).symm⟩
    rw [hi, forestRiseTime_succ_lt_add_iff hi]
    simp only [ne_eq, WithTop.natCast_ne_top, not_false_eq_true, and_true]
    -- `(i : WithTop ℕ).untopA` reduces to `i`.
    exact and_comm
  have hA' : MeasurableSet A' :=
    (hτ.measurableSpace_le _ hA).inter hτ.measurableSet_eq_top.compl
  have hlaw := hτ.hasLaw_restrict_restartedForestHeight (ν := ν) hA
  rw [hevent, ← Measure.restrict_apply' hA', ← Measure.map_apply_of_aemeasurable
    hlaw.aemeasurable hS, hlaw.map_eq, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_forestHeight hS]
  congr 2
  ext x
  exact forestRiseTime_one_lt_iff.symm

/-- **The regeneration bound for successive rises.** The probability that the rise time
`σⱼ` comes before `T` and is followed by the next one within `d` steps factors as
`P(σⱼ < T) P(σ₁ < d)`. -/
theorem measure_forestRiseTime_lt_and_succ_lt_add (m j T d : ℕ) :
    Measure.infinitePi (fun _ ↦ ν)
        {x | forestRiseTime m x j < T ∧ forestRiseTime m x (j + 1) < forestRiseTime m x j + d} =
      Measure.infinitePi (fun _ ↦ ν) {x | forestRiseTime m x j < T} *
        Measure.infinitePi (fun _ ↦ ν) {x | forestRiseTime m x 1 < d} := by
  -- `measurableSet_lt'` states the event with the `WithTop.some` coercion of `T`.
  have hT : MeasurableSet[(isStoppingTime_forestRiseTime m j).measurableSpace]
      {x | forestRiseTime m x j < (T : WithTop ℕ)} :=
    (isStoppingTime_forestRiseTime m j).measurableSet_lt' T
  have hfin : {x | forestRiseTime m x j < (T : WithTop ℕ)} ∩ {x | forestRiseTime m x j ≠ ⊤} =
      {x | forestRiseTime m x j < (T : WithTop ℕ)} :=
    inter_eq_left.mpr fun _ hx ↦ ne_top_of_lt hx
  rw [ofPred_and, measure_inter_forestRiseTime_succ_lt_add hT, hfin]

/-- The probability that a rise time before `T` is followed by the next one within `d` steps
is at most the probability that the first rise time is below `d`. -/
theorem measure_forestRiseTime_lt_and_succ_lt_add_le (m j T d : ℕ) :
    Measure.infinitePi (fun _ ↦ ν)
        {x | forestRiseTime m x j < T ∧ forestRiseTime m x (j + 1) < forestRiseTime m x j + d} ≤
      Measure.infinitePi (fun _ ↦ ν) {x | forestRiseTime m x 1 < d} := by
  rw [measure_forestRiseTime_lt_and_succ_lt_add]
  exact mul_le_of_le_one_left' prob_le_one

end TauCeti
