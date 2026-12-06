/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.Filtered.Path
public import TauCeti.Probability.MarkovChain.Separation
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Strong stationary times

Let `X` be a Markov chain with kernel `κ` relative to a filtration `ℱ` under a measure `μ`, and
let `π` be a measure on the state space. A *strong stationary time* is an `ℱ`-stopping time `τ`
with values in `WithTop ℕ` such that, at each time `t`, the state `X t` on the event `{τ = t}` is
distributed according to `π` and independent of that event:
`μ ({τ = t} ∩ {X t ∈ B}) = μ {τ = t} · π B` for every measurable `B`.

If `π` is stationary for `κ`, the chain stays distributed according to `π` after a strong
stationary time: `μ ({τ ≤ t} ∩ {X t ∈ B}) = μ {τ ≤ t} · π B` for every `t`. For a chain started at
a state `x`, the `t`-step law therefore dominates `μ {τ ≤ t} • π`. This bounds the distance to
stationarity by the tail of `τ`, `‖κ^t(x, ·) − π‖ ≤ μ {τ > t}` when `π` is a probability measure,
and, if every state has positive `π`-mass, also the separation distance, `s_x(t) ≤ μ {τ > t}`.

The chain whose rows all equal a probability measure `π` has the strong stationary time `1`: one
step already draws the state from `π`, independently of the past.

## Main declarations

* `TauCeti.Probability.IsStrongStationaryTime`: the strong stationary times of a process.
* `TauCeti.Probability.isStrongStationaryTime_iff_map_restrict`: the condition as an equality of
  measures; `isStrongStationaryTime_iff_measure_inter_preimage_singleton`: on a countable space it
  suffices to test singletons; `isStrongStationaryTime_const_iff`: a constant time `s` is a
  strong stationary time exactly when `X s` has law `π`.
* `TauCeti.Probability.IsStrongStationaryTime.measure_setOf_le_inter_preimage` and
  `TauCeti.Probability.IsStrongStationaryTime.map_restrict_setOf_le`: after a strong stationary
  time the chain stays distributed according to a stationary `π`.
* `TauCeti.Probability.IsStrongStationaryTime.smul_le_pow_apply`: `μ {τ ≤ t} • π ≤ κ^t(x, ·)`.
* `TauCeti.Probability.IsStrongStationaryTime.sepDist_le`: `s_x(t) ≤ μ {τ > t}`.
* `TauCeti.Probability.IsStrongStationaryTime.tvDist_pow_apply_div_two_le`:
  `‖κ^t(x, ·) − π‖ ≤ μ {τ > t}`.
* `TauCeti.Probability.IsMarkovChain.isStrongStationaryTime_one`: the chain whose rows all equal
  `π` has the strong stationary time `1`.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Section 6.4: Definition of a strong stationary time, Remark 6.8,
  Proposition 6.11 and Lemma 6.12.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → S} {π : Measure S} {τ : Ω → WithTop ℕ} {μ : Measure Ω}

/-- A *strong stationary time* for the process `X` and the measure `π` under `μ`: an `ℱ`-stopping
time `τ` such that, for every time `t`, the state `X t` on the event `{τ = t}` has law `π` and is
independent of that event, `μ ({τ = t} ∩ {X t ∈ B}) = μ {τ = t} · π B`. -/
structure IsStrongStationaryTime (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → S) (π : Measure S)
    (τ : Ω → WithTop ℕ) (μ : Measure Ω) : Prop where
  isStoppingTime : IsStoppingTime ℱ τ
  measure_inter_preimage : ∀ (t : ℕ) {B : Set S}, MeasurableSet B →
    μ ({ω | τ ω = t} ∩ X t ⁻¹' B) = μ {ω | τ ω = t} * π B

/-- For a measurable process, the strong stationarity condition at time `t` says that the
restricted law of `X t` on the event `{τ = t}` is `μ {τ = t} • π`. -/
theorem isStrongStationaryTime_iff_map_restrict (hX : ∀ t, Measurable (X t)) :
    IsStrongStationaryTime ℱ X π τ μ ↔ IsStoppingTime ℱ τ ∧
      ∀ t : ℕ, (μ.restrict {ω | τ ω = t}).map (X t) = μ {ω | τ ω = t} • π := by
  have key (t : ℕ) : (μ.restrict {ω | τ ω = t}).map (X t) = μ {ω | τ ω = t} • π ↔
      ∀ B, MeasurableSet B → μ ({ω | τ ω = t} ∩ X t ⁻¹' B) = μ {ω | τ ω = t} * π B := by
    refine Measure.ext_iff.trans (forall₂_congr fun B hB => ?_)
    rw [Measure.map_apply (hX t) hB, Measure.restrict_apply (hX t hB), inter_comm, smul_apply,
      smul_eq_mul]
  exact ⟨fun h => ⟨h.isStoppingTime, fun t => (key t).2 fun _ => h.measure_inter_preimage t⟩,
    fun h => ⟨h.1, fun t _ hB => (key t).1 (h.2 t) _ hB⟩⟩

/-- On a countable space with measurable singletons, a stopping time is a strong stationary time
as soon as the stationarity condition holds for the singletons. -/
theorem isStrongStationaryTime_iff_measure_inter_preimage_singleton [Countable S]
    [MeasurableSingletonClass S] (hX : ∀ t, Measurable (X t)) :
    IsStrongStationaryTime ℱ X π τ μ ↔ IsStoppingTime ℱ τ ∧
      ∀ (t : ℕ) (y : S), μ ({ω | τ ω = t} ∩ X t ⁻¹' {y}) = μ {ω | τ ω = t} * π {y} := by
  refine ⟨fun h => ⟨h.isStoppingTime, fun t y => h.measure_inter_preimage t
    (measurableSet_singleton y)⟩, fun ⟨hτ, h⟩ => (isStrongStationaryTime_iff_map_restrict hX).2
      ⟨hτ, fun t => Measure.ext_of_singleton fun y => ?_⟩⟩
  rw [Measure.map_apply (hX t) (measurableSet_singleton y),
    Measure.restrict_apply (hX t (measurableSet_singleton y)), inter_comm, h t y, smul_apply,
    smul_eq_mul]

/-- A constant time `s` is a strong stationary time exactly when the state at time `s` has law
`π`, up to the total mass of `μ`. -/
theorem isStrongStationaryTime_const_iff (s : ℕ) (hX : Measurable (X s)) :
    IsStrongStationaryTime ℱ X π (fun _ => s) μ ↔ μ.map (X s) = μ univ • π := by
  refine ⟨fun h => Measure.ext fun B hB => ?_,
    fun h => ⟨isStoppingTime_const ℱ s, fun t B hB => ?_⟩⟩
  · simpa [Measure.map_apply hX hB] using h.measure_inter_preimage s hB
  · rcases eq_or_ne t s with rfl | ht
    · simpa [Measure.map_apply hX hB] using congrArg (fun ν : Measure S => ν B) h
    · simp [ht.symm]

namespace IsStrongStationaryTime

variable {κ : Kernel S S} [IsMarkovKernel κ]

/-- At every time `t` after the strong stationary time has occurred at time `s`, the chain is still
distributed according to a stationary `π`, independently of the event `{τ = s}`. -/
theorem map_restrict_setOf_eq_of_le (hτ : IsStrongStationaryTime ℱ X π τ μ)
    (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π) {s t : ℕ} (hst : s ≤ t) :
    (μ.restrict {ω | τ ω = s}).map (X t) = μ {ω | τ ω = s} • π := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  have hs := ((isStrongStationaryTime_iff_map_restrict fun _ => hX.adapted.measurable).1 hτ).2 s
  have hA : MeasurableSet[ℱ s] {ω | τ ω = s} := hτ.isStoppingTime.measurableSet_eq s
  rw [hX.map_restrict_add s k hA, hs, Measure.comp_smul, hπ.pow_comp]

/-- **Remark 6.8 of Levin–Peres.** After a strong stationary time the chain stays distributed
according to a stationary `π`: on the event `{τ ≤ t}` the state `X t` has law `π` and is
independent of that event, `μ ({τ ≤ t} ∩ {X t ∈ B}) = μ {τ ≤ t} · π B`. -/
theorem measure_setOf_le_inter_preimage (hτ : IsStrongStationaryTime ℱ X π τ μ)
    (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π) (t : ℕ) {B : Set S}
    (hB : MeasurableSet B) :
    μ ({ω | τ ω ≤ t} ∩ X t ⁻¹' B) = μ {ω | τ ω ≤ t} * π B := by
  have hU : {ω | τ ω ≤ t} = ⋃ s ∈ Finset.range (t + 1), {ω | τ ω = s} := by
    have key (a : WithTop ℕ) : a ≤ t ↔ ∃ s ∈ Finset.range (t + 1), a = s := by
      cases a <;> simp
    ext ω
    simpa using key (τ ω)
  have hmeas (s : ℕ) : MeasurableSet {ω | τ ω = s} :=
    ℱ.le s _ (hτ.isStoppingTime.measurableSet_eq s :)
  have hdisj : PairwiseDisjoint (↑(Finset.range (t + 1))) fun s : ℕ => {ω | τ ω = s} :=
    fun s _ s' _ hne => disjoint_left.2 fun ω (h₁ : τ ω = s) (h₂ : τ ω = s') =>
      hne (WithTop.coe_injective (h₁.symm.trans h₂))
  rw [hU, iUnion₂_inter, measure_biUnion_finset (hdisj.mono fun s => inter_subset_left)
      fun s _ => (hmeas s).inter (hX.adapted.measurable hB),
    measure_biUnion_finset hdisj fun s _ => hmeas s, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h := congrArg (fun ν : Measure S => ν B)
    (hτ.map_restrict_setOf_eq_of_le hX hπ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)))
  simp only [Measure.map_apply (hX.adapted.measurable) hB,
    Measure.restrict_apply (hX.adapted.measurable hB), smul_apply, smul_eq_mul] at h
  rwa [inter_comm]

/-- The measure form of
`TauCeti.Probability.IsStrongStationaryTime.measure_setOf_le_inter_preimage`: the restricted law
of `X t` on the event `{τ ≤ t}` is `μ {τ ≤ t} • π`. -/
theorem map_restrict_setOf_le (hτ : IsStrongStationaryTime ℱ X π τ μ)
    (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π) (t : ℕ) :
    (μ.restrict {ω | τ ω ≤ t}).map (X t) = μ {ω | τ ω ≤ t} • π := by
  ext B hB
  rw [Measure.map_apply hX.adapted.measurable hB,
    Measure.restrict_apply (hX.adapted.measurable hB), inter_comm,
    hτ.measure_setOf_le_inter_preimage hX hπ t hB, smul_apply, smul_eq_mul]

variable {x : S}

/-- For a chain started at `x`, the `t`-step law dominates `π` scaled by the probability that a
strong stationary time for a stationary `π` has occurred by time `t`:
`μ {τ ≤ t} • π ≤ κ^t(x, ·)`. -/
theorem smul_le_pow_apply (hτ : IsStrongStationaryTime ℱ X π τ μ) (hX : IsMarkovChain ℱ X κ μ)
    [IsProbabilityMeasure μ] (h0 : ∀ᵐ ω ∂μ, X 0 ω = x) (hπ : κ.Invariant π) (t : ℕ) :
    μ {ω | τ ω ≤ t} • π ≤ (κ ^ t) x := by
  -- The state at time `t` has law `κ ^ t` started at `x`.
  have hlaw : μ.map (X t) = (κ ^ t) x := by
    have h := hX.map_restrict_add 0 t MeasurableSet.univ
    rw [Measure.restrict_univ, Nat.zero_add, Measure.map_congr h0, Measure.map_const,
      measure_univ, one_smul] at h
    rw [h]
    exact Measure.dirac_bind (Kernel.measurable _) x
  rw [← hτ.map_restrict_setOf_le hX hπ t, ← hlaw]
  exact Measure.map_mono Measure.restrict_le_self hX.adapted.measurable

/-- The probability that a stopping time has not occurred by time `t`. -/
private theorem measureReal_setOf_lt (hτ : IsStoppingTime ℱ τ) [IsProbabilityMeasure μ] (t : ℕ) :
    μ.real {ω | (t : WithTop ℕ) < τ ω} = 1 - μ.real {ω | τ ω ≤ t} := by
  have hle : {ω | (t : WithTop ℕ) < τ ω} = {ω | τ ω ≤ t}ᶜ := by
    ext ω
    simp
  have hm : MeasurableSet {ω | τ ω ≤ t} := ℱ.le t _ (hτ.measurableSet_le t :)
  rw [hle, probReal_compl_eq_one_sub hm]

/-- **Lemma 6.12 of Levin–Peres.** For a chain started at `x`, a strong stationary time for a
stationary `π` charging every state bounds the separation distance by its tail:
`s_x(t) ≤ μ {τ > t}`. -/
theorem sepDist_le (hτ : IsStrongStationaryTime ℱ X π τ μ) (hX : IsMarkovChain ℱ X κ μ)
    [IsProbabilityMeasure μ] (h0 : ∀ᵐ ω ∂μ, X 0 ω = x) (hπ : κ.Invariant π)
    (hpos : ∀ y, π.real {y} ≠ 0) (t : ℕ) :
    κ.sepDist π x t ≤ μ.real {ω | (t : WithTop ℕ) < τ ω} := by
  have : Nonempty S := ⟨x⟩
  rw [Kernel.sepDist_le_iff_forall_one_sub_mul_le hpos, measureReal_setOf_lt hτ.isStoppingTime,
    sub_sub_cancel]
  intro y
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul, ← smul_eq_mul, ← smul_apply]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hτ.smul_le_pow_apply hX h0 hπ t {y})

/-- **Proposition 6.11 of Levin–Peres.** For a chain started at `x`, a strong stationary time for
a stationary probability measure `π` bounds the distance to stationarity by its tail:
`‖κ^t(x, ·) − π‖ ≤ μ {τ > t}`. -/
theorem tvDist_pow_apply_div_two_le (hτ : IsStrongStationaryTime ℱ X π τ μ)
    (hX : IsMarkovChain ℱ X κ μ) [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (h0 : ∀ᵐ ω ∂μ, X 0 ω = x) (hπ : κ.Invariant π) (t : ℕ) :
    tvDist ((κ ^ t) x) π / 2 ≤ μ.real {ω | (t : WithTop ℕ) < τ ω} := by
  refine tvDist_div_two_le_of_smul_le ?_
  rw [measureReal_setOf_lt hτ.isStoppingTime, sub_sub_cancel, ofReal_measureReal]
  exact hτ.smul_le_pow_apply hX h0 hπ t

end IsStrongStationaryTime

/-- The chain whose rows all equal a probability measure `π` has the strong stationary time `1`:
its state at time `1` is drawn from `π` independently of the past. -/
theorem IsMarkovChain.isStrongStationaryTime_one [IsProbabilityMeasure π]
    (hX : IsMarkovChain ℱ X (Kernel.const S π) μ) :
    IsStrongStationaryTime ℱ X π (fun _ => 1) μ := by
  have h := hX.map_restrict_add 0 1 MeasurableSet.univ
  rw [Measure.restrict_univ, Nat.zero_add, pow_one, Measure.const_comp,
    Measure.map_apply hX.adapted.measurable MeasurableSet.univ, preimage_univ] at h
  simpa using (isStrongStationaryTime_const_iff 1 hX.adapted.measurable).2 h

end TauCeti.Probability
