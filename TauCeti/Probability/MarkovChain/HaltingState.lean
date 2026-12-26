/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.StrongStationaryTime
import TauCeti.Probability.MarkovChain.Filtered.Path
import TauCeti.Probability.Process.Stopping.Basic

/-!
# Halting states for strong stationary times

A halting state for a strong stationary time `τ` is a state `y` such that, at each time `t`,
`X t = y` almost surely implies `τ ≤ t`. For instance, in a walk that refreshes one bit at a
time, reaching the antipode of the starting point certifies that every bit has been refreshed.

For an invariant law charging every state, the tail bound `IsStrongStationaryTime.sepDist_le`
is sharp in the presence of a halting state. Thus the tail of `τ` is minimal among all strong
stationary times for the chain started at the same state. The results are pointwise in time:
only the implication at the time under consideration is needed. On a finite state space this
also gives a converse, with a possibly different witness `y` at each time.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Definition 6.13 and Proposition 6.14.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability.IsStrongStationaryTime

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → S} {π : Measure S} {τ : Ω → WithTop ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Kernel S S} [IsMarkovKernel κ]
  {x y : S} {t : ℕ}

/-- The excess of the `t`-step law over `P(τ ≤ t) • π` on a measurable set `B` is precisely
its mass from paths on which the strong stationary time has not yet occurred. -/
theorem measureReal_setOf_lt_inter_preimage (h : IsStrongStationaryTime ℱ X π τ μ)
    (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π) (h₀ : ∀ᵐ ω ∂μ, X 0 ω = x)
    (t : ℕ) {B : Set S} (hB : MeasurableSet B) :
    μ.real ({ω | ↑t < τ ω} ∩ X t ⁻¹' B) =
      ((κ ^ t) x).real B - (1 - μ.real {ω | ↑t < τ ω}) * π.real B := by
  have hstopped : μ.real ({ω | τ ω ≤ t} ∩ X t ⁻¹' B) = μ.real {ω | τ ω ≤ t} * π.real B := by
    simpa only [measureReal_def, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal (h.measure_setOf_le_inter_preimage hX hπ t hB)
  have hsplit : {ω | ↑t < τ ω} ∩ X t ⁻¹' B = X t ⁻¹' B \ {ω | τ ω ≤ t} := by
    ext ω
    simp [not_le, and_comm]
  rw [h.isStoppingTime.measureReal_setOf_lt_eq_one_sub, sub_sub_cancel,
    ← hX.map_eq_pow_apply h₀ t, map_measureReal_apply hX.adapted.measurable hB]
  rw [eq_sub_iff_add_eq, ← hstopped, hsplit, inter_comm]
  exact measureReal_sdiff_add_inter (ℱ.le t _ (h.isStoppingTime.measurableSet_le_natCast t))

/-- The relative deficit on `B` equals the tail probability exactly when finding the chain
in `B` at time `t` certifies that the strong stationary time has occurred by then. -/
theorem one_sub_div_eq_measureReal_setOf_lt_iff (h : IsStrongStationaryTime ℱ X π τ μ)
    (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π) (h₀ : ∀ᵐ ω ∂μ, X 0 ω = x)
    (t : ℕ) {B : Set S} (hB : MeasurableSet B) (hpos : π.real B ≠ 0) :
    1 - ((κ ^ t) x).real B / π.real B = μ.real {ω | ↑t < τ ω} ↔
      ∀ᵐ ω ∂μ, X t ω ∈ B → τ ω ≤ t := by
  have hbad : {ω | ¬ (X t ω ∈ B → τ ω ≤ t)} = {ω | ↑t < τ ω} ∩ X t ⁻¹' B := by
    ext ω
    simp [not_imp, not_le, and_comm]
  rw [ae_iff, hbad, ← measureReal_eq_zero_iff, h.measureReal_setOf_lt_inter_preimage hX hπ h₀ t hB]
  rw [sub_eq_zero, ← div_eq_iff hpos]
  grind

variable [MeasurableSingletonClass S]

/-- **Halting state criterion** (Levin–Peres, Proposition 6.14). If being at `y` at time `t`
implies that `τ` has already occurred, the separation distance is exactly `P(τ > t)`. -/
theorem sepDist_eq_of_haltingState (h : IsStrongStationaryTime ℱ X π τ μ)
    (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π) (hpos : ∀ z, π {z} ≠ 0)
    (h₀ : ∀ᵐ ω ∂μ, X 0 ω = x) (hhalt : ∀ᵐ ω ∂μ, X t ω = y → τ ω ≤ t) :
    κ.sepDist π x t = μ.real {ω | ↑t < τ ω} := by
  refine le_antisymm (h.sepDist_le hX hπ hpos h₀ t) ?_
  rcases eq_or_ne (π.real {y}) 0 with hy | hy
  · rw [Kernel.sepDist_eq_one_of_measureReal_eq_zero hy]
    exact measureReal_le_one
  have heq := (h.one_sub_div_eq_measureReal_setOf_lt_iff hX hπ h₀ t
    (measurableSet_singleton y) hy).mpr hhalt
  exact heq.ge.trans (Kernel.one_sub_div_le_sepDist y)

/-- On a finite space with a positive finite invariant measure, equality in the separation
bound at time `t` is equivalent to the existence of a halting witness at that time. -/
theorem sepDist_eq_iff_exists_haltingState [Finite S] [IsFiniteMeasure π]
    (h : IsStrongStationaryTime ℱ X π τ μ) (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π)
    (hpos : ∀ z, π {z} ≠ 0) (h₀ : ∀ᵐ ω ∂μ, X 0 ω = x) (t : ℕ) :
    κ.sepDist π x t = μ.real {ω | ↑t < τ ω} ↔ ∃ y, ∀ᵐ ω ∂μ, X t ω = y → τ ω ≤ t := by
  refine ⟨fun heq ↦ ?_, fun ⟨_, hy⟩ ↦ h.sepDist_eq_of_haltingState hX hπ hpos h₀ hy⟩
  have : Nonempty S := ⟨x⟩
  rw [Kernel.sepDist_def] at heq
  obtain ⟨y, hy⟩ := exists_eq_ciSup_of_finite (f := fun z ↦ 1 - ((κ ^ t) x).real {z} / π.real {z})
  exact ⟨y, (h.one_sub_div_eq_measureReal_setOf_lt_iff hX hπ h₀ t (measurableSet_singleton y)
    ((measureReal_ne_zero_iff).mpr (hpos y))).mp (hy.trans heq)⟩

/-- A strong stationary time with a halting state of positive finite mass has minimal tail
probability, even if other states have zero mass. The competing time may use a different
realization of the same chain, including different auxiliary randomness. -/
theorem measureReal_setOf_lt_le_of_haltingState (h : IsStrongStationaryTime ℱ X π τ μ)
    (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π) (hy : π.real {y} ≠ 0)
    (h₀ : ∀ᵐ ω ∂μ, X 0 ω = x) (hhalt : ∀ᵐ ω ∂μ, X t ω = y → τ ω ≤ t)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ℱ' : Filtration ℕ mΩ'} {X' : ℕ → Ω' → S}
    {τ' : Ω' → WithTop ℕ} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (h' : IsStrongStationaryTime ℱ' X' π τ' μ') (hX' : IsMarkovChain ℱ' X' κ μ')
    (h₀' : ∀ᵐ ω ∂μ', X' 0 ω = x) :
    μ.real {ω | ↑t < τ ω} ≤ μ'.real {ω | ↑t < τ' ω} := by
  have heq := (h.one_sub_div_eq_measureReal_setOf_lt_iff hX hπ h₀ t
    (measurableSet_singleton y) hy).mpr hhalt
  rw [← heq, sub_le_comm, le_div_iff₀ (measureReal_nonneg.lt_of_ne' hy)]
  exact h'.one_sub_measureReal_setOf_lt_mul_le hX' hπ h₀' t {y}

end TauCeti.Probability.IsStrongStationaryTime
