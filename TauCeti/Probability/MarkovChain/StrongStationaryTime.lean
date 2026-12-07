/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.MarkovChain.Separation
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Filtered.Path

/-!
# Strong stationary times

A strong stationary time of a process `X` for a measure `π` on its states is a stopping time `τ`,
possibly infinite, at which the process has law `π` independently of the value of `τ`:

```text
P(τ = t, X t ∈ B) = P(τ = t) · π B    for every finite time t and measurable set B.
```

For a Markov chain with an invariant law `π`, the identity persists once `τ` has occurred:
`P(τ ≤ t, X t ∈ B) = P(τ ≤ t) · π B`. Run from a fixed state `x`, the `t`-step law of the chain
therefore dominates `P(τ ≤ t) • π`, so a strong stationary time bounds the separation distance
`s_x(t)` of the chain from `π`, and with it half the total variation distance from the `t`-step
law to `π`, by the probability `P(τ > t)` that the time has not yet occurred. Concrete strong
stationary times, such as the time at which every coordinate of a walk on the hypercube has been
refreshed, turn this into explicit mixing bounds.

The chain is given by `TauCeti.Probability.IsMarkovChain ℱ X κ μ`, relative to the same
filtration `ℱ` for which `τ` is a stopping time. No countability or topology is needed on the
state space for the identity at times `τ ≤ t`; the separation bound uses measurable singletons.

## Main declarations

* `TauCeti.Probability.IsStrongStationaryTime`: the strong stationary time property.
* `TauCeti.Probability.isStrongStationaryTime_iff_measure_inter_singleton`: on a countable state
  space it suffices to test single states.
* `TauCeti.Probability.IsStrongStationaryTime.measure_setOf_le_inter_preimage`: for a Markov
  chain and an invariant `π`, `P(τ ≤ t, X t ∈ B) = P(τ ≤ t) · π B`.
* `TauCeti.Probability.IsStrongStationaryTime.sepDist_le`: for a chain started at `x` and an
  invariant `π` charging every state, `s_x(t) ≤ P(τ > t)`.
* `TauCeti.Probability.IsStrongStationaryTime.tvDist_pow_apply_div_two_le`: when moreover `π` is
  a probability measure, half the total variation distance from the `t`-step law to `π` is at
  most `P(τ > t)`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Chapter 6: the definition of strong
  stationary times, Remark 6.8, Proposition 6.11 and Lemma 6.12.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → S} {π : Measure S} {τ : Ω → WithTop ℕ} {μ : Measure Ω}

/-- The event `{τ = t}` is known at time `t`, with `t` cast to `WithTop ℕ` as a natural number. -/
private theorem measurableSet_eq_natCast (hτ : IsStoppingTime ℱ τ) (t : ℕ) :
    MeasurableSet[ℱ t] {ω | τ ω = t} := by
  simpa only [Nat.cast_withTop] using hτ.measurableSet_eq t

/-- The event `{τ ≤ t}` is known at time `t`, with `t` cast to `WithTop ℕ` as a natural number. -/
private theorem measurableSet_le_natCast (hτ : IsStoppingTime ℱ τ) (t : ℕ) :
    MeasurableSet[ℱ t] {ω | τ ω ≤ t} := by
  simpa only [Nat.cast_withTop] using hτ.measurableSet_le t

/-- A *strong stationary time* of the process `X` for the measure `π`, relative to the filtration
`ℱ` and the sample measure `μ`: a stopping time `τ` of `ℱ`, possibly infinite, such that at every
finite time `t` the event `{τ = t}` and the state `X t` satisfy
`μ (τ = t, X t ∈ B) = μ (τ = t) · π B`. For a probability measure `π` this says that, on the event
that `τ` is finite, the state of the process at time `τ` has law `π` and is independent of `τ`. -/
structure IsStrongStationaryTime (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → S) (π : Measure S)
    (τ : Ω → WithTop ℕ) (μ : Measure Ω) : Prop where
  isStoppingTime : IsStoppingTime ℱ τ
  measure_inter_preimage : ∀ (t : ℕ) {B : Set S}, MeasurableSet B →
    μ ({ω | τ ω = t} ∩ X t ⁻¹' B) = μ {ω | τ ω = t} * π B

/-- On a countable state space with measurable singletons, a stopping time is a strong stationary
time exactly when the defining identity holds for single states,
`μ (τ = t, X t = y) = μ (τ = t) · π {y}`. -/
theorem isStrongStationaryTime_iff_measure_inter_singleton [Countable S]
    [MeasurableSingletonClass S] (hX : ∀ t, Measurable (X t)) :
    IsStrongStationaryTime ℱ X π τ μ ↔ IsStoppingTime ℱ τ ∧
      ∀ (t : ℕ) (y : S), μ ({ω | τ ω = t} ∩ X t ⁻¹' {y}) = μ {ω | τ ω = t} * π {y} := by
  refine ⟨fun h ↦ ⟨h.isStoppingTime, fun t y ↦ h.measure_inter_preimage t
    (measurableSet_singleton y)⟩, fun ⟨hτ, h⟩ ↦ ⟨hτ, fun t B hB ↦ ?_⟩⟩
  have hE : MeasurableSet {ω | τ ω = t} := ℱ.le t _ (measurableSet_eq_natCast hτ t)
  -- Both sides are measures in `B` that agree on singletons.
  have hmeas : (μ.restrict {ω | τ ω = t}).map (X t) = μ {ω | τ ω = t} • π :=
    Measure.ext_of_singleton fun y ↦ by
      rw [Measure.map_apply (hX t) (measurableSet_singleton y), Measure.restrict_apply'
        hE, inter_comm, smul_apply, smul_eq_mul, h t y]
  have hB' := congrArg (· B) hmeas
  simp only [Measure.map_apply (hX t) hB, Measure.restrict_apply' hE, smul_apply,
    smul_eq_mul] at hB'
  rwa [inter_comm] at hB'

namespace IsStrongStationaryTime

variable {κ : Kernel S S} [IsMarkovKernel κ]

/-- On the event `{τ = t}`, the restricted law of the state `X t` is `μ (τ = t) • π`. -/
theorem map_restrict_eq_smul (h : IsStrongStationaryTime ℱ X π τ μ) {t : ℕ}
    (hX : Measurable (X t)) :
    (μ.restrict {ω | τ ω = t}).map (X t) = μ {ω | τ ω = t} • π := by
  have hE : MeasurableSet {ω | τ ω = t} := ℱ.le t _ (measurableSet_eq_natCast h.isStoppingTime t)
  ext B hB
  rw [Measure.map_apply hX hB, Measure.restrict_apply' hE, inter_comm, smul_apply,
    smul_eq_mul, h.measure_inter_preimage t hB]

/-- For a Markov chain and an invariant measure `π`, the restricted law of the state `X t` on the
event `{τ ≤ t}` that the strong stationary time has occurred is `μ (τ ≤ t) • π`. -/
theorem map_restrict_setOf_le_eq_smul (h : IsStrongStationaryTime ℱ X π τ μ)
    (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π) (t : ℕ) :
    (μ.restrict {ω | τ ω ≤ t}).map (X t) = μ {ω | τ ω ≤ t} • π := by
  have hXm (n : ℕ) : Measurable (X n) := hX.adapted.measurable
  induction t with
  | zero =>
    simpa only [Nat.cast_zero, nonpos_iff_eq_zero] using h.map_restrict_eq_smul (hXm 0)
  | succ t ih =>
    -- Split `{τ ≤ t + 1}` into `{τ ≤ t}`, where the chain moves one step from `π`, and
    -- `{τ = t + 1}`, where the defining identity applies.
    have key (s : WithTop ℕ) : s ≤ ↑(t + 1) ↔ s ≤ t ∨ s = ↑(t + 1) := by
      cases s with
      | top => simp only [top_le_iff, WithTop.natCast_ne_top, WithTop.top_ne_natCast, or_self]
      | coe n => simp only [Nat.cast_withTop, WithTop.coe_le_coe, WithTop.coe_inj]; omega
    have hsplit : {ω | τ ω ≤ ↑(t + 1)} = {ω | τ ω ≤ t} ∪ {ω | τ ω = ↑(t + 1)} := by
      simp only [key, ofPred_or]
    have hdisj : Disjoint {ω | τ ω ≤ t} {ω | τ ω = ↑(t + 1)} :=
      disjoint_left.mpr fun ω (h₁ : τ ω ≤ t) (h₂ : τ ω = ↑(t + 1)) ↦ by
        rw [h₂, Nat.cast_le] at h₁
        omega
    have hE : MeasurableSet {ω | τ ω = ↑(t + 1)} :=
      ℱ.le _ _ (measurableSet_eq_natCast h.isStoppingTime (t + 1))
    have hstep : (μ.restrict {ω | τ ω ≤ t}).map (X (t + 1)) = μ {ω | τ ω ≤ t} • π := by
      rw [hX.map_restrict_add t 1 (measurableSet_le_natCast h.isStoppingTime t), ih, pow_one,
        (hπ.smul _).def]
    rw [hsplit, Measure.restrict_union hdisj hE, Measure.map_add _ _ (hXm _), hstep,
      h.map_restrict_eq_smul (hXm _), measure_union hdisj hE, add_smul]

/-- **Remark 6.8 of Levin–Peres.** For a Markov chain and an invariant measure `π`, the identity
defining a strong stationary time persists after it occurs:
`μ (τ ≤ t, X t ∈ B) = μ (τ ≤ t) · π B`. -/
theorem measure_setOf_le_inter_preimage (h : IsStrongStationaryTime ℱ X π τ μ)
    (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π) (t : ℕ) {B : Set S}
    (hB : MeasurableSet B) :
    μ ({ω | τ ω ≤ t} ∩ X t ⁻¹' B) = μ {ω | τ ω ≤ t} * π B := by
  have hle : MeasurableSet {ω | τ ω ≤ t} := ℱ.le t _ (measurableSet_le_natCast h.isStoppingTime t)
  have h' := congrArg (· B) (h.map_restrict_setOf_le_eq_smul hX hπ t)
  simp only [Measure.map_apply hX.adapted.measurable hB, Measure.restrict_apply' hle,
    smul_apply, smul_eq_mul] at h'
  rwa [inter_comm] at h'

variable [IsProbabilityMeasure μ] {x : S}

/-- The probability that `τ` has not occurred by time `t` is one minus the probability that it
has. -/
private theorem measureReal_setOf_lt_eq_one_sub (hτ : IsStoppingTime ℱ τ) (t : ℕ) :
    μ.real {ω | ↑t < τ ω} = 1 - μ.real {ω | τ ω ≤ t} := by
  rw [← probReal_compl_eq_one_sub (ℱ.le t _ (measurableSet_le_natCast hτ t))]
  congr 1
  ext ω
  simp [not_le]

variable [MeasurableSingletonClass S]

/-- For a chain started at `x`, the `t`-step law dominates `μ (τ ≤ t) • π` state by state. -/
theorem one_sub_measureReal_setOf_lt_mul_le (h : IsStrongStationaryTime ℱ X π τ μ)
    (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π) (h₀ : ∀ᵐ ω ∂μ, X 0 ω = x) (t : ℕ)
    (y : S) :
    (1 - μ.real {ω | ↑t < τ ω}) * π.real {y} ≤ ((κ ^ t) x).real {y} := by
  have hXt : Measurable (X t) := hX.adapted.measurable
  -- The state at time `t` has law `(κ ^ t) x`.
  have hlaw : μ.map (X t) = (κ ^ t) x := by
    have h0 : μ.map (X 0) = Measure.dirac x := by
      rw [Measure.map_congr h₀, Measure.map_const, measure_univ, one_smul]
    simpa only [Measure.restrict_univ, zero_add, h0, Measure.dirac_bind (Kernel.measurable _)]
      using hX.map_restrict_add 0 t MeasurableSet.univ
  calc (1 - μ.real {ω | ↑t < τ ω}) * π.real {y}
      = μ.real ({ω | τ ω ≤ t} ∩ X t ⁻¹' {y}) := by
        rw [measureReal_setOf_lt_eq_one_sub h.isStoppingTime, sub_sub_cancel]
        simp only [measureReal_def, ENNReal.toReal_mul,
          h.measure_setOf_le_inter_preimage hX hπ t (measurableSet_singleton y)]
    _ ≤ μ.real (X t ⁻¹' {y}) := measureReal_mono inter_subset_right
    _ = ((κ ^ t) x).real {y} := by
        rw [← hlaw, map_measureReal_apply hXt (measurableSet_singleton y)]

/-- **Lemma 6.12 of Levin–Peres.** If `X` is a Markov chain with kernel `κ` started at `x`, `π`
is an invariant measure charging every state and `τ` is a strong stationary time for `π`, then
the separation distance of the chain from `π` is at most the probability that `τ` has not
occurred, `s_x(t) ≤ μ (τ > t)`. -/
theorem sepDist_le (h : IsStrongStationaryTime ℱ X π τ μ) (hX : IsMarkovChain ℱ X κ μ)
    (hπ : κ.Invariant π) (hpos : ∀ y, π {y} ≠ 0) (h₀ : ∀ᵐ ω ∂μ, X 0 ω = x) (t : ℕ) :
    κ.sepDist π x t ≤ μ.real {ω | ↑t < τ ω} := by
  have : Nonempty S := ⟨x⟩
  rw [measureReal_setOf_lt_eq_one_sub h.isStoppingTime]
  rcases eq_or_ne (μ {ω | τ ω ≤ t}) 0 with h0 | h0
  · -- If `τ` has almost surely not occurred, the bound is `s_x(t) ≤ 1`.
    rw [measureReal_def, h0, ENNReal.toReal_zero, sub_zero]
    exact Kernel.sepDist_le_one
  -- Otherwise, the identity at times `τ ≤ t` for the whole space shows `π univ = 1`.
  have hπ1 : π univ = 1 := by
    have h1 := h.measure_setOf_le_inter_preimage hX hπ t MeasurableSet.univ
    rw [preimage_univ, inter_univ, eq_comm] at h1
    exact (ENNReal.mul_eq_left h0 (measure_ne_top _ _)).mp h1
  have : IsProbabilityMeasure π := ⟨hπ1⟩
  rw [← measureReal_setOf_lt_eq_one_sub h.isStoppingTime]
  exact (Kernel.sepDist_le_iff_forall_one_sub_mul_le fun y ↦
    (measureReal_ne_zero_iff).mpr (hpos y)).mpr (h.one_sub_measureReal_setOf_lt_mul_le hX hπ h₀ t)

/-- **Proposition 6.11 of Levin–Peres.** If `X` is a Markov chain with kernel `κ` started at `x`,
`π` is an invariant probability measure charging every state and `τ` is a strong stationary time
for `π`, then half the total variation distance from the `t`-step law to `π` is at most
`μ (τ > t)`. -/
theorem tvDist_pow_apply_div_two_le [IsProbabilityMeasure π]
    (h : IsStrongStationaryTime ℱ X π τ μ) (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π)
    (hpos : ∀ y, π {y} ≠ 0) (h₀ : ∀ᵐ ω ∂μ, X 0 ω = x) (t : ℕ) :
    tvDist ((κ ^ t) x) π / 2 ≤ μ.real {ω | ↑t < τ ω} :=
  Kernel.tvDist_pow_apply_div_two_le_sepDist.trans (h.sepDist_le hX hπ hpos h₀ t)

end IsStrongStationaryTime

end TauCeti.Probability
