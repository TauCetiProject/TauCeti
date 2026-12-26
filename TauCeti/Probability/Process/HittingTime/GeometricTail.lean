/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.ENat.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Geometric tails for extended-natural times

An extended-natural time is almost surely finite exactly when the real measures of its tails
tend to zero, provided the tails are null measurable and at least one has finite measure
(`MeasureTheory.Measure.ae_lt_top_iff_tendsto_measureReal_natCast_lt`).

For an extended-natural time with submultiplicative tail probabilities,
`MeasureTheory.Measure.measureReal_natCast_mul_lt_le_pow_of_submultiplicative`
bounds the tail at multiples of a fixed time by powers of the failure probability at that time.
`MeasureTheory.Measure.ae_lt_top_iff_of_submultiplicative_tail` then characterizes
almost-sure finiteness by positive probability of lying below some finite bound.
-/

public section

open Set Filter
open scoped Topology

namespace MeasureTheory.Measure

/-- If the tails of an extended-natural time are null measurable and one has finite measure,
the time is almost surely finite exactly when the real measures of the tails tend to zero. -/
theorem ae_lt_top_iff_tendsto_measureReal_natCast_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {T : Ω → ℕ∞}
    (hT : ∀ t : ℕ, NullMeasurableSet {ω | (t : ℕ∞) < T ω} μ)
    (hfin : ∃ t : ℕ, μ {ω | (t : ℕ∞) < T ω} ≠ ⊤) :
    (∀ᵐ ω ∂μ, T ω < ⊤) ↔ Tendsto (fun t : ℕ => μ.real {ω | (t : ℕ∞) < T ω}) atTop (𝓝 0) := by
  have hlim := tendsto_measure_iInter_atTop hT
    (fun _ _ h _ hω => lt_of_le_of_lt (ENat.natCast_le_natCast.mpr h) hω)
    hfin
  simp only [Function.comp_def, ← ofPred_forall, ← ENat.eq_top_iff_forall_gt] at hlim
  obtain ⟨t, ht⟩ := hfin
  have htop : μ {ω | T ω = ⊤} ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hω => (ENat.natCast_lt_top t).trans_eq (Eq.symm hω)) ht
  have hreal := (ENNReal.tendsto_toReal htop).comp hlim
  simp only [Function.comp_def, ← measureReal_def] at hreal
  simp only [ae_iff, not_lt, top_le_iff, ← measureReal_eq_zero_iff htop]
  exact ⟨fun h => h ▸ hreal, tendsto_nhds_unique hreal⟩

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {T : Ω → ℕ∞}

/-- For a time with submultiplicative tail probabilities, the probability of exceeding
`m * t` is bounded by the `m`-th power of the probability of not finishing by `t`,
provided the event of finishing by `t` is null-measurable. -/
theorem measureReal_natCast_mul_lt_le_pow_of_submultiplicative
    (htail : Submultiplicative fun n : ℕ ↦ μ.real {ω | (n : ℕ∞) < T ω})
    (m : ℕ) {t : ℕ} (ht : NullMeasurableSet {ω | T ω ≤ (t : ℕ∞)} μ) :
    μ.real {ω | ((m * t : ℕ) : ℕ∞) < T ω} ≤
      (1 - μ.real {ω | T ω ≤ (t : ℕ∞)}) ^ m := by
  have hcompl : μ.real {ω | (t : ℕ∞) < T ω} = 1 - μ.real {ω | T ω ≤ (t : ℕ∞)} := by
    simpa only [Set.compl_ofPred, not_le] using probReal_compl_eq_one_sub₀ ht
  calc
    μ.real {ω | ((m * t : ℕ) : ℕ∞) < T ω}
        ≤ (μ.real {ω | (t : ℕ∞) < T ω}) ^ m * μ.real {ω | (0 : ℕ∞) < T ω} := by
          simpa only [Nat.add_zero, Nat.cast_zero] using
            htail.apply_mul_add_le m t 0 measureReal_nonneg
    _ ≤ (μ.real {ω | (t : ℕ∞) < T ω}) ^ m :=
      mul_le_of_le_one_right (pow_nonneg measureReal_nonneg _) measureReal_le_one
    _ = _ := by rw [hcompl]

/-- A time with null-measurable finite sublevel sets and submultiplicative tail probabilities
is almost surely finite if and only if it lies below some finite bound with positive
probability. -/
theorem ae_lt_top_iff_of_submultiplicative_tail
    (htail : Submultiplicative fun n : ℕ ↦ μ.real {ω | (n : ℕ∞) < T ω})
    (hT : ∀ t : ℕ, NullMeasurableSet {ω | T ω ≤ (t : ℕ∞)} μ) :
    (∀ᵐ ω ∂μ, T ω < ⊤) ↔ ∃ t : ℕ, 0 < μ.real {ω | T ω ≤ (t : ℕ∞)} := by
  constructor
  · intro hae
    by_contra! h
    have hlarge (n : ℕ) : ∀ᵐ ω ∂μ, (n : ℕ∞) < T ω := by
      rw [ae_iff]
      simpa only [not_lt] using
        (measureReal_eq_zero_iff (by finiteness)).mp (le_antisymm (h n) measureReal_nonneg)
    obtain ⟨ω, hω, hall⟩ := (hae.and (ae_all_iff.mpr hlarge)).exists
    exact (hall (T ω).toNat).ne (ENat.natCast_toNat_eq_self.mpr hω.ne)
  · rintro ⟨t, ht⟩
    have hlim : Tendsto (fun m : ℕ ↦ (1 - μ.real {ω | T ω ≤ (t : ℕ∞)}) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr measureReal_le_one)
        (sub_lt_self _ ht)
    have hbound (m : ℕ) :
        μ.real {ω | ¬ T ω < ⊤} ≤ (1 - μ.real {ω | T ω ≤ (t : ℕ∞)}) ^ m := by
      calc
        μ.real {ω | ¬ T ω < ⊤} ≤ μ.real {ω | ((m * t : ℕ) : ℕ∞) < T ω} :=
          measureReal_mono fun ω hω ↦ (ENat.natCast_lt_top (m * t)).trans_le (le_of_not_gt hω)
        _ ≤ _ := μ.measureReal_natCast_mul_lt_le_pow_of_submultiplicative htail m (hT t)
    exact ae_iff.mpr ((measureReal_eq_zero_iff (by finiteness)).mp
      (le_antisymm (ge_of_tendsto' hlim hbound) measureReal_nonneg))

end MeasureTheory.Measure
