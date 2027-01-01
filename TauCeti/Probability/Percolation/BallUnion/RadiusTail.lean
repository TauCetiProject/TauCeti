/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Tail

/-!
# The tail moment of a radius law

The Poisson Boolean model with random radii is governed by the moment of order `d` of its radius law
`ν`, a measure on `ℝ`, where `d` is the dimension. This file defines the tail moment
`ε(α) = ∫_{[α, ∞)} ρ ^ d ν(dρ)`, which bounds the contribution of the balls of radius at least `α`.
It tends to `0` as `α → ∞` when the whole moment is finite, and for a finite measure `ν` it is
infinite for every `α` otherwise.

## Main definitions

* `MeasureTheory.Measure.radiusTail`: the tail moment `ε(α)`.

## Main results

* `MeasureTheory.Measure.tendsto_radiusTail_atTop`: the tail moment tends to `0` when the moment is
  finite; `MeasureTheory.Measure.tendsto_radiusTail_atTop_of_ne_top`: finiteness of the tail moment
  at some threshold is enough; `MeasureTheory.Measure.exists_mul_radiusTail_le`: when the moment is
  finite, every finite multiple of the tail moment is small at some threshold.
* `MeasureTheory.Measure.radiusTail_eq_top`: the tail moment is infinite at every threshold when the
  moment of a finite radius law is infinite.
-/

public section

open Filter Set

open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-- The **tail moment** `∫_{[α, ∞)} ρ ^ d ν(dρ)` of order `d` of a radius law `ν`. -/
noncomputable def radiusTail (ν : Measure ℝ) (d : ℕ) (α : ℝ) : ℝ≥0∞ :=
  ∫⁻ ρ in Ici α, ENNReal.ofReal ρ ^ d ∂ν

theorem radiusTail_def (ν : Measure ℝ) (d : ℕ) (α : ℝ) :
    ν.radiusTail d α = ∫⁻ ρ in Ici α, ENNReal.ofReal ρ ^ d ∂ν := (rfl)

/-- The tail moment decreases with the threshold. -/
theorem radiusTail_antitone (ν : Measure ℝ) (d : ℕ) : Antitone (ν.radiusTail d) :=
  fun _ _ h ↦ lintegral_mono_set (Ici_subset_Ici.2 h)

/-- The tail moment tends to `0` as the threshold grows, when the whole moment is finite. -/
theorem tendsto_radiusTail_atTop {ν : Measure ℝ} {d : ℕ}
    (h : ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν ≠ ∞) : Tendsto (ν.radiusTail d) atTop (𝓝 0) := by
  simp only [funext (radiusTail_def ν d)]
  exact TauCeti.tendsto_setLIntegral_Ici_atTop h

/-- The tail moment tends to `0` as the threshold grows, when it is finite at some threshold. -/
theorem tendsto_radiusTail_atTop_of_ne_top {ν : Measure ℝ} {d : ℕ} {a : ℝ}
    (h : ν.radiusTail d a ≠ ∞) : Tendsto (ν.radiusTail d) atTop (𝓝 0) := by
  refine (tendsto_radiusTail_atTop (ν := ν.restrict (Ici a)) (d := d) h).congr' ?_
  filter_upwards [eventually_ge_atTop a] with α hα
  rw [radiusTail_def, radiusTail_def, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.2 (Ici_subset_Ici.2 hα)]

/-- When the whole moment is finite, every finite multiple of the tail moment is at most a given
`δ ≠ 0` at some threshold, and so at every larger one by `radiusTail_antitone`. -/
theorem exists_mul_radiusTail_le {ν : Measure ℝ} {d : ℕ}
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν ≠ ∞) {C δ : ℝ≥0∞} (hC : C ≠ ∞) (hδ : δ ≠ 0) :
    ∃ R : ℝ, C * ν.radiusTail d R ≤ δ := by
  have ht := ENNReal.Tendsto.const_mul (tendsto_radiusTail_atTop hν) (.inr hC)
  rw [mul_zero] at ht
  exact (ht.eventually_le_const (pos_iff_ne_zero.2 hδ)).exists

/-- When a finite radius law has infinite moment, its tail moment is infinite at every threshold:
the radii below the threshold contribute a finite amount. -/
theorem radiusTail_eq_top {ν : Measure ℝ} [IsFiniteMeasure ν] {d : ℕ}
    (h : ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν = ∞) (α : ℝ) : ν.radiusTail d α = ∞ := by
  have hlt : ∫⁻ ρ in Iio α, ENNReal.ofReal ρ ^ d ∂ν < ∞ :=
    setLIntegral_lt_top_of_le_nnreal (measure_ne_top _ _) ⟨α.toNNReal ^ d, fun ρ hρ ↦ by
      rw [ENNReal.coe_pow]
      exact pow_le_pow_left (ENNReal.ofReal_le_ofReal (le_of_lt hρ)) _⟩
  rw [← lintegral_add_compl _ (measurableSet_Iio (a := α)), compl_Iio, ← radiusTail_def,
    ENNReal.add_eq_top] at h
  exact h.resolve_left hlt.ne

end MeasureTheory.Measure
