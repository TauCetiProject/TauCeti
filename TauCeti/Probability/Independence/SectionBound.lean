/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Independence.Integration

/-!
# Section bounds jointly with an event of the first variable

Let `X` and `Y` be independent, and let `s` be a set of pairs whose sections `{y | (x, y) ∈ s}` all
have probability at most `b` under the law of `Y`. Then `(X, Y)` lies in `s` with probability at
most `b`, and this bound holds jointly with any event of `X`: the probability that `X ∈ t` and
`(X, Y) ∈ s` is at most `b * P (X ∈ t)`. For example, if `Y` gives every window of a fixed length a
mass at most `b`, then `X + Y` falls into a given window while `X ∈ t` with probability at most
`b * P (X ∈ t)`.

## Main results

* `ProbabilityTheory.IndepFun.measureReal_preimage_inter_preimage_le`: the bound
  `P (X ∈ t, (X, Y) ∈ s) ≤ b * P (X ∈ t)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.IndepFun

/-- Let `X` and `Y` be independent. If every section of `s` at a point of `t` has probability at
most `b` under the law of `Y`, then the probability that `X ∈ t` and `(X, Y) ∈ s` is at most `b`
times the probability that `X ∈ t`. -/
theorem measureReal_preimage_inter_preimage_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α}
    {Y : Ω → β} (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {t : Set α}
    (ht : MeasurableSet t) {s : Set (α × β)} (hs : MeasurableSet s) {b : ℝ}
    (h : ∀ x ∈ t, P.real (Y ⁻¹' (Prod.mk x ⁻¹' s)) ≤ b) :
    P.real (X ⁻¹' t ∩ (fun ω ↦ (X ω, Y ω)) ⁻¹' s) ≤ b * P.real (X ⁻¹' t) := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hb : 0 ≤ b := measureReal_nonneg.trans (h x₀ hx₀)
  have hst : MeasurableSet (Prod.fst ⁻¹' t ∩ s) := (measurable_fst ht).inter hs
  have key := hXY.setLIntegral_comp_le_mul_lintegral hX hY hst (f := t.indicator 1)
    (measurable_one.indicator ht) (b := ENNReal.ofReal b) (.of_forall fun x ↦ ?_)
  · have hXt : NullMeasurableSet (X ⁻¹' t) P := hX.nullMeasurable ht
    have hind (ω : Ω) : t.indicator (1 : α → ℝ≥0∞) (X ω) = (X ⁻¹' t).indicator 1 ω :=
      (indicator_comp_right X (g := (1 : α → ℝ≥0∞))).symm
    have hXt' := hXt.mono_ac (Measure.absolutelyContinuous_of_le
      (Measure.restrict_le_self (μ := P) (s := (fun ω ↦ (X ω, Y ω)) ⁻¹' (Prod.fst ⁻¹' t ∩ s))))
    simp only [hind] at key
    rw [lintegral_indicator_one₀ hXt, lintegral_indicator_one₀ hXt',
      Measure.restrict_apply₀ hXt'] at key
    have hset : X ⁻¹' t ∩ (fun ω ↦ (X ω, Y ω)) ⁻¹' (Prod.fst ⁻¹' t ∩ s) =
        X ⁻¹' t ∩ (fun ω ↦ (X ω, Y ω)) ⁻¹' s := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, and_self_left]
    rw [hset] at key
    simpa [measureReal_def, ENNReal.toReal_mul, hb] using ENNReal.toReal_mono (by finiteness) key
  · rw [Measure.map_apply_of_aemeasurable hY (measurable_prodMk_left hst)]
    by_cases hx : x ∈ t
    · refine (ENNReal.le_ofReal_iff_toReal_le (by finiteness) hb).2
        ((measureReal_mono fun ω hω ↦ ?_).trans (h x hx))
      exact hω.2
    · have : Y ⁻¹' (Prod.mk x ⁻¹' (Prod.fst ⁻¹' t ∩ s)) = ∅ :=
        eq_empty_of_forall_notMem fun ω hω ↦ hx hω.1
      rw [this, measure_empty]
      exact bot_le

end ProbabilityTheory.IndepFun
