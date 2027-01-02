/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.RenyiDivergence.Limit

/-!
# The Rényi divergence of a conditional law

Conditioning a finite measure `Q` on a set `A` with `Q(A) ≠ 0` gives the probability measure
`Q[|A]`. Its Rényi divergence from `Q` is `-log (Q(A) / Q(X))` at every order `α ≥ 0`,
which is `-log Q(A)` if `Q` is a probability measure.

At the orders `α ≠ 0, 1` this is a computation of the Hellinger integral, and the values at the
orders zero and one follow from the limits of the divergence at these orders. A set that is not
measurable is replaced by a measurable hull, which changes neither `Q[|A]` nor `Q(A)`.

## Main results

* `TauCeti.renyiDiv_cond`: the divergence of a conditional law.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459, Example 1.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {Q : Measure X}

/-- The Rényi divergence of the conditional law `Q[|A]` from a finite measure `Q` is
`-log (Q(A) / Q(X))` for every order `α ≥ 0`, when `Q(A) ≠ 0`. For a probability measure `Q` it is
`-log Q(A)`. -/
theorem renyiDiv_cond [IsFiniteMeasure Q] {A : Set X} (hQA : Q A ≠ 0) {α : ℝ} (hα : 0 ≤ α) :
    renyiDiv α Q[|A] Q = ENNReal.ofReal (-Real.log (Q.real A / Q.real univ)) := by
  wlog hA : MeasurableSet A generalizing A with H
  · have h := H (A := toMeasurable Q A) (by rwa [measure_toMeasurable])
      (measurableSet_toMeasurable Q A)
    rwa [ProbabilityTheory.cond_toMeasurable_eq, measureReal_def, measure_toMeasurable,
      ← measureReal_def] at h
  have hQA' : Q A ≠ ∞ := measure_ne_top Q A
  have hQ : Q univ ≠ 0 := fun h ↦ hQA (measure_mono_null (subset_univ A) h)
  have : NeZero Q := ⟨fun h ↦ hQ (by simp [h])⟩
  have : IsProbabilityMeasure Q[|A] := ProbabilityTheory.cond_isProbabilityMeasure hQA
  have hApos : 0 < Q.real A := ENNReal.toReal_pos hQA hQA'
  have hQpos : 0 < Q.real univ := ENNReal.toReal_pos hQ (measure_ne_top Q univ)
  -- At the orders `α ≠ 0, 1` the Hellinger integral is `Q(A)^(1-α)`.
  have key {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
      renyiDiv α Q[|A] Q = ENNReal.ofReal (-Real.log (Q.real A / Q.real univ)) := by
    have hH := hellingerIntegral_cond hA hQA hα₀
    have h₀ : hellingerIntegral α Q[|A] Q ≠ 0 :=
      hH ▸ (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hQA) hQA').ne'
    have htop : hellingerIntegral α Q[|A] Q ≠ ∞ := hH ▸ ENNReal.rpow_ne_top_of_ne_zero hQA hQA'
    have hlogH : Real.log (hellingerIntegral α Q[|A] Q).toReal =
        (1 - α) * Real.log (Q.real A) := by
      rw [hH, ← ENNReal.toReal_rpow, ← measureReal_def, Real.log_rpow hApos]
    have hα' : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁
    rw [renyiDiv_eq_ofReal_log_sub_div hα₀.ne' hα₁ h₀ htop, probReal_univ, Real.log_one, hlogH,
      Real.log_div hApos.ne' hQpos.ne']
    congr 1
    field_simp
    ring
  -- The orders `0` and `1` are limits of the orders between them.
  exact Q[|A].renyiDiv_eq_of_forall_ne_one Q (f := fun _ ↦ _) tendsto_const_nhds
    tendsto_const_nhds (fun _ h₀ h₁ ↦ key h₀ h₁) hα

end TauCeti
