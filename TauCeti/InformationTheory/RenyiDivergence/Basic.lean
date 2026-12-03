/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.InformationTheory.Hellinger.Integral

/-!
# Rényi divergence

The Rényi divergence `renyiDiv` is defined from `hellingerIntegral`.
The lemmas `renyiDiv_eq_top_iff` and `renyiDiv_ne_top_iff` characterize when it is infinite
or finite, respectively. The computation lemmas `renyiDiv_eq_top_of_hellingerIntegral_eq_zero`
and `renyiDiv_eq_top_of_hellingerIntegral_eq_top` cover the two exceptional values of the integral,
and `renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top` gives the logarithmic formula otherwise.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459, Definition 2.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The Rényi divergence of order `α` from `P` to `Q`. For probability measures and
`0 < α` with `α ≠ 1`, this is the divergence of van Erven and Harremoës (Definition 2).
It is infinite when `hellingerIntegral α P Q` is zero or infinite, and otherwise is
`ENNReal.ofReal` of the real logarithm of that integral divided by `α - 1`. -/
noncomputable def renyiDiv (α : ℝ) (P Q : Measure X) : ℝ≥0∞ :=
  if hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞ then ∞
  else ENNReal.ofReal (Real.log (hellingerIntegral α P Q).toReal / (α - 1))

/-- The Rényi divergence is infinite exactly when the Hellinger integral is zero or infinite. -/
@[simp]
theorem renyiDiv_eq_top_iff {α : ℝ} {P Q : Measure X} :
    renyiDiv α P Q = ∞ ↔ hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞ := by
  by_cases h : hellingerIntegral α P Q = 0 ∨ hellingerIntegral α P Q = ∞
  · rw [renyiDiv, ite_eq_left h]
    exact iff_of_true rfl h
  · rw [renyiDiv, ite_eq_right h]
    exact iff_of_false ENNReal.ofReal_ne_top h

/-- The Rényi divergence is finite exactly when the Hellinger integral is nonzero and finite.
This is not a `simp` rule because `renyiDiv_eq_top_iff` already gives the same normal form
under negation. -/
theorem renyiDiv_ne_top_iff {α : ℝ} {P Q : Measure X} :
    renyiDiv α P Q ≠ ∞ ↔ hellingerIntegral α P Q ≠ 0 ∧ hellingerIntegral α P Q ≠ ∞ := by
  simpa only [ne_eq, not_or] using not_congr renyiDiv_eq_top_iff

/-- The Rényi divergence is infinite when the Hellinger integral is zero. -/
theorem renyiDiv_eq_top_of_hellingerIntegral_eq_zero {α : ℝ} {P Q : Measure X}
    (h : hellingerIntegral α P Q = 0) : renyiDiv α P Q = ∞ :=
  renyiDiv_eq_top_iff.mpr (Or.inl h)

/-- The Rényi divergence is infinite when the Hellinger integral is infinite. -/
theorem renyiDiv_eq_top_of_hellingerIntegral_eq_top {α : ℝ} {P Q : Measure X}
    (h : hellingerIntegral α P Q = ∞) : renyiDiv α P Q = ∞ :=
  renyiDiv_eq_top_iff.mpr (Or.inr h)

/-- For a nonzero finite Hellinger integral, the Rényi divergence is its real logarithm
divided by `α - 1`, converted to `ℝ≥0∞` by `ENNReal.ofReal`. -/
theorem renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top {α : ℝ} {P Q : Measure X}
    (h₀ : hellingerIntegral α P Q ≠ 0) (htop : hellingerIntegral α P Q ≠ ∞) :
    renyiDiv α P Q = ENNReal.ofReal (Real.log (hellingerIntegral α P Q).toReal / (α - 1)) := by
  rw [renyiDiv, ite_eq_right (fun h ↦ h.elim h₀ htop)]

end TauCeti
