/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Dynamics.Ergodic.ConullFlow.Basic
import TauCeti.Dynamics.Ergodic.ConullFlow.Density

/-!
# Checks: translation of the line as a conull flow

* Translation on `ℝ` transports the density `1_[0, 1]` to `1_[t, t + 1]` at time `t`
  (`TauCeti.map_timeMap_translation_withDensity_indicator_Icc`).
* Translation on `ℝ` is a single orbit, so `ℝ` is its only nonempty invariant set
  (`TauCeti.eq_univ_of_forall_mapsTo_vadd_real`). The irrational numbers are conull
  (`TauCeti.volume_compl_setOf_irrational`), but no conull flow is given by translation on them
  (`TauCeti.not_exists_conullFlow_translation_irrational`). So a conull set need not carry a given
  flow.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- Translation on `ℝ` transports the density `1_[0, 1]` to `1_[t, t + 1]` at time `t`. -/
theorem map_timeMap_translation_withDensity_indicator_Icc (t : ℝ) :
    ((volume : Measure ℝ).withDensity ((Icc 0 1).indicator 1)).map
        ((ConullFlow.ofVAdd (volume : Measure ℝ)).timeMap t) =
      volume.withDensity ((Icc t (t + 1)).indicator 1) := by
  rw [ConullFlow.map_timeMap_withDensity]
  congr 1
  ext x
  simp only [Function.comp_apply, ConullFlow.timeMap_ofVAdd, vadd_eq_add, indicator_apply, mem_Icc]
  congr 1
  rw [eq_iff_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The only nonempty subset of `ℝ` invariant under all translations is `ℝ`. -/
theorem eq_univ_of_forall_mapsTo_vadd_real {s : Set ℝ} (hs : s.Nonempty)
    (hinv : ∀ t : ℝ, MapsTo (t +ᵥ ·) s s) : s = univ := by
  obtain ⟨x, hx⟩ := hs
  refine eq_univ_of_forall fun y ↦ ?_
  simpa using hinv (y - x) hx

/-- Almost every real number is irrational. -/
theorem volume_compl_setOf_irrational : volume {x : ℝ | Irrational x}ᶜ = 0 := by
  rw [show {x : ℝ | Irrational x}ᶜ = range ((↑) : ℚ → ℝ) by ext x; simp [Irrational]]
  exact (countable_range _).measure_zero _

/-- No conull flow is given by translation on the irrational numbers, although they are conull:
`√2 + (-√2) = 0` is rational. -/
theorem not_exists_conullFlow_translation_irrational :
    ¬ ∃ Φ : ConullFlow (volume : Measure ℝ), Φ.carrier = {x | Irrational x} ∧
      ∀ t : ℝ, ∀ x ∈ Φ.carrier, Φ.timeMap t x = t + x := by
  rintro ⟨Φ, hc, hΦ⟩
  have hx : √2 ∈ Φ.carrier := by
    rw [hc]
    exact irrational_sqrt_two
  have h := Φ.mapsTo_timeMap (-√2) hx
  rw [hΦ _ _ hx, neg_add_cancel, hc] at h
  exact h ⟨0, Rat.cast_zero⟩

end TauCeti
