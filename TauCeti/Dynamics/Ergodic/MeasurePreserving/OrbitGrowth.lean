/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Probability.IdentDistrib.Basic

/-!
# Sublinear growth along an orbit

If a natural-valued function is integrable, then almost everywhere along a
measure-preserving orbit each fixed multiple of the function is eventually
bounded by the iterate number.
-/

public section

namespace MeasureTheory.MeasurePreserving

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

open Filter
open scoped ENNReal

/-- Along almost every orbit of a measure-preserving map, an integrable natural depth grows
more slowly than any positive linear function. No independence of the iterates is needed. -/
theorem ae_eventually_mul_comp_iterate_le {T : α → α} (hT : MeasurePreserving T μ μ)
    {d : α → ℕ} (hd : Measurable d) (hfin : (∫⁻ x, (d x : ℝ≥0∞) ∂μ) ≠ ∞) (L : ℕ) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, L * d (T^[n] x) ≤ n := by
  let Y : α → ℝ := fun x ↦ (L : ℝ) * d x
  have hY : Measurable Y :=
    measurable_const.mul ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hd)
  have hm : Measurable fun x ↦ (d x : ℝ≥0∞) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp hd
  have hi : Integrable Y μ := by
    simpa only [Y, ENNReal.toReal_natCast] using
      (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin).const_mul (L : ℝ)
  have hid (n : ℕ) : ProbabilityTheory.IdentDistrib (Y ∘ T^[n]) Y μ μ :=
    ((hT.iterate n).hasLaw.identDistrib ProbabilityTheory.HasLaw.id).comp hY
  filter_upwards [TauCeti.Probability.ae_eventually_le_natCast_of_identDistrib hid hi] with x hx
  filter_upwards [hx] with n hn
  simp only [Function.comp_apply, Y] at hn
  exact_mod_cast hn

end MeasureTheory.MeasurePreserving
