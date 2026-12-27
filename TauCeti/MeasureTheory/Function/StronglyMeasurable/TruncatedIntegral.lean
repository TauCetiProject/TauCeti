/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.MeasureTheory.Function.L1Space.TruncatedNorm

/-!
# Finite strong measurability from a finite truncated integral

A strongly measurable `f` with `∫ min (‖f‖, 1) dμ < ∞` vanishes outside the set where the
integrable function `min (‖f‖, 1)` is nonzero, on which `μ` is σ-finite. Hence `f` is finitely
strongly measurable, so it has simple approximants of finite-measure support dominated by `‖f‖`,
without any σ-finiteness assumption on `μ`.

## Main results

* `MeasureTheory.StronglyMeasurable.finStronglyMeasurable_of_lintegral_min_eNorm_one_lt_top`: a
  strongly measurable `f` with `∫ min (‖f‖, 1) dμ < ∞` is finitely strongly measurable.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.StronglyMeasurable

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A strongly measurable `f` with `∫ min (‖f‖, 1) dμ < ∞` is finitely strongly measurable: it
vanishes outside a set on which `μ` is σ-finite, namely where the integrable function
`min (‖f‖, 1)` is nonzero. -/
theorem finStronglyMeasurable_of_lintegral_min_eNorm_one_lt_top {E : Type*}
    [NormedAddCommGroup E] {f : X → E} (hf : StronglyMeasurable f)
    (hfin : ∫⁻ x, min ‖f x‖ₑ 1 ∂μ < ∞) : FinStronglyMeasurable f μ := by
  have hu := memLp_one_iff_integrable.mpr (hf.aestronglyMeasurable.integrable_min_norm_one hfin)
  obtain ⟨t, ht, hzero, hσ⟩ := (hu.finStronglyMeasurable_of_stronglyMeasurable
    ((continuous_norm.min continuous_const).comp_stronglyMeasurable hf)
    ENNReal.one_ne_top).exists_set_sigmaFinite
  refine hf.finStronglyMeasurable_of_set_sigmaFinite ht (fun x hx ↦ ?_) hσ
  have h0 : min ‖f x‖ 1 = 0 := hzero x hx
  rcases min_choice ‖f x‖ 1 with h | h <;> rw [h] at h0
  · exact norm_eq_zero.mp h0
  · exact absurd h0 one_ne_zero

end MeasureTheory.StronglyMeasurable
