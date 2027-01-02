/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# An integrable function is determined by its primitive

Two integrable functions on a closed interval whose primitives from a common base point of the
interval agree there are equal almost everywhere on the interval.

## Main results

* `TauCeti.intervalIntegral.ae_eq_of_forall_integral_eq`: the uniqueness of the integrand.
-/

public section

open MeasureTheory Set

namespace TauCeti.intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E}
  {a b c : ℝ}

/-- **The integrand is determined by the primitive.** If `f` and `g` are integrable on `[a, b]`
and `∫_c^t f = ∫_c^t g` for all `t` in `[a, b]`, where `c` is a point of `[a, b]`, then `f = g`
almost everywhere on `[a, b]`. -/
theorem ae_eq_of_forall_integral_eq (hc : c ∈ Icc a b) (hf : IntegrableOn f (Icc a b))
    (hg : IntegrableOn g (Icc a b)) (h : ∀ t ∈ Icc a b, ∫ s in c..t, f s = ∫ s in c..t, g s) :
    f =ᵐ[volume.restrict (Icc a b)] g := by
  have hab : a ≤ b := hc.1.trans hc.2
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hint {q : ℝ → E} (hq : IntegrableOn q (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
      ∫ s in c..t, q s = (∫ s in c..a, q s) + ∫ s in a..t, q s :=
    (_root_.intervalIntegral.integral_add_adjacent_intervals
      (hq.mono_set (uIcc_subset_Icc hc ha)).intervalIntegrable
      (hq.mono_set (uIcc_subset_Icc ha ht)).intervalIntegrable).symm
  -- Both functions are the derivative of `t ↦ ∫_c^t f` almost everywhere.
  have hf' := ae_hasDerivAt_of_forall_eq_add_integral hab (fun t ↦ ∫ s in c..t, f s)
    (hf.mono_set (uIcc_subset_Icc ha ⟨hab, le_rfl⟩)).intervalIntegrable fun t ht ↦ hint hf ht
  have hg' := ae_hasDerivAt_of_forall_eq_add_integral hab (fun t ↦ ∫ s in c..t, f s)
    (hg.mono_set (uIcc_subset_Icc ha ⟨hab, le_rfl⟩)).intervalIntegrable fun t ht ↦ by
      rw [h t ht, h a ha, hint hg ht]
  filter_upwards [hf', hg'] with t h1 h2 using h1.unique h2

end TauCeti.intervalIntegral
