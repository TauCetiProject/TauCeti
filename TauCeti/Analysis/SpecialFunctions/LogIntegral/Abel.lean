/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic

/-!
# Partial integration against the inverse logarithm

The integral of a main-term density divided by `log t` can be expressed using the
primitive of the unweighted density. This lets one subtract a smooth main term directly
from a partial summation formula.
-/

public section

open MeasureTheory Set

namespace TauCeti.Real

open _root_.Real (log)

/-- Integration by parts against `1 / log t`, in terms of a primitive `B` of the weighted
and a primitive `A` of the unweighted density. Only the remainder `A(t) / (t log² t)` needs to be
interval integrable, not the weighted density. -/
theorem sub_eq_div_log_sub_add_integral {A B D : ℝ → ℝ} {u x : ℝ} (hu : 1 < u) (hx : 1 < x)
    (hA : ∀ t ∈ uIcc u x, HasDerivAt A (D t) t)
    (hB : ∀ t ∈ uIcc u x, HasDerivAt B (D t / log t) t) :
    B x - B u = A x / log x - A u / log u + ∫ t in u..x, A t / (t * log t ^ 2) := by
  have hcont : ContinuousOn A (uIcc u x) :=
    fun t ht ↦ (hA t ht).continuousAt.continuousWithinAt
  have hint := intervalIntegrable_div_mul_log_sq hu hx hcont.intervalIntegrable
  have hder (t : ℝ) (ht : t ∈ uIcc u x) :
      HasDerivAt (fun t ↦ B t - A t / log t) (A t / (t * log t ^ 2)) t := by
    have ht₁ := (lt_min hu hx).trans_le ht.1
    have hmul : HasDerivAt (fun t ↦ A t / log t)
        (D t / log t - A t / (t * log t ^ 2)) t := by
      simpa only [div_eq_mul_inv, mul_inv, neg_mul, mul_neg, mul_assoc, ← sub_eq_add_neg] using
        (hA t ht).fun_mul (_root_.Real.hasDerivAt_inv_log (by linarith : t ≠ 0) ht₁.ne'
          (by linarith : t ≠ -1))
    simpa only [sub_sub_cancel] using (hB t ht).fun_sub hmul
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]

end TauCeti.Real
