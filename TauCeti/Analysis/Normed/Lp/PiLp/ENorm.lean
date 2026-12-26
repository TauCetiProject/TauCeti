/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Finite-product norms as extended-real sums

For a finite product and an exponent `0 < r < ∞`, the norm of `WithLp.toLp r y`, viewed in
`ℝ≥0∞`, is `(∑ i, ‖y i‖ₑ ^ r) ^ (1 / r)`. Unlike `PiLp.edist_eq_sum`, this needs no
`Fact (1 ≤ r)`, so it also covers the quasinorms with `r < 1`. Restricting a tuple to a finite
set of indices restricts the sum. These formulas let estimates on the coordinates be summed in
`ℝ≥0∞` without tracking nonnegativity.
-/

public section

open Finset
open scoped ENNReal

namespace PiLp

variable {ι : Type*} [Fintype ι] {r : ℝ≥0∞}

/-- The norm of a finite product at an exponent `0 < r < ∞`, as an extended-real sum. -/
theorem ofReal_norm_toLp_eq_sum {E : ι → Type*} [∀ i, SeminormedAddGroup (E i)]
    (hr : 0 < r.toReal) (y : ∀ i, E i) :
    ENNReal.ofReal ‖WithLp.toLp r y‖ = (∑ i, ‖y i‖ₑ ^ r.toReal) ^ (1 / r.toReal) := by
  rw [norm_eq_sum hr, ← ENNReal.ofReal_rpow_of_nonneg
    (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  refine congrArg (· ^ _) (sum_congr rfl fun i _ ↦ ?_)
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm]

/-- The norm at an exponent `0 < r < ∞` of a finite tuple restricted to a set of indices is the
extended-real sum over that set. -/
theorem ofReal_norm_toLp_indicator_eq_sum {E : Type*} [SeminormedAddGroup E]
    (hr : 0 < r.toReal) (S : Finset ι) (y : ι → E) :
    ENNReal.ofReal ‖WithLp.toLp r ((S : Set ι).indicator y)‖ =
      (∑ i ∈ S, ‖y i‖ₑ ^ r.toReal) ^ (1 / r.toReal) := by
  classical
  have h (i : ι) : ‖(S : Set ι).indicator y i‖ₑ ^ r.toReal =
      if i ∈ S then ‖y i‖ₑ ^ r.toReal else 0 := by
    by_cases hi : i ∈ S <;> simp [hi, hr]
  rw [ofReal_norm_toLp_eq_sum hr, sum_congr rfl fun i _ ↦ h i, sum_ite_mem, univ_inter]

end PiLp
