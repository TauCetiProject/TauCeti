/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

/-!
# The two numerical estimates in Chen's Goldbach argument

The seven tangent integrals in (24) sum to a value between `0.4924632` and `0.4924633`. In (27)
the exact correction is slightly *below* `-0.0164725`. Keeping it symbolic
until the last step still gives the required lower constant `2.6408`.
Mathlib’s `dyadic_interval` verifies the logarithms and arithmetic in the kernel.

## References

* J. R. Chen, *On the representation of a large even integer as the sum of a
  prime and the product of at most two primes*, Science in China, Chinese
  edition (1973), pp. 111–128, (24), (26) and (27). DOI: 10.1360/za1973-3-2-111.
-/

public section

open Real Finset

namespace TauCeti.SieveWeighted.Chen

/-- The logarithmic correction in Chen's equation (27). -/
noncomputable def correction : ℝ :=
  1 / 2 + 3 / 4 * log (9 / 8) - 3 / 2 * log (4 / 3) - 1 / 4 * log 2

/-- The four terms of the correction before collecting logarithms. -/
theorem correction_def :
    correction = 1 / 2 + 3 / 4 * log (9 / 8) - 3 / 2 * log (4 / 3) - 1 / 4 * log 2 := (rfl)

private theorem log_eight : log 8 = 3 * log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow, Nat.cast_ofNat]

/-- Chen's correction expressed exactly in terms of `log 2` and `log 3`. -/
theorem correction_eq : correction = 1 / 2 + 3 * log 3 - 11 / 2 * log 2 := by
  rw [correction_def, log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num),
    show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow, Nat.cast_two, log_eight, log_four_eq]
  ring

/-- The correction is strictly below the printed lower endpoint `-0.0164725`. -/
theorem correction_mem_Ioo : correction ∈ Set.Ioo (-0.016472627075371) (-0.016472627075370) := by
  rw [correction_eq]
  dyadic_interval +kernel [prec := 72]

/-- The numerical coefficient of the lower estimate for the original family is
`4 + 24 log 3 - 40 log 2`. -/
theorem lower_constant_eq :
    8 * (log 4 - 1 / 2 * log 8 + correction) = 4 + 24 * log 3 - 40 * log 2 := by
  rw [correction_eq, log_four_eq, log_eight]
  ring

/-- The lower coefficient in Lemma 9 exceeds the required `2.6408`. -/
theorem lower_constant_mem_Ioo :
    8 * (log 4 - 1 / 2 * log 8 + correction) ∈ Set.Ioo 2.6408077056368 2.6408077056369 := by
  rw [lower_constant_eq]
  dyadic_interval +kernel [prec := 68]

/-- The integral of the tangent upper bound on subinterval `i` of (24), for `0 ≤ i ≤ 6`. -/
noncomputable def envelopeTerm (i : ℕ) : ℝ :=
  let a := (16 - (i : ℝ)) / 10
  (log a + (4 + i) / (16 - (i : ℝ))) *
    log ((108 + 23 * (i : ℝ) - (i : ℝ) ^ 2) / (78 + 23 * (i : ℝ) - (i : ℝ) ^ 2)) -
    3 / a * log ((27 - (i : ℝ)) / (26 - (i : ℝ)))

/-- The closed expression for a tangent integral in (24). -/
theorem envelopeTerm_def (i : ℕ) :
    envelopeTerm i =
      let a := (16 - (i : ℝ)) / 10
      (log a + (4 + i) / (16 - (i : ℝ))) *
        log ((108 + 23 * (i : ℝ) - (i : ℝ) ^ 2) / (78 + 23 * (i : ℝ) - (i : ℝ) ^ 2)) -
        3 / a * log ((27 - (i : ℝ)) / (26 - (i : ℝ))) := (rfl)

/-- The seven terms in Lemma 8 sum to less than the required `0.49255`. -/
theorem sum_envelopeTerm_mem_Ioo :
    (∑ i ∈ range 7, envelopeTerm i) ∈ Set.Ioo 0.4924632 0.4924633 := by
  norm_num [sum_range_succ, envelopeTerm_def]
  dyadic_interval +kernel [prec := 40]

/-- Subtracting half the switched upper coefficient leaves more than `0.670954`. -/
theorem main_term_difference_envelope_gt :
    0.670954 < 8 * (log 4 - 1 / 2 * log 8 + correction) -
      (8 * ∑ i ∈ range 7, envelopeTerm i) / 2 := by
  linarith only [lower_constant_mem_Ioo.1, sum_envelopeTerm_mem_Ioo.2]

end TauCeti.SieveWeighted.Chen
