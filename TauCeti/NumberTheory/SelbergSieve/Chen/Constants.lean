/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The two numerical estimates in Chen's Goldbach argument

The seven tangent integrals in (24) contribute less than `0.492464`. In (27)
the exact correction is slightly *below* `-0.0164725`. Keeping it symbolic
until the last step still gives the required lower constant `2.6408`.

## References

* J. R. Chen, *On the representation of a large even integer as the sum of a
  prime and the product of at most two primes*, Science in China, Chinese
  edition (1973), pp. 111–128, (24), (26) and (27). DOI: 10.1360/za1973-3-2-111.
-/

public section

open Real Finset

namespace TauCeti.SieveWeighted.Chen

/-- The logarithmic correction in Chen's equation (27). -/
@[expose] noncomputable def correction : ℝ :=
  1 / 2 + 3 / 4 * log (9 / 8) - 3 / 2 * log (4 / 3) - 1 / 4 * log 2

theorem correction_eq : correction = 1 / 2 + 3 * log 3 - 11 / 2 * log 2 := by
  unfold correction
  rw [log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num),
    show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
    log_pow, log_pow, log_four_eq]
  push_cast
  ring

/-- In particular, the decimal `-0.0164725` cannot serve as a lower bound. -/
theorem correction_mem_Ioo : correction ∈ Set.Ioo (-0.01647263) (-0.01647262) := by
  rw [correction_eq]
  constructor <;>
    linarith only [log_two_gt_d9, log_two_lt_d9, log_three_gt_d9, log_three_lt_d9]

/-- Collect the logarithms before rounding in the original-family lower estimate. -/
theorem lower_constant_eq :
    8 * (log 4 - 1 / 2 * log 8 + correction) = 4 + 24 * log 3 - 40 * log 2 := by
  rw [correction_eq, log_four_eq, show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow, Nat.cast_ofNat]
  ring

/-- The lower constant in Chen's Lemma 9, with room to spare. -/
theorem lower_constant_gt :
    2.6408076 < 8 * (log 4 - 1 / 2 * log 8 + correction) := by
  rw [lower_constant_eq]
  linarith only [log_three_gt_d9, log_two_lt_d9]

/-- The contribution of subinterval `i` to the upper estimate (24). -/
@[expose] noncomputable def envelopeTerm (i : ℕ) : ℝ :=
  let a := (16 - (i : ℝ)) / 10
  (log a + (4 + i) / (16 - (i : ℝ))) *
    log ((108 + 23 * (i : ℝ) - (i : ℝ) ^ 2) / (78 + 23 * (i : ℝ) - (i : ℝ) ^ 2)) -
    3 / a * log ((27 - (i : ℝ)) / (26 - (i : ℝ)))

private noncomputable def upper (x : ℝ) : ℝ :=
  let t := (x - 1) / (x + 1)
  2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / (1 - t ^ 2))

private noncomputable def lower (x : ℝ) : ℝ :=
  let t := (x - 1) / (x + 1)
  2 * (t + t ^ 3 / 3)

private theorem log_bounds {x : ℝ} (hx : 1 ≤ x) : lower x ≤ log x ∧ log x ≤ upper x := by
  let t := (x - 1) / (x + 1)
  have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht' : t < 1 := by unfold t; rw [div_lt_one (by linarith)]; linarith
  have he : (1 + t) / (1 - t) = x := by
    unfold t
    field_simp
    ring
  have hl := sum_range_le_log_div ht ht' 2
  have hu := log_div_le_sum_range_add ht ht' 5
  rw [he] at hl hu
  norm_num [sum_range_succ] at hl hu
  unfold lower upper
  dsimp only
  rw [← show t = (x - 1) / (x + 1) from rfl]
  constructor <;> linarith only [hl, hu]

private theorem bound_term {a b c d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 0 ≤ d) :
    (log a + d) * log b - 3 / a * log c ≤
      (upper a + d) * upper b - 3 / a * lower c := by
  have h := (log_bounds ha).2
  exact sub_le_sub (mul_le_mul (add_le_add_left h d) (log_bounds hb).2 (log_nonneg hb)
    (add_nonneg ((log_nonneg ha).trans h) hd))
    (mul_le_mul_of_nonneg_left (log_bounds hc).1 (by positivity))

private noncomputable def bound (i : ℕ) : ℝ :=
  let a := (16 - (i : ℝ)) / 10
  (upper a + (4 + i) / (16 - (i : ℝ))) *
    upper ((108 + 23 * (i : ℝ) - (i : ℝ) ^ 2) / (78 + 23 * (i : ℝ) - (i : ℝ) ^ 2)) -
    3 / a * lower ((27 - (i : ℝ)) / (26 - (i : ℝ)))

private theorem envelopeTerm_le_bound {i : ℕ} (hi : i ≤ 6) : envelopeTerm i ≤ bound i := by
  have hi' : (i : ℝ) ≤ 6 := by exact_mod_cast hi
  have hp : 0 < 78 + 23 * (i : ℝ) - (i : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
  apply bound_term
  · linarith
  · rw [one_le_div hp]
    linarith
  · rw [one_le_div (by linarith)]
    linarith
  · exact div_nonneg (by positivity) (by linarith)

/-- The sum of the seven terms in Chen's Lemma 8. The original target is `0.49255`. -/
theorem sum_envelopeTerm_lt : ∑ i ∈ range 7, envelopeTerm i < 0.492464 := by
  refine lt_of_le_of_lt (sum_le_sum (g := bound)
    fun i hi ↦ envelopeTerm_le_bound (Nat.le_of_lt_succ (mem_range.mp hi))) ?_
  norm_num [sum_range_succ, bound, upper, lower]

/-- After subtracting half the switched contribution, a margin greater than
`0.00095` over the final coefficient `0.67` remains in the main terms. -/
theorem main_term_margin :
    0.67095 < 8 * (log 4 - 1 / 2 * log 8 + correction) -
      (8 * ∑ i ∈ range 7, envelopeTerm i) / 2 := by
  linarith only [lower_constant_gt, sum_envelopeTerm_lt]

end TauCeti.SieveWeighted.Chen
