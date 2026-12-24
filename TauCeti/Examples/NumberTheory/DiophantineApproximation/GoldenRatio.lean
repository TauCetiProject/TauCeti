/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.SpecificLimits.Fibonacci
import TauCeti.Analysis.Real.Sqrt.DecimalBounds
import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.GoldenRatio

/-!
# The golden ratio and Hurwitz's bound

For a convergent `pₖ / qₖ` of `φ`, write `qₖ |qₖ φ - pₖ|` for its scaled error.
The first six scaled errors exceed `0.38`. At `8/5` and `13/8` they round to
`0.4508` and `0.4458`, on opposite sides of the limit `1 / √5`
(`TauCeti.tendsto_den_convergent_goldenRatio_mul_abs`). The interval at `8/5` gives
`5 |5φ - 8| < 1/2`. The decimal checks use `TauCeti.sqrt_five_gt_d7` and
`TauCeti.sqrt_five_lt_d6`. The comparisons with the limit follow from
`Real.inv_sqrt_five_lt_convDen_mul_abs_convErr_goldenRatio_iff` at index four and
`Real.convDen_mul_abs_convErr_goldenRatio_lt_inv_sqrt_five_iff` at index five.

The continued fraction of `φ` has initial term `1` and all partial denominators equal to `1`
(`TauCeti.floor_goldenRatio`, `TauCeti.partDens_of_goldenRatio`). Its convergents are ratios
of consecutive Fibonacci numbers (`TauCeti.convergent_goldenRatio`), whose limit is `φ`
by Mathlib's `tendsto_fib_succ_div_fib_atTop`. The first two signed errors illustrate
`Real.convErr_goldenRatio`.

Since all its partial quotients equal `1`, the golden ratio is badly approximable, with
`q |q φ - round (q φ)| > 1 / 3` for every `q ≥ 1`
(`Irrational.one_div_add_two_lt_mul_abs_mul_sub_round`).

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, §§11.8–11.9,
  for Hurwitz's bound and the sharpness of `√5`.
-/

open Real Filter Topology
open scoped goldenRatio

namespace TauCeti.Examples.GoldenRatio

example : Tendsto (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) / Nat.fib n) atTop (𝓝 φ) :=
  tendsto_fib_succ_div_fib_atTop

/-- The signed error at `1/1` in terms of the conjugate `ψ`. -/
example : convErr φ 0 = φ - 1 ∧ convErr φ 0 = -ψ := by
  rw [convErr_goldenRatio]
  simp [← one_sub_goldenConj]

/-- The signed error at `2/1` is the negative of the square of `ψ`. -/
example : convErr φ 1 = φ - 2 ∧ convErr φ 1 = -ψ ^ 2 := by
  rw [convErr_goldenRatio, one_add_one_eq_two, goldenConj_sq]
  exact ⟨by linarith [goldenRatio_add_goldenConj], rfl⟩

example : convDen φ 4 = 5 ∧ convNum φ 4 = 8 := by
  rw [convDen_goldenRatio, convNum_goldenRatio]
  decide

example : 0.4472 < 1 / √5 ∧ 1 / √5 < 0.44725 := by
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith [sqrt_five_gt_d7, sqrt_five_lt_d6]

/-- The first six scaled errors, rounded to the nearest thousandth. -/
example (k : Fin 6) :
    0.38 < (convDen φ k : ℝ) * |convErr φ k| ∧
      |(convDen φ k : ℝ) * |convErr φ k| - ![0.618, 0.382, 0.472, 0.438, 0.451, 0.446] k| <
        0.0005 := by
  rw [abs_convErr]
  simp only [convErr_def, convDen_goldenRatio, convNum_goldenRatio]
  fin_cases k <;>
    norm_num only [goldenRatio, abs_lt, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
    and_intros <;> linarith [sqrt_five_gt_d7, sqrt_five_lt_d6]

/-- At `8/5`, the scaled error rounds to `0.4508`, so it is strictly below `1/2`. -/
example : 5 * |5 * φ - 8| ∈ Set.Ioo 0.4508 0.45085 ∧ 5 * |5 * φ - 8| < 1 / 2 := by
  have h : 5 * |5 * φ - 8| ∈ Set.Ioo 0.4508 0.45085 := by
    rw [Set.mem_Ioo, goldenRatio, abs_of_pos (by linarith [sqrt_five_gt_d7])]
    constructor <;> linarith [sqrt_five_gt_d7, sqrt_five_lt_d6]
  exact ⟨h, h.2.trans (by norm_num)⟩

/-- At `13/8`, the scaled error for the golden ratio rounds to `0.4458`. -/
example : 8 * |8 * φ - 13| ∈ Set.Ioo 0.4458 0.44585 := by
  rw [Set.mem_Ioo, goldenRatio, abs_of_neg (by linarith [sqrt_five_lt_d6])]
  constructor <;> linarith [sqrt_five_gt_d7, sqrt_five_lt_d6]

/-- The scaled errors at `8/5` and `13/8` lie on opposite sides of the limit. -/
example : 1 / √5 < 5 * |5 * φ - 8| ∧ 8 * |8 * φ - 13| < 1 / √5 := by
  have h₄ := (inv_sqrt_five_lt_convDen_mul_abs_convErr_goldenRatio_iff 4).2 (by decide)
  have h₅ := (convDen_mul_abs_convErr_goldenRatio_lt_inv_sqrt_five_iff 5).2 (by decide)
  norm_num only [convErr_def, convDen_goldenRatio, convNum_goldenRatio] at h₄ h₅
  exact ⟨h₄, h₅⟩

/-- All partial quotients of `φ` equal `1`, so `q |q φ - round (q φ)| > 1 / 3` for `q ≥ 1`. -/
example {q : ℕ} (hq : 0 < q) : 1 / 3 < q * |q * φ - round (q * φ)| := by
  have := goldenRatio_irrational.one_div_add_two_lt_mul_abs_mul_sub_round (K := 1)
    (fun k ↦ (partQuot_goldenRatio k).le) hq
  norm_num at this ⊢
  exact this

/-- The golden ratio is badly approximable because its partial quotients are bounded. -/
example : BadlyApproximable φ :=
  goldenRatio_irrational.badlyApproximable_iff_exists_partQuot_le.mpr
    ⟨1, fun k ↦ (partQuot_goldenRatio k).le⟩

end TauCeti.Examples.GoldenRatio
