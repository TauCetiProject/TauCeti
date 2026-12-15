/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Data.ENNReal.Inv

/-!
# Changing the exponent of a finite sequence norm

The identity between two finite sequence norms costs at most the cardinality to the
positive part of the difference of the reciprocal exponents. This combines monotonicity
of sequence norms with the cardinality estimate for decreasing the exponent. The
reciprocal of infinity is zero, and empty families are included.
-/

public section

open scoped ENNReal

namespace PiLp

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  {p q : ℝ≥0∞}

/-- Changing the exponent from `q` to `p` costs at most the cardinality to the positive
part of `1 / p - 1 / q`. Both exponents are nonzero and may be infinite. -/
theorem norm_toLp_ofLp_le_card_rpow_max_mul_norm (x : PiLp q E)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    ‖WithLp.toLp p (WithLp.ofLp x)‖ ≤
      (Fintype.card ι : ℝ) ^ max (1 / p.toReal - 1 / q.toReal) 0 * ‖x‖ := by
  rcases le_total p q with hpq | hqp
  · rw [max_eq_left (ENNReal.one_div_toReal_sub_one_div_toReal_nonneg hp hpq)]
    exact x.norm_toLp_ofLp_le_card_rpow_mul_norm hp hpq (fun i ↦ norm_nonneg (x i))
  · rw [max_eq_right (sub_nonpos.mpr (sub_nonneg.mp
      (ENNReal.one_div_toReal_sub_one_div_toReal_nonneg hq hqp))),
      Real.rpow_zero, one_mul]
    let f : lp E q := Equiv.lpPiLp.symm x
    let g : lp E p := Equiv.lpPiLp.symm (WithLp.toLp p (WithLp.ofLp x))
    have h := lp.norm_le_norm_of_exponent_le hq hqp (f := f) (g := g) (fun _ ↦ le_rfl)
    simpa only [← equiv_lpPiLp_norm, f, g, Equiv.apply_symm_apply] using h

end PiLp
