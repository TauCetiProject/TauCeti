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
# Finite-product norms at two exponents

Changing the exponent of a finite product costs at most the cardinality raised to
the positive part of the difference of reciprocal exponents. The estimate combines
the finite cardinality comparison with the monotonicity of sequence norms. Keeping
the two orders in one statement allows repeated changes of mixed norms to retain
one-sided distortion constants.
-/

public section

open scoped ENNReal

namespace PiLp

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {E : ι → Type*}

/-- Increasing a nonzero finite-product exponent does not increase the norm.
The comparison includes exponent infinity and empty coordinate types. -/
theorem norm_toLp_ofLp_le_of_le [∀ i, SeminormedAddGroup (E i)] {q : ℝ≥0∞}
    (x : PiLp q E) (hq₀ : q ≠ 0) (hqp : q ≤ p) :
    ‖WithLp.toLp p (WithLp.ofLp x)‖ ≤ ‖x‖ := by
  have heq (r : ℝ≥0∞) (y : PiLp r fun _ : ι ↦ ℝ) :
      ‖Equiv.lpPiLp.symm y‖ = ‖y‖ := by
    rw [← equiv_lpPiLp_norm, Equiv.apply_symm_apply]
  have hnorm := lp.norm_le_norm_of_exponent_le hq₀ hqp
    (f := Equiv.lpPiLp.symm (WithLp.toLp q fun i ↦ ‖x i‖))
    (g := Equiv.lpPiLp.symm (WithLp.toLp p fun i ↦ ‖x i‖)) (fun _ ↦ le_rfl)
  rw [heq, heq] at hnorm
  exact (norm_norm (WithLp.toLp p (WithLp.ofLp x))).ge.trans
    (hnorm.trans_eq (norm_norm x))

/-- Changing the exponent of a finite product costs at most the cardinality raised to
the positive part of the difference of reciprocal exponents. This includes both
orders of the nonzero exponents, including exponents below one and infinity. -/
theorem norm_toLp_ofLp_le_card_rpow_max [∀ i, SeminormedAddGroup (E i)]
    {q : ℝ≥0∞} (x : PiLp q E) (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) :
    ‖WithLp.toLp p (WithLp.ofLp x)‖ ≤
      (Fintype.card ι : ℝ) ^ max (1 / p.toReal - 1 / q.toReal) 0 * ‖x‖ := by
  rcases le_total p q with hpq | hqp
  · rw [max_eq_left (ENNReal.one_div_toReal_sub_one_div_toReal_nonneg hp₀ hpq)]
    exact x.norm_toLp_ofLp_le_card_rpow_mul_norm hp₀ hpq (fun i ↦ norm_nonneg (x i))
  · rw [max_eq_right (sub_nonpos.mpr (sub_nonneg.mp
      (ENNReal.one_div_toReal_sub_one_div_toReal_nonneg hq₀ hqp))),
      Real.rpow_zero, one_mul]
    exact norm_toLp_ofLp_le_of_le x hq₀ hqp

/-- Decreasing a nonzero finite-product exponent costs at most the cardinality raised to
the difference of reciprocal exponents, stated for extended-real norms, provided the
coordinate norms are nonnegative. -/
theorem ofReal_norm_toLp_ofLp_le_card_rpow_mul [∀ i, Norm (E i)]
    {q : ℝ≥0∞} (x : PiLp q E) (hp₀ : p ≠ 0) (hpq : p ≤ q) (hn : ∀ i, 0 ≤ ‖x i‖) :
    ENNReal.ofReal ‖WithLp.toLp p (WithLp.ofLp x)‖ ≤
      (Fintype.card ι : ℝ≥0∞) ^ (1 / p.toReal - 1 / q.toReal) * ENNReal.ofReal ‖x‖ := by
  have h := ENNReal.ofReal_le_ofReal (x.norm_toLp_ofLp_le_card_rpow_mul_norm hp₀ hpq hn)
  rwa [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _)
      (ENNReal.one_div_toReal_sub_one_div_toReal_nonneg hp₀ hpq),
    ENNReal.ofReal_natCast] at h

end PiLp
