/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import Mathlib.Analysis.Normed.Lp.LpEquiv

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
orders of the exponents and the exponent infinity. -/
theorem norm_toLp_ofLp_le_card_rpow_max [∀ i, SeminormedAddGroup (E i)]
    {q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (x : PiLp q E) :
    ‖WithLp.toLp p (WithLp.ofLp x)‖ ≤
      (Fintype.card ι : ℝ) ^ max (1 / p.toReal - 1 / q.toReal) 0 * ‖x‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hx : ‖x‖ = 0 := norm_eq_zero_of_forall_norm_eq_zero fun i ↦ isEmptyElim i
    have hy : ‖WithLp.toLp p (WithLp.ofLp x)‖ = 0 :=
      norm_eq_zero_of_forall_norm_eq_zero fun i ↦ isEmptyElim i
    simp [hx, hy]
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  by_cases hpq : p ≤ q
  · apply (norm_toLp_ofLp_le_card_rpow_mul_norm x
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hpq (fun i ↦ norm_nonneg _)).trans
    gcongr
    · exact PiLp.norm_nonneg' x
    · exact le_max_left _ _
  · have hqp : q ≤ p := le_of_not_ge hpq
    exact (norm_toLp_ofLp_le_of_le x
      (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hqp).trans
      (le_mul_of_one_le_left (PiLp.norm_nonneg' x)
        (Real.one_le_rpow hcard (le_max_right _ _)))

end PiLp
