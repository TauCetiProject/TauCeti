/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Changing the exponent of a two-factor product

The counting-measure product norm decreases as the exponent increases. In the reverse
direction the change costs at most `2 ^ (1 / p.toReal - 1 / q.toReal)` for `p ≤ q`.
These comparisons include the infinite exponent, whose reciprocal is zero, and apply to
products of two different seminormed groups, even for positive exponents below one.
They give the distortion estimates used when comparing mixed product norms.
-/

public section

open scoped ENNReal

namespace WithLp

variable {p q : ℝ≥0∞}
  {E F : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F]

/-- Increasing the exponent decreases the norm of a two-factor product. -/
theorem prod_norm_toLp_ofLp_le (hp : p ≠ 0) (hpq : p ≤ q) (x : WithLp p (E × F)) :
    ‖toLp q (ofLp x)‖ ≤ ‖x‖ := by
  by_cases hq : q = ∞
  · subst q
    by_cases hp' : p = ∞
    · subst p
      simp
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
    simp only [prod_norm_eq_sup, prod_norm_eq_add hp0, toLp_fst, toLp_snd,
      ofLp_fst, ofLp_snd, one_div, max_le_iff]
    constructor
    · apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) hp0).mpr
      exact le_add_of_nonneg_right (by positivity)
    · apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) hp0).mpr
      exact le_add_of_nonneg_left (by positivity)
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp (ne_top_of_le_ne_top hq hpq)
  rw [prod_norm_eq_add (hp0.trans_le (ENNReal.toReal_mono hq hpq)),
    prod_norm_eq_add hp0]
  exact Real.rpow_add_rpow_le (norm_nonneg _) (norm_nonneg _) hp0 (ENNReal.toReal_mono hq hpq)

/-- Decreasing the exponent of a two-factor product costs at most the dimension factor.
The reciprocal of the infinite exponent is interpreted as zero. The statement and proof follow
the indexed-product comparison `PiLp.norm_toLp_ofLp_le_card_rpow_mul_norm`. -/
theorem prod_norm_toLp_ofLp_le_two_rpow_mul_norm (hp : p ≠ 0) (hpq : p ≤ q)
    (x : WithLp q (E × F)) :
    ‖toLp p (ofLp x)‖ ≤ 2 ^ (1 / p.toReal - 1 / q.toReal) * ‖x‖ := by
  by_cases hq : q = ∞
  · subst q
    by_cases hp' : p = ∞
    · subst p
      simp
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hp'
    have hn : 0 ≤ ‖x‖ := by
      rw [prod_norm_eq_sup]
      exact le_max_of_le_left (norm_nonneg _)
    have h := Real.Lp_le_mul_Lp_of_nonneg Finset.univ (p := p.toReal)
      (f := ![‖x.fst‖, ‖x.snd‖]) (g := fun _ : Fin 2 ↦ 1) hp0 hn
      (by simp [Fin.forall_fin_two])
      (by simp [Fin.forall_fin_two, prod_norm_eq_sup])
    rw [Real.Lp_const_of_nonneg _ zero_le_one hp0.ne'] at h
    simpa [prod_norm_eq_add hp0, Fin.sum_univ_two, mul_comm] using h
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp (ne_top_of_le_ne_top hq hpq)
  have h := Real.Lp_le_card_rpow_mul_Lq_of_nonneg Finset.univ
    (f := ![‖x.fst‖, ‖x.snd‖]) (by simp [Fin.forall_fin_two]) hp0
    (ENNReal.toReal_mono hq hpq)
  simpa [prod_norm_eq_add hp0,
    prod_norm_eq_add (hp0.trans_le (ENNReal.toReal_mono hq hpq)), Fin.sum_univ_two] using h

end WithLp
