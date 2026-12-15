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
products of two different seminormed groups. They give the distortion estimates used
when comparing mixed product norms.
-/

public section

open scoped ENNReal

namespace WithLp

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Increasing the exponent decreases the norm of a two-factor product. -/
theorem prod_norm_toLp_ofLp_le (hpq : p ≤ q) (x : WithLp p (E × F)) :
    ‖toLp q (ofLp x)‖ ≤ ‖x‖ := by
  by_cases hq : q = ∞
  · subst q
    simpa only [prod_norm_eq_sup, toLp_fst, toLp_snd, ofLp_fst, ofLp_snd] using
      max_le (norm_fst_le (x := x)) (norm_snd_le (x := x))
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' (ne_top_of_le_ne_top hq hpq)
  rw [prod_norm_eq_add (hp0.trans_le (ENNReal.toReal_mono hq hpq)),
    prod_norm_eq_add hp0]
  simpa [Fin.sum_univ_two] using
    Real.rpow_sum_rpow_le (s := Finset.univ) (f := ![‖x.fst‖, ‖x.snd‖])
      (by simp [Fin.forall_fin_two]) hp0 (ENNReal.toReal_mono hq hpq)

/-- Decreasing the exponent of a two-factor product costs at most the dimension factor.
The reciprocal of the infinite exponent is interpreted as zero. -/
theorem prod_norm_toLp_ofLp_le_two_rpow_mul_norm (hpq : p ≤ q)
    (x : WithLp q (E × F)) :
    ‖toLp p (ofLp x)‖ ≤ 2 ^ (1 / p.toReal - 1 / q.toReal) * ‖x‖ := by
  by_cases hp : p = ∞
  · have hq : q = ∞ := top_unique (hp ▸ hpq)
    subst p
    subst q
    simp
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  by_cases hq : q = ∞
  · subst q
    have hn : 0 ≤ ‖x‖ := norm_nonneg x
    have h := Real.Lp_le_mul_Lp_of_nonneg Finset.univ (p := p.toReal)
      (f := ![‖x.fst‖, ‖x.snd‖]) (g := fun _ : Fin 2 ↦ 1) hp0 hn
      (by simp [Fin.forall_fin_two])
      (by simpa [Fin.forall_fin_two] using And.intro (norm_fst_le (x := x)) (norm_snd_le (x := x)))
    rw [Real.Lp_const_of_nonneg _ zero_le_one hp0.ne'] at h
    simpa [prod_norm_eq_add hp0, Fin.sum_univ_two, mul_comm] using h
  have h := Real.Lp_le_card_rpow_mul_Lq_of_nonneg Finset.univ
    (f := ![‖x.fst‖, ‖x.snd‖]) (by simp [Fin.forall_fin_two]) hp0
    (ENNReal.toReal_mono hq hpq)
  simpa [prod_norm_eq_add hp0,
    prod_norm_eq_add (hp0.trans_le (ENNReal.toReal_mono hq hpq)), Fin.sum_univ_two] using h

end WithLp
