/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.ProdLp.QiuProjection.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Qiu's projection is not contractive off the diagonal

For every pair of distinct exponents `1 ≤ p, q ≤ ∞`, Qiu's two-point coordinate
projection has operator norm strictly greater than one, over either ℝ or ℂ.
This strict lower bound supplies the base of exponential growth when mixed-norm
blocks are iterated.

For finite exponents, perturb the first column of the rows `(1,1)` and `(1,0)`
by opposite amounts. The image under the projection stays fixed. Contractivity
would therefore force a local minimum of the input norm. Differentiating its
`p`th power gives `p * (2 ^ (p / q - 1) - 1) = 0`, which forces `p = q`.
If one exponent is infinite, explicit nonnegative two-row tests suffice.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, Proposition 2.3.
  The finite-exponent argument here uses a local perturbation of a fixed vector.
-/

public noncomputable section

open WithLp Set
open scoped ENNReal Topology

namespace TauCeti

variable {p q : ℝ≥0∞} {𝕜 : Type*} [RCLike 𝕜] [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private def qiuPerturbation (p q : ℝ≥0∞) (𝕜 : Type*) [RCLike 𝕜] (t : ℝ) :
    WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜)) :=
  toLp p (toLp q ((1 + t : ℝ), 1), toLp q ((1 - t : ℝ), 0))

private theorem qiuProjection_perturbation (t : ℝ) :
    qiuProjection p q 𝕜 (qiuPerturbation p q 𝕜 t) = qiuPerturbation p q 𝕜 0 := by
  simp [qiuProjection_apply, qiuPerturbation]

private theorem norm_qiuPerturbation_rpow (hp : p ≠ ∞) (hq : q ≠ ∞) {t : ℝ}
    (ht : t ∈ Ioo (-1) 1) :
    ‖qiuPerturbation p q 𝕜 t‖ ^ p.toReal =
      ((1 + t) ^ q.toReal + 1) ^ (p.toReal / q.toReal) + (1 - t) ^ p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hp
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hq
  have hplus : 0 < 1 + t := by linarith [ht.1]
  have hminus : 0 < 1 - t := by linarith [ht.2]
  rw [prod_norm_eq_add hp0, one_div, Real.rpow_inv_rpow (by positivity) hp0.ne']
  simp only [qiuPerturbation, toLp_fst, toLp_snd, prod_norm_eq_add hq0,
    RCLike.norm_ofReal, norm_one, norm_zero, Real.one_rpow, Real.zero_rpow hq0.ne',
    add_zero, abs_of_pos hplus, abs_of_pos hminus, one_div]
  rw [Real.rpow_rpow_inv hminus.le hq0.ne', ← Real.rpow_mul (by positivity)]
  congr 2
  ring

private theorem eq_of_norm_qiuProjection_le_one_of_ne_top
    (hp : p ≠ ∞) (hq : q ≠ ∞) (h : ‖qiuProjection p q 𝕜‖ ≤ 1) : p = q := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hp
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hq
  let F : ℝ → ℝ := fun t ↦
    ((1 + t) ^ q.toReal + 1) ^ (p.toReal / q.toReal) + (1 - t) ^ p.toReal
  have hmin : IsLocalMin F 0 := by
    apply IsMinOn.isLocalMin (s := Ioo (-1) 1) ?_ (Ioo_mem_nhds (by norm_num) (by norm_num))
    intro t ht
    have hnorm := (qiuProjection p q 𝕜).le_opNorm (qiuPerturbation p q 𝕜 t)
    rw [qiuProjection_perturbation] at hnorm
    have hle : ‖qiuPerturbation p q 𝕜 0‖ ≤ ‖qiuPerturbation p q 𝕜 t‖ :=
      hnorm.trans (by nlinarith [norm_nonneg (qiuPerturbation p q 𝕜 t)])
    simpa only [F, mem_ofPred_eq,
      norm_qiuPerturbation_rpow hp hq (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1),
      norm_qiuPerturbation_rpow hp hq ht] using Real.rpow_le_rpow (norm_nonneg _) hle hp0.le
  have hd : HasDerivAt F (p.toReal * (2 ^ (p.toReal / q.toReal - 1) - 1)) 0 := by
    have h₁ := (((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const
      (p := q.toReal) (Or.inl (by norm_num))).add_const 1
    have h₂ := h₁.rpow_const (p := p.toReal / q.toReal) (Or.inl (by norm_num))
    have h₃ := ((hasDerivAt_id (0 : ℝ)).const_sub 1).rpow_const
      (p := p.toReal) (Or.inl (by norm_num))
    convert h₂.add h₃ using 1
    · rfl
    · simp
      field_simp [hq0.ne']
      norm_num
      ring
  have heq : (2 : ℝ) ^ (p.toReal / q.toReal - 1) = 1 := by
    have := hmin.hasDerivAt_eq_zero hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hp0.ne')
  have he : p.toReal / q.toReal - 1 = 0 :=
    (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).1
      (by simpa using heq)
  apply (ENNReal.toReal_eq_toReal_iff' hp hq).1
  exact (div_eq_one_iff_eq hq0.ne').1 (by linarith)

private theorem one_lt_norm_qiuProjection_top_left (hq : q ≠ ∞) :
    1 < ‖qiuProjection ∞ q 𝕜‖ := by
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hq
  let x : WithLp ∞ (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜)) :=
    toLp ∞ (toLp q (1, 0), toLp q (0, 1))
  have hx : ‖x‖ = 1 := by
    simp [x, prod_norm_eq_sup, prod_norm_eq_add hq0, Real.zero_rpow hq0.ne']
  have hTx : 1 < ‖qiuProjection ∞ q 𝕜 x‖ := by
    simp only [qiuProjection_apply, x, prod_norm_eq_sup, prod_norm_eq_add hq0,
      toLp_fst, toLp_snd, add_zero, norm_div, norm_one, norm_zero,
      RCLike.norm_two, Real.one_rpow, Real.zero_rpow hq0.ne']
    apply lt_of_lt_of_le ?_ (le_max_right _ _)
    exact Real.one_lt_rpow
      (lt_add_of_pos_left 1 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _))
      (one_div_pos.mpr hq0)
  exact lt_of_lt_of_le hTx (by simpa only [hx, mul_one] using (qiuProjection ∞ q 𝕜).le_opNorm x)

private theorem one_lt_norm_qiuProjection_top_right (hp : p ≠ ∞) :
    1 < ‖qiuProjection p ∞ 𝕜‖ := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le Fact.out)) hp
  let x : WithLp p (WithLp ∞ (𝕜 × 𝕜) × WithLp ∞ (𝕜 × 𝕜)) :=
    toLp p (toLp ∞ (1, 1), toLp ∞ (0, 0))
  have hx : ‖x‖ = 1 := by
    simp [x, prod_norm_eq_sup, prod_norm_eq_add hp0, Real.zero_rpow hp0.ne']
  have hTx : 1 < ‖qiuProjection p ∞ 𝕜 x‖ := by
    simp only [qiuProjection_apply, x, prod_norm_eq_sup, prod_norm_eq_add hp0,
      toLp_fst, toLp_snd, add_zero, norm_div, norm_one, norm_zero,
      RCLike.norm_two]
    norm_num only [max_self, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1),
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.one_rpow]
    exact Real.one_lt_rpow
      (lt_add_of_pos_right 1 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _))
      (one_div_pos.mpr hp0)
  exact lt_of_lt_of_le hTx (by simpa only [hx, mul_one] using (qiuProjection p ∞ 𝕜).le_opNorm x)

/-- **Qiu's noncontractivity theorem.** On the two-row mixed space `ℓ^p_2(ℓ^q_2)`,
the coordinate projection averaging the first column has norm strictly greater than one
whenever `p ≠ q`. Both exponents can be endpoints, and the scalar field is ℝ or ℂ. -/
theorem one_lt_norm_qiuProjection (hpq : p ≠ q) : 1 < ‖qiuProjection p q 𝕜‖ := by
  by_cases hp : p = ∞
  · subst p
    exact one_lt_norm_qiuProjection_top_left (Ne.symm hpq)
  by_cases hq : q = ∞
  · subst q
    exact one_lt_norm_qiuProjection_top_right hp
  by_contra h
  exact hpq (eq_of_norm_qiuProjection_le_one_of_ne_top hp hq (le_of_not_gt h))

end TauCeti
