/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Hölder inequalities for finite `Lᵖ` spaces

Using the real-sum Hölder inequality `Real.inner_le_Lp_mul_Lq_of_nonneg` and the interpolated
exponent identities from `TauCeti.Data.ENNReal.InterpolatedExponent`, this file proves the
log-convex interpolation Hölder inequality (`TauCeti.norm_toLp_rpow_mul_rpow_le`) for finite
`PiLp` norms.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- Log-convex Hölder inequality for finite `Lᵖ` norms under the complex interpolation relation
`q⁻¹ = (1 - θ) / q₀ + θ / q₁` with `0 ≤ θ ≤ 1` and nonzero exponents `q₀, q₁`. -/
theorem norm_toLp_rpow_mul_rpow_le {q₀ q₁ q : ℝ≥0∞} (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ‖WithLp.toLp q (fun i ↦ a i ^ (1 - θ) * b i ^ θ)‖ ≤
      ‖WithLp.toLp q₀ a‖ ^ (1 - θ) * ‖WithLp.toLp q₁ b‖ ^ θ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hzero : ‖WithLp.toLp q (fun i ↦ a i ^ (1 - θ) * b i ^ θ)‖ = 0 :=
      PiLp.norm_eq_zero_of_forall_norm_eq_zero fun i ↦ (hι.elim i)
    rw [hzero]
    exact mul_nonneg (Real.rpow_nonneg (PiLp.norm_nonneg' _) _)
      (Real.rpow_nonneg (PiLp.norm_nonneg' _) _)
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ₀
  · have hq_eq : q = q₀ := by
      have h' : q⁻¹ = q₀⁻¹ := by simpa using hq
      rw [← inv_inv q, h', inv_inv]
    subst hq_eq
    simpa only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] using
      (le_rfl : ‖WithLp.toLp q a‖ ≤ ‖WithLp.toLp q a‖)
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ₁'
  · have hq_eq : q = q₁ := by
      have h' : q⁻¹ = q₁⁻¹ := by simpa using hq
      rw [← inv_inv q, h', inv_inv]
    subst hq_eq
    simpa only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul] using
      (le_rfl : ‖WithLp.toLp q b‖ ≤ ‖WithLp.toLp q b‖)
  have hθ₁ : 0 < 1 - θ := sub_pos.2 hθ₁'
  rcases eq_or_ne q ∞ with rfl | hq_top
  · obtain ⟨rfl, rfl⟩ := (eq_top_iff_of_inv_eq ⟨hθ₀, hθ₁'⟩ hq).1 rfl
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    have ha_le : a i ≤ ‖WithLp.toLp ∞ a‖ :=
      (le_abs_self (a i)).trans (by simpa using PiLp.norm_apply_le (WithLp.toLp ∞ a) i)
    have hb_le : b i ≤ ‖WithLp.toLp ∞ b‖ :=
      (le_abs_self (b i)).trans (by simpa using PiLp.norm_apply_le (WithLp.toLp ∞ b) i)
    rw [PiLp.toLp_apply, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (ha i) _)
      (Real.rpow_nonneg (hb i) _))]
    exact mul_le_mul (Real.rpow_le_rpow (ha i) ha_le h1θ)
      (Real.rpow_le_rpow (hb i) hb_le hθ.1)
      (Real.rpow_nonneg (hb i) _) (Real.rpow_nonneg (PiLp.norm_nonneg' _) _)
  have hq_ne : q ≠ 0 := ENNReal.inv_ne_top.1 <|
    inv_eq_ofReal_of_inv_eq hq₀ hq₁ hθ hq ▸ ENNReal.ofReal_ne_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq_ne hq_top
  have hinv_toReal := inv_toReal_eq_of_inv_eq hq₀ hq₁ hθ hq
  rw [PiLp.norm_eq_sum hq_pos]
  have hnorm_ab (i : ι) :
      ‖WithLp.toLp q (fun j ↦ a j ^ (1 - θ) * b j ^ θ) i‖ ^ q.toReal =
        a i ^ ((1 - θ) * q.toReal) * b i ^ (θ * q.toReal) := by
    rw [PiLp.toLp_apply, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (ha i) _)
      (Real.rpow_nonneg (hb i) _)), Real.mul_rpow (Real.rpow_nonneg (ha i) _)
      (Real.rpow_nonneg (hb i) _), ← Real.rpow_mul (ha i), ← Real.rpow_mul (hb i)]
  simp_rw [hnorm_ab]
  rcases eq_or_ne q₀ ∞ with rfl | hq₀_top <;> rcases eq_or_ne q₁ ∞ with rfl | hq₁_top
  · exact absurd ((eq_top_iff_of_inv_eq ⟨hθ₀, hθ₁'⟩ hq).2 ⟨rfl, rfl⟩) hq_top
  · have hq₁_pos : 0 < q₁.toReal := ENNReal.toReal_pos hq₁ hq₁_top
    have hq_rel : θ * q.toReal = q₁.toReal := by
      simp only [ENNReal.toReal_top, inv_zero, mul_zero, zero_add] at hinv_toReal
      calc θ * q.toReal = (θ * q₁.toReal⁻¹) * q₁.toReal * q.toReal := by
            field_simp [hq₁_pos.ne']
        _ = q.toReal⁻¹ * q₁.toReal * q.toReal := by rw [← hinv_toReal]
        _ = q₁.toReal := by field_simp [hq_pos.ne']
    have ha_le (i : ι) : a i ^ ((1 - θ) * q.toReal) ≤ ‖WithLp.toLp ∞ a‖ ^ ((1 - θ) * q.toReal) :=
      Real.rpow_le_rpow (ha i)
        ((le_abs_self (a i)).trans (by simpa using PiLp.norm_apply_le (WithLp.toLp ∞ a) i))
        (mul_nonneg h1θ hq_pos.le)
    calc (∑ i, a i ^ ((1 - θ) * q.toReal) * b i ^ (θ * q.toReal)) ^ (1 / q.toReal)
        ≤ (∑ i, ‖WithLp.toLp ∞ a‖ ^ ((1 - θ) * q.toReal) * b i ^ q₁.toReal) ^ (1 / q.toReal) := by
          refine Real.rpow_le_rpow
            (Finset.sum_nonneg fun i _ ↦
              mul_nonneg (Real.rpow_nonneg (ha i) _) (Real.rpow_nonneg (hb i) _))
            (Finset.sum_le_sum fun i _ ↦ ?_) (one_div_nonneg.2 hq_pos.le)
          rw [hq_rel]
          exact mul_le_mul_of_nonneg_right (ha_le i) (Real.rpow_nonneg (hb i) _)
      _ = ‖WithLp.toLp ∞ a‖ ^ (1 - θ) * ‖WithLp.toLp q₁ b‖ ^ θ := by
          rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (PiLp.norm_nonneg' _) _)
            (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hb i) _),
            ← Real.rpow_mul (PiLp.norm_nonneg' _),
            PiLp.norm_eq_sum hq₁_pos,
            ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
          congr 1
          · congr 1
            field_simp [hq_pos.ne']
          · have hsum_b : ∑ i, ‖WithLp.toLp q₁ b i‖ ^ q₁.toReal = ∑ i, b i ^ q₁.toReal := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [PiLp.toLp_apply, Real.norm_of_nonneg (hb i)]
            rw [hsum_b]
            congr 1
            rw [← hq_rel]
            field_simp [hθ₀.ne', hq_pos.ne']
  · have hq₀_pos : 0 < q₀.toReal := ENNReal.toReal_pos hq₀ hq₀_top
    have hq_rel : (1 - θ) * q.toReal = q₀.toReal := by
      simp only [ENNReal.toReal_top, inv_zero, mul_zero, add_zero] at hinv_toReal
      calc (1 - θ) * q.toReal = ((1 - θ) * q₀.toReal⁻¹) * q₀.toReal * q.toReal := by
            field_simp [hq₀_pos.ne']
        _ = q.toReal⁻¹ * q₀.toReal * q.toReal := by rw [← hinv_toReal]
        _ = q₀.toReal := by field_simp [hq_pos.ne']
    have hb_le (i : ι) : b i ^ (θ * q.toReal) ≤ ‖WithLp.toLp ∞ b‖ ^ (θ * q.toReal) :=
      Real.rpow_le_rpow (hb i)
        ((le_abs_self (b i)).trans (by simpa using PiLp.norm_apply_le (WithLp.toLp ∞ b) i))
        (mul_nonneg hθ₀.le hq_pos.le)
    calc (∑ i, a i ^ ((1 - θ) * q.toReal) * b i ^ (θ * q.toReal)) ^ (1 / q.toReal)
        ≤ (∑ i, a i ^ q₀.toReal * ‖WithLp.toLp ∞ b‖ ^ (θ * q.toReal)) ^ (1 / q.toReal) := by
          refine Real.rpow_le_rpow
            (Finset.sum_nonneg fun i _ ↦
              mul_nonneg (Real.rpow_nonneg (ha i) _) (Real.rpow_nonneg (hb i) _))
            (Finset.sum_le_sum fun i _ ↦ ?_) (one_div_nonneg.2 hq_pos.le)
          rw [hq_rel]
          exact mul_le_mul_of_nonneg_left (hb_le i) (Real.rpow_nonneg (ha i) _)
      _ = ‖WithLp.toLp q₀ a‖ ^ (1 - θ) * ‖WithLp.toLp ∞ b‖ ^ θ := by
          rw [← Finset.sum_mul,
            Real.mul_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _)
            (Real.rpow_nonneg (PiLp.norm_nonneg' _) _),
            PiLp.norm_eq_sum hq₀_pos,
            ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (PiLp.norm_nonneg' _)]
          congr 1
          · have hsum_a : ∑ i, ‖WithLp.toLp q₀ a i‖ ^ q₀.toReal = ∑ i, a i ^ q₀.toReal := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [PiLp.toLp_apply, Real.norm_of_nonneg (ha i)]
            rw [hsum_a]
            congr 1
            rw [← hq_rel]
            field_simp [hθ₁.ne', hq_pos.ne']
          · congr 1
            field_simp [hq_pos.ne']
  · have hq₀_pos : 0 < q₀.toReal := ENNReal.toReal_pos hq₀ hq₀_top
    have hq₁_pos : 0 < q₁.toReal := ENNReal.toReal_pos hq₁ hq₁_top
    set p' := q₀.toReal / ((1 - θ) * q.toReal)
    set r' := q₁.toReal / (θ * q.toReal)
    have hp'_pos : 0 < p' := div_pos hq₀_pos (mul_pos hθ₁ hq_pos)
    have hr'_pos : 0 < r' := div_pos hq₁_pos (mul_pos hθ₀ hq_pos)
    have hsum1 := one_sub_mul_toReal_mul_inv_add_mul_eq_one_of_inv_eq hq₀ hq₁ hq_top hθ hq
    have hconj : Real.HolderConjugate p' r' :=
      { inv_add_inv_eq_inv := by
          rw [inv_one]
          simp only [p', r', inv_div]
          calc ((1 - θ) * q.toReal) / q₀.toReal + (θ * q.toReal) / q₁.toReal
              = (1 - θ) * (q.toReal * (q₀⁻¹).toReal) + θ * (q.toReal * (q₁⁻¹).toReal) := by
                simp only [ENNReal.toReal_inv, div_eq_mul_inv]; ring
            _ = 1 := hsum1
        left_pos := hp'_pos
        right_pos := hr'_pos }
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
      (f := fun i ↦ a i ^ ((1 - θ) * q.toReal)) (g := fun i ↦ b i ^ (θ * q.toReal))
      hconj (fun i _ ↦ Real.rpow_nonneg (ha i) _) (fun i _ ↦ Real.rpow_nonneg (hb i) _)
    have hf_pow (i : ι) : (a i ^ ((1 - θ) * q.toReal)) ^ p' = a i ^ q₀.toReal := by
      rw [← Real.rpow_mul (ha i)]
      congr 1
      simp only [p']
      field_simp [hθ₁.ne', hq_pos.ne']
    have hg_pow (i : ι) : (b i ^ (θ * q.toReal)) ^ r' = b i ^ q₁.toReal := by
      rw [← Real.rpow_mul (hb i)]
      congr 1
      simp only [r']
      field_simp [hθ₀.ne', hq_pos.ne']
    simp_rw [hf_pow, hg_pow] at hholder
    calc (∑ i, a i ^ ((1 - θ) * q.toReal) * b i ^ (θ * q.toReal)) ^ (1 / q.toReal)
        ≤ ((∑ i, a i ^ q₀.toReal) ^ (1 / p') * (∑ i, b i ^ q₁.toReal) ^ (1 / r')) ^
            (1 / q.toReal) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun i _ ↦
              mul_nonneg (Real.rpow_nonneg (ha i) _) (Real.rpow_nonneg (hb i) _))
            hholder (one_div_nonneg.2 hq_pos.le)
      _ = ‖WithLp.toLp q₀ a‖ ^ (1 - θ) * ‖WithLp.toLp q₁ b‖ ^ θ := by
          rw [Real.mul_rpow
            (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _) _)
            (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hb i) _) _),
            PiLp.norm_eq_sum hq₀_pos, PiLp.norm_eq_sum hq₁_pos,
            ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _),
            ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hb i) _)]
          congr 1
          · have hsum_a : ∑ i, ‖WithLp.toLp q₀ a i‖ ^ q₀.toReal = ∑ i, a i ^ q₀.toReal := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [PiLp.toLp_apply, Real.norm_of_nonneg (ha i)]
            rw [hsum_a]
            congr 1
            simp only [p']
            field_simp [hq₀_pos.ne', hq_pos.ne']
          · have hsum_b : ∑ i, ‖WithLp.toLp q₁ b i‖ ^ q₁.toReal = ∑ i, b i ^ q₁.toReal := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [PiLp.toLp_apply, Real.norm_of_nonneg (hb i)]
            rw [hsum_b]
            congr 1
            simp only [r']
            field_simp [hq₁_pos.ne', hq_pos.ne']

end TauCeti
