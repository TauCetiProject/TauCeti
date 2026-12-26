/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Hadamard.Riesz
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# A unit increment of the Riesz zero series

To recover a sharp prime sum, the increment of the first Riesz sum must be multiplied
by the cutoff `x`. Estimating each value separately would lose that factor. Instead split
the zeros at radius `x²` and use a different estimate on each side.

* Below the cutoff the mean value bound leaves a single reciprocal norm. For zeros near
  zero and one we retain the original absolutely summable coefficient.
* Above the cutoff the original coefficients decay quadratically. Since `x ≤ √‖ρ‖`,
  the extra factor of `x` still leaves a summable power `‖ρ‖ ^ (-3/2)`.

A reciprocal sum bounded by a logarithmic square at height `x²` costs only a logarithmic
square at `x`. The argument applies to any entire function of order at most one.
-/

public section

open Complex Filter Set

namespace TauCeti

-- Up to height x², a unit increment cancels one inverse power of the zero.
private theorem norm_riesz_cpow_step_le {x σ : ℝ} (hx : 2 ≤ x) {z : ℂ}
    (hz : z.re ≤ 1) (hσ : z.re ≤ σ) :
    x * ‖((x + 1 : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖ ≤ ‖z‖ * x ^ σ := by
  have hx₀ := two_pos.trans_le hx
  have h := norm_ofReal_add_one_cpow_neg_sub_le (w := -z)
    (by rw [neg_re]; exact neg_le_neg hz) hx₀
  rw [neg_neg, norm_neg, neg_re, neg_neg, Real.rpow_sub_one hx₀.ne'] at h
  rw [ofReal_add, ofReal_one]
  calc
    _ ≤ x * (‖z‖ * (x ^ z.re / x)) := mul_le_mul_of_nonneg_left h hx₀.le
    _ = ‖z‖ * x ^ z.re := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_lt_two.le.trans hx) hσ) (norm_nonneg _)

-- Beyond x², use the two values separately so that neither inverse power is lost.
private theorem norm_riesz_cpow_step_le_three {x σ : ℝ} (hx : 2 ≤ x) {z : ℂ}
    (hz : z.re ≤ 1) (hσ : z.re ≤ σ) :
    ‖((x + 1 : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖ ≤ 3 * x ^ σ := by
  have hx₀ := two_pos.trans_le hx
  have hx₁ := one_lt_two.le.trans hx
  have hxσ := Real.rpow_le_rpow_of_exponent_le hx₁ hσ
  refine (norm_sub_le ..).trans ?_
  rw [norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < x + 1),
    norm_cpow_eq_rpow_re_of_pos hx₀]
  have hr : ((x + 1) / x) ^ z.re ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le ((le_div_iff₀ hx₀).mpr (by linarith)) hz).trans
      (by rw [Real.rpow_one, div_le_iff₀ hx₀]; linarith)
  have he : (x + 1) ^ z.re ≤ 2 * x ^ z.re := by
    rw [Real.div_rpow (by positivity) hx₀.le] at hr
    exact (div_le_iff₀ (by positivity)).mp hr
  linarith

private theorem riesz_coeff_mul_norm_le (m : ℕ) {z : ℂ} (hz : 2 ≤ ‖z‖) :
    ‖(m : ℂ) / (z * (1 - z))‖ * ‖z‖ ≤ 2 * (m * min 1 ‖z‖⁻¹) := by
  have hz₀ := two_pos.trans_le hz
  have hs : ‖z‖ ≤ 2 * ‖1 - z‖ := by
    have h := norm_sub_norm_le z 1
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hs₀ : 0 < ‖1 - z‖ := by linarith
  rw [norm_div, norm_natCast, norm_mul, min_eq_right (inv_le_one_of_one_le₀
    (one_lt_two.le.trans hz))]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)]

private theorem riesz_coeff_mul_height_le (m : ℕ) {z : ℂ} {x : ℝ}
    (hx : 2 ≤ x) (hz : x ^ 2 ≤ ‖z‖) :
    ‖(m : ℂ) / (z * (1 - z))‖ * x ≤ 2 * (m * ‖z‖ ^ (-(3 / 2 : ℝ))) := by
  have hr : 2 ≤ ‖z‖ := by nlinarith
  have hr₀ := two_pos.trans_le hr
  have hroot := (Real.le_sqrt (two_pos.trans_le hx).le hr₀.le).mpr hz
  have he : ‖z‖ ^ (-(3 / 2 : ℝ)) * ‖z‖ = (√‖z‖)⁻¹ := by
    rw [← Real.rpow_add_one hr₀.ne', Real.sqrt_eq_rpow, ← Real.rpow_neg hr₀.le]
    norm_num
  refine (mul_le_mul_iff_left₀ hr₀).mp ?_
  rw [mul_right_comm, mul_assoc (2 : ℝ), mul_assoc (m : ℝ), he]
  have h := riesz_coeff_mul_norm_le m hr
  rw [min_eq_right (inv_le_one_of_one_le₀ (one_lt_two.le.trans hr))] at h
  have hx₀ := two_pos.trans_le hx
  have ht : ‖z‖⁻¹ * x ≤ (√‖z‖)⁻¹ := by
    rw [inv_mul_eq_div, ← one_div, div_le_div_iff₀ hr₀ (by positivity), one_mul]
    exact (mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hr₀.le)
  refine (mul_le_mul_of_nonneg_right h hx₀.le).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) (by norm_num)

private theorem norm_riesz_term_step_le (m : ℕ) {x σ : ℝ} (hx : 2 ≤ x) {z : ℂ}
    (hz : z.re ≤ 1) (hσ : z.re ≤ σ) :
    let a := (m : ℂ) / (z * (1 - z))
    x * ‖a * ((x + 1 : ℝ) : ℂ) ^ z - a * (x : ℂ) ^ z‖ ≤
      (2 * ‖a‖ + 6 * (m * ‖z‖ ^ (-(3 / 2 : ℝ))) +
        2 * (if ‖z‖ ≤ x ^ 2 then m * min 1 ‖z‖⁻¹ else 0)) * x ^ σ := by
  intro a
  have hx₀ := two_pos.trans_le hx
  rw [← mul_sub, norm_mul, mul_left_comm]
  by_cases hzx : ‖z‖ ≤ x ^ 2
  · rw [ite_eq_left hzx]
    have h : ‖a‖ * ‖z‖ ≤ 2 * ‖a‖ + 2 * (m * min 1 ‖z‖⁻¹) := by
      by_cases h₂ : 2 ≤ ‖z‖
      · exact (riesz_coeff_mul_norm_le m h₂).trans (le_add_of_nonneg_left (by positivity))
      · exact (mul_le_mul_of_nonneg_left (le_of_not_ge h₂) (norm_nonneg a)).trans
          (by rw [mul_comm ‖a‖]; exact le_add_of_nonneg_right (by positivity))
    refine (mul_le_mul_of_nonneg_left (norm_riesz_cpow_step_le hx hz hσ) (norm_nonneg a)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (h.trans ?_) (by positivity)
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  · rw [ite_eq_right hzx, mul_zero, add_zero]
    have ht := riesz_coeff_mul_height_le m hx (le_of_not_ge hzx)
    calc
      _ ≤ ‖a‖ * (x * (3 * x ^ σ)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_riesz_cpow_step_le_three hx hz hσ) hx₀.le) (norm_nonneg a)
      _ = 3 * (‖a‖ * x) * x ^ σ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        change ‖a‖ * x ≤ _ at ht
        linarith [norm_nonneg a]

variable {f : ℂ → ℂ}

private theorem summable_riesz_step_bound (ho : OrderLE f 1) (hf : Differentiable ℂ f) :
    Summable (fun ρ : (MeromorphicOn.divisor f univ).support ↦
      2 * ‖((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ))‖ +
      6 * ((MeromorphicOn.divisor f univ ρ).toNat * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)))) := by
  have hA := ho.summable_norm_divisor_div_mul_one_sub hf (by norm_num)
  have hB := ho.summable_divisor_mul_norm_rpow hf (by norm_num : (1 : ℝ) < 3 / 2)
  refine (hA.mul_left 2).add ((hB.mul_left 6).congr fun ρ ↦ ?_)
  have ha : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
  have hρ : 0 ≤ MeromorphicOn.divisor f univ ρ :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha ρ
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hρ]

private theorem sum_capped_riesz_le {x B : ℝ} (hf : Differentiable ℂ f)
    (hB : ∀ S : Finset ℂ, (∀ z ∈ S, f z = 0 ∧ ‖z‖ ≤ x ^ 2) →
      ∑ z ∈ S, (MeromorphicOn.divisor f univ z).toNat * min 1 ‖z‖⁻¹ ≤ B)
    (s : Finset (MeromorphicOn.divisor f univ).support) :
    (∑ z ∈ s, if ‖(z : ℂ)‖ ≤ x ^ 2 then
      (MeromorphicOn.divisor f univ z).toNat * min 1 ‖(z : ℂ)‖⁻¹ else 0) ≤ B := by
  classical
  let t := s.filter fun z : (MeromorphicOn.divisor f univ).support ↦ ‖(z : ℂ)‖ ≤ x ^ 2
  have h := hB (t.image Subtype.val) (by
    intro z hz
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(hf.analyticAt _).apply_eq_zero_of_divisor_ne_zero ρ.prop,
      (Finset.mem_filter.mp hρ).2⟩)
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)] at h
  rw [← Finset.sum_filter]
  exact h

/-- A unit difference of the Riesz zero series recovers the sharp error with a cost
controlled by the capped reciprocal zero sum up to radius `x²`. The constant depends only
on the entire function and is independent of the zero-free exponent and the cutoff.
In particular a logarithmic square bound on the reciprocal sum gives the same logarithmic
square after removing the smoothing. -/
theorem OrderLE.exists_norm_rieszZeroSeries_sub_le (ho : OrderLE f 1)
    (hf : Differentiable ℂ f) (h₁ : ∀ z, f z = 0 → z.re ≤ 1) :
    ∃ C ≥ (0 : ℝ), ∀ {σ : ℝ}, (∀ z, f z = 0 → z.re ≤ σ) →
      ∀ {x B : ℝ}, 2 ≤ x →
        (∀ S : Finset ℂ, (∀ z ∈ S, f z = 0 ∧ ‖z‖ ≤ x ^ 2) →
          ∑ z ∈ S, (MeromorphicOn.divisor f univ z).toNat * min 1 ‖z‖⁻¹ ≤ B) →
        x * ‖rieszZeroSeries f (x + 1) - rieszZeroSeries f x‖ ≤ (C + 2 * B) * x ^ σ := by
  let d := MeromorphicOn.divisor f univ
  let w (z : d.support) := 2 * ‖((d z).toNat : ℂ) / (z * (1 - z))‖ +
    6 * ((d z).toNat * ‖(z : ℂ)‖ ^ (-(3 / 2 : ℝ)))
  have hw : Summable w := summable_riesz_step_bound ho hf
  have hw₀ (z) : 0 ≤ w z := by unfold w; positivity
  refine ⟨∑' z, w z, tsum_nonneg hw₀, fun {σ} hσ {x B} hx hB ↦ ?_⟩
  have hx₀ := two_pos.trans_le hx
  have hs (y : ℝ) (hy : 1 ≤ y) := (ho.summable_norm_rieszZeroSeries hf (by norm_num) h₁ hy).of_norm
  have hlim := (hs (x + 1) (by linarith)).hasSum.sub (hs x (by linarith)).hasSum
  rw [rieszZeroSeries_def, rieszZeroSeries_def]
  refine le_of_tendsto (hlim.norm.const_mul x) (Eventually.of_forall fun s ↦ ?_)
  let v (z : d.support) :=
    if ‖(z : ℂ)‖ ≤ x ^ 2 then (d z).toNat * min 1 ‖(z : ℂ)‖⁻¹ else 0
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) hx₀.le).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ z ∈ s, (w z + 2 * v z) * x ^ σ := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have hz := (hf.analyticAt _).apply_eq_zero_of_divisor_ne_zero z.prop
      exact norm_riesz_term_step_le (d z).toNat hx (h₁ _ hz) (hσ _ hz)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hv : ∑ z ∈ s, v z ≤ B := sum_capped_riesz_le hf hB s
      have hws := hw.sum_le_tsum s (fun z _ ↦ hw₀ z)
      gcongr

end TauCeti
