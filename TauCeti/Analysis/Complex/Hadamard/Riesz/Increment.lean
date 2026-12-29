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
square at `x`. The order bound `A < 3/2` supplies the summable tail with weight
`‖ρ‖ ^ (-(3/2 : ℝ))`. The half-plane `Re ρ ≤ 1` controls the unit step, whereas
`Re ρ ≤ σ` controls the power of `x`. The constant is uniform in both `x ≥ 1` and `σ`.
-/

public section

open Complex Filter Set

namespace TauCeti

-- Up to height x², a unit increment cancels one inverse power of the zero.
private theorem mul_norm_cpow_add_one_sub_le {x σ : ℝ} (hx : 1 ≤ x) {z : ℂ}
    (hz : z.re ≤ 1) (hσ : z.re ≤ σ) :
    x * ‖((x + 1 : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖ ≤ ‖z‖ * x ^ σ := by
  have hx₀ := zero_lt_one.trans_le hx
  have h := norm_ofReal_add_one_cpow_neg_sub_le (w := -z)
    (by rw [neg_re]; exact neg_le_neg hz) hx₀
  rw [neg_neg, norm_neg, neg_re, neg_neg, Real.rpow_sub_one hx₀.ne'] at h
  rw [ofReal_add, ofReal_one]
  calc
    _ ≤ x * (‖z‖ * (x ^ z.re / x)) := mul_le_mul_of_nonneg_left h hx₀.le
    _ = ‖z‖ * x ^ z.re := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx hσ) (norm_nonneg _)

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
    (hr : 2 ≤ ‖z‖) (hz : x ^ 2 ≤ ‖z‖) :
    ‖(m : ℂ) / (z * (1 - z))‖ * x ≤ 2 * (m * ‖z‖ ^ (-(3 / 2 : ℝ))) := by
  have hr₀ := two_pos.trans_le hr
  have hroot := Real.le_sqrt_of_sq_le hz
  have he : ‖z‖ ^ (-(3 / 2 : ℝ)) * ‖z‖ = (√‖z‖)⁻¹ := by
    rw [← Real.rpow_add_one hr₀.ne', Real.sqrt_eq_rpow, ← Real.rpow_neg hr₀.le]
    norm_num
  refine (mul_le_mul_iff_left₀ hr₀).mp ?_
  rw [mul_right_comm, mul_assoc (2 : ℝ), mul_assoc (m : ℝ), he]
  have h := riesz_coeff_mul_norm_le m hr
  rw [min_eq_right (inv_le_one_of_one_le₀ (one_lt_two.le.trans hr))] at h
  have ht : ‖z‖⁻¹ * x ≤ (√‖z‖)⁻¹ := by
    rw [inv_mul_eq_div, ← one_div, div_le_div_iff₀ hr₀ (by positivity), one_mul]
    exact (mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hr₀.le)
  by_cases hx : x ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans (by positivity)
  refine (mul_le_mul_of_nonneg_right h (le_of_not_ge hx)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) (by norm_num)

private theorem mul_norm_riesz_term_add_one_sub_le (m : ℕ) {x σ : ℝ} (hx : 1 ≤ x) {z : ℂ}
    (hz : z.re ≤ 1) (hσ : z.re ≤ σ) :
    let a := (m : ℂ) / (z * (1 - z))
    x * ‖a * ((x + 1 : ℝ) : ℂ) ^ z - a * (x : ℂ) ^ z‖ ≤
      (2 * ‖a‖ + 6 * (m * ‖z‖ ^ (-(3 / 2 : ℝ))) +
        2 * (if ‖z‖ ≤ x ^ 2 then m * min 1 ‖z‖⁻¹ else 0)) * x ^ σ := by
  intro a
  rw [← mul_sub, norm_mul, mul_left_comm]
  by_cases hzx : ‖z‖ ≤ x ^ 2 ∨ ‖z‖ < 2
  · have h : ‖a‖ * ‖z‖ ≤ 2 * ‖a‖ + 2 * (if ‖z‖ ≤ x ^ 2 then m * min 1 ‖z‖⁻¹ else 0) := by
      by_cases h₂ : 2 ≤ ‖z‖
      · rw [ite_eq_left (hzx.resolve_right h₂.not_gt)]
        exact (riesz_coeff_mul_norm_le m h₂).trans (le_add_of_nonneg_left (by positivity))
      · exact (mul_le_mul_of_nonneg_left (le_of_not_ge h₂) (norm_nonneg a)).trans
          (by rw [mul_comm ‖a‖]; exact le_add_of_nonneg_right (by positivity))
    refine (mul_le_mul_of_nonneg_left (mul_norm_cpow_add_one_sub_le hx hz hσ)
      (norm_nonneg a)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (h.trans ?_) (by positivity)
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  · obtain ⟨hxz, h₂⟩ := not_or.mp hzx
    rw [ite_eq_right hxz, mul_zero, add_zero]
    have ht : ‖a‖ * x ≤ 2 * (m * ‖z‖ ^ (-(3 / 2 : ℝ))) :=
      riesz_coeff_mul_height_le m (le_of_not_gt h₂) (le_of_not_ge hxz)
    have hstep : ‖((x + 1 : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖ ≤ 3 * x ^ σ := by
      rw [ofReal_add, ofReal_one]
      exact (norm_ofReal_add_one_cpow_sub_le_three_mul hx hz).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hσ) (by norm_num))
    calc
      _ ≤ ‖a‖ * (x * (3 * x ^ σ)) := by gcongr
      _ = 3 * (‖a‖ * x) * x ^ σ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [norm_nonneg a]

variable {f : ℂ → ℂ} {A : ℝ}

private theorem summable_riesz_step_bound (ho : OrderLE f A) (hA : A < 3 / 2)
    (hf : Differentiable ℂ f) :
    Summable (fun ρ : (MeromorphicOn.divisor f univ).support ↦
      2 * ‖((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ))‖ +
      6 * ((MeromorphicOn.divisor f univ ρ).toNat * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)))) := by
  have hcoeff := ho.summable_norm_divisor_div_mul_one_sub hf (by linarith)
  have hB := ho.summable_divisor_mul_norm_rpow hf hA
  refine (hcoeff.mul_left 2).add ((hB.mul_left 6).congr fun ρ ↦ ?_)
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

/-- Let `f` be entire of order at most `A < 3/2` with all zeros in `Re z ≤ 1`. If they also
satisfy `Re z ≤ σ` and the sum of `min 1 ‖ρ‖⁻¹` over the zeros with `‖ρ‖ ≤ x²`, counted
with multiplicity, is at most `B`, the unit increment of the Riesz zero series at `x ≥ 1`,
multiplied by `x`, is bounded by
`(C + 2 B) x^σ`. The constant depends only on `f`, so `B = O(log² x)` suffices for
an error of order `x^σ log² x`. -/
theorem OrderLE.exists_mul_norm_rieszZeroSeries_add_one_sub_le (ho : OrderLE f A) (hA : A < 3 / 2)
    (hf : Differentiable ℂ f) (h₁ : ∀ z, f z = 0 → z.re ≤ 1) :
    ∃ C ≥ (0 : ℝ), ∀ {σ : ℝ}, (∀ z, f z = 0 → z.re ≤ σ) →
      ∀ {x B : ℝ}, 1 ≤ x →
        (∀ S : Finset ℂ, (∀ z ∈ S, f z = 0 ∧ ‖z‖ ≤ x ^ 2) →
          ∑ z ∈ S, (MeromorphicOn.divisor f univ z).toNat * min 1 ‖z‖⁻¹ ≤ B) →
        x * ‖rieszZeroSeries f (x + 1) - rieszZeroSeries f x‖ ≤ (C + 2 * B) * x ^ σ := by
  let d := MeromorphicOn.divisor f univ
  let w (z : d.support) := 2 * ‖((d z).toNat : ℂ) / (z * (1 - z))‖ +
    6 * ((d z).toNat * ‖(z : ℂ)‖ ^ (-(3 / 2 : ℝ)))
  have hw : Summable w := summable_riesz_step_bound ho hA hf
  have hw₀ (z) : 0 ≤ w z := by unfold w; positivity
  refine ⟨∑' z, w z, tsum_nonneg hw₀, fun {σ} hσ {x B} hx hB ↦ ?_⟩
  have hx₀ := zero_lt_one.trans_le hx
  have hs (y : ℝ) (hy : 1 ≤ y) :=
    (ho.summable_norm_rieszZeroSeries hf (by linarith) h₁ hy).of_norm
  have hlim := (hs (x + 1) (by linarith)).hasSum.sub (hs x hx).hasSum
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
      exact mul_norm_riesz_term_add_one_sub_le (d z).toNat hx (h₁ _ hz) (hσ _ hz)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hv : ∑ z ∈ s, v z ≤ B := sum_capped_riesz_le hf hB s
      have hws := hw.sum_le_tsum s (fun z _ ↦ hw₀ z)
      gcongr

end TauCeti
