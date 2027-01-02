/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Mul

/-!
# Change of variables along an even function

An even function `φ` on `ℝ` that is injective on `s` has two branches on `s` and `-s`.
We count both branches with multiplicity, even where they meet at zero. The image
of Lebesgue measure on `s` and `-s`, weighted by `|φ'| f(φ)`, is therefore Lebesgue measure on
`φ(s)` weighted by `2 f`. For `φ x = x²` this describes the image of an even weight under squaring.

## Main results

* `TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul_add_neg`: the change of variables, for an
  arbitrary weight `f`.
* `TauCeti.MeasureTheory.map_sq_withDensity`, `map_sq_withDensity_sq`,
  `map_two_sq_sub_one_withDensity`, `map_two_sq_sub_one_withDensity_sq`: the image measures for
  `μ = v(x²) dx` on `ℝ` and for `μ = v(2x² - 1) dx` on `(-1, 1)` (DLMF 18.2.22, 18.2.23).

The four images give the measures for the even and odd degrees in
`TauCeti.OrthogonalPolynomials.monic_even_odd` and
`TauCeti.OrthogonalPolynomials.monic_even_odd_two_sq_sub_one`.

## References

* *NIST Digital Library of Mathematical Functions*, 18.2.22 and 18.2.23,
  <https://dlmf.nist.gov/18.2.E22>.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TauCeti.MeasureTheory

/-- **Folding change of variables.** Let `φ` be injective on a measurable set `s`, with
`φ (-x) = φ x` for `x ∈ s`, and differentiable on `s` and on `-s` with derivative `φ'`. Then the
image under `φ` of Lebesgue measure on `s` plus that on `-s`, weighted by `|φ' x| * f (φ x)`, is
Lebesgue measure on `φ '' s` weighted by `2 * f`. The weight `f` is arbitrary; no measurability of
it is required. -/
theorem map_withDensity_abs_deriv_mul_add_neg {s : Set ℝ} (hs : MeasurableSet s) {φ φ' : ℝ → ℝ}
    (heven : ∀ x ∈ s, φ (-x) = φ x) (hφ' : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x)
    (hφ'neg : ∀ x ∈ -s, HasDerivWithinAt φ (φ' x) (-s) x) (hinj : InjOn φ s) (f : ℝ → ℝ≥0∞) :
    ((volume.restrict s + volume.restrict (-s)).withDensity
        fun x ↦ ENNReal.ofReal |φ' x| * f (φ x)).map φ =
      (volume.restrict (φ '' s)).withDensity fun t ↦ 2 * f t := by
  have heven' (x) (hx : x ∈ -s) : φ (-x) = φ x := by simpa using (heven (-x) hx).symm
  have hinj' : InjOn φ (-s) := fun x hx y hy h ↦
    neg_injective (hinj hx hy (by rw [heven' x hx, heven' y hy, h]))
  have himage : φ '' (-s) = φ '' s := by
    rw [← image_neg_eq_neg, image_image]
    exact image_congr heven
  have hmeas {t : Set ℝ} (ht : MeasurableSet t) (h : ∀ x ∈ t, HasDerivWithinAt φ (φ' x) t x) :
      AEMeasurable φ ((volume.restrict t).withDensity
        fun x ↦ ENNReal.ofReal |φ' x| * f (φ x)) :=
    (ContinuousOn.aemeasurable (fun x hx ↦ (h x hx).continuousWithinAt) ht).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [withDensity_add_measure, AEMeasurable.map_add₀ (hmeas hs hφ') (hmeas hs.neg hφ'neg),
    map_withDensity_abs_deriv_mul hs hφ' hinj, map_withDensity_abs_deriv_mul hs.neg hφ'neg hinj',
    himage, ← two_smul ℝ≥0∞, ← withDensity_smul' _ _ (by simp)]
  simp only [Pi.smul_def, smul_eq_mul]

private theorem map_fold_of_inverse_deriv {s : Set ℝ} (hs : MeasurableSet s)
    {φ φ' : ℝ → ℝ} (heven : ∀ x ∈ s, φ (-x) = φ x)
    (hd : ∀ x, HasDerivAt φ (φ' x) x) (hinj : InjOn φ s) (w : ℝ → ℝ)
    (hw : ∀ᵐ x ∂volume, |φ' x| * (w (φ x) / 2) = 1) (v : ℝ → ℝ≥0∞) :
    ((volume.restrict s + volume.restrict (-s)).withDensity fun x ↦ v (φ x)).map φ =
      (volume.restrict (φ '' s)).withDensity fun t ↦ ENNReal.ofReal (w t) * v t := by
  have h := map_withDensity_abs_deriv_mul_add_neg hs heven
    (fun x _ ↦ (hd x).hasDerivWithinAt) (fun x _ ↦ (hd x).hasDerivWithinAt) hinj
    fun t ↦ ENNReal.ofReal (w t / 2) * v t
  convert h using 1
  · refine congrArg _ (withDensity_congr_ae ?_)
    filter_upwards [ae_add_measure_iff.2 ⟨ae_restrict_of_ae hw, ae_restrict_of_ae hw⟩] with x hx
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hx, ENNReal.ofReal_one, one_mul]
  · congr 1
    funext t
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      mul_div_cancel₀ _ two_ne_zero]

/-! ## The image measures for a weight -/

/-- **The image of an even weight under `x ↦ x²` (DLMF 18.2.22).** The measure `v(x²) dx` on `ℝ`
is carried by squaring to `t^(-1/2) v(t) dt` on `(0, ∞)`. -/
theorem map_sq_withDensity (v : ℝ → ℝ≥0∞) :
    (volume.withDensity fun x ↦ v (x ^ 2)).map (fun x ↦ x ^ 2) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        fun t ↦ ENNReal.ofReal (t ^ (-1 / 2 : ℝ)) * v t := by
  have hmono : StrictMonoOn (fun x : ℝ ↦ x ^ 2) (Ici 0) :=
    pow_left_strictMonoOn₀ two_ne_zero
  have himage : (fun x : ℝ ↦ x ^ 2) '' Ioi 0 = Ioi 0 := by
    simpa using ContinuousOn.image_Ioi_of_strictMonoOn (by fun_prop) hmono
      (Filter.tendsto_pow_atTop two_ne_zero)
  have hvol : (volume : Measure ℝ) = volume.restrict (Ioi 0) + volume.restrict (-Ioi 0) := by
    rw [neg_Ioi, neg_zero, Measure.restrict_congr_set Iio_ae_eq_Iic, ← compl_Ioi,
      Measure.restrict_add_restrict_compl measurableSet_Ioi]
  have hderiv (x : ℝ) : HasDerivAt (fun x ↦ x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  conv_lhs => rw [hvol]
  conv_rhs => rw [← himage]
  refine map_fold_of_inverse_deriv measurableSet_Ioi (fun x _ ↦ neg_sq x)
    hderiv (hmono.injOn.mono Ioi_subset_Ici_self) (fun t ↦ t ^ (-1 / 2 : ℝ)) ?_ v
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
  have hsq : (x ^ 2) ^ (-1 / 2 : ℝ) = |x|⁻¹ := by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg x)]
    norm_num [Real.rpow_neg_one]
  rw [hsq, abs_mul, abs_two]
  field_simp [abs_ne_zero.2 hx]

/-- **The image of `x² v(x²) dx` under `x ↦ x²` (DLMF 18.2.22).** Squaring
carries `x²` times the measure `v(x²) dx` on `ℝ` to `t^(1/2) v(t) dt` on `(0, ∞)`. -/
theorem map_sq_withDensity_sq (v : ℝ → ℝ≥0∞) :
    ((volume.withDensity fun x ↦ v (x ^ 2)).withDensity
        fun x ↦ ENNReal.ofReal (x ^ 2)).map (fun x ↦ x ^ 2) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        fun t ↦ ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * v t := by
  rw [← withDensity_mul_of_ae_ne_top _ (by fun_prop) (by simp),
    map_sq_withDensity fun t ↦ v t * ENNReal.ofReal t]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ht) _),
    ← Real.rpow_add_one (ne_of_gt ht), mul_comm]
  norm_num

/-- **The image of an even weight under `x ↦ 2x² - 1` (DLMF 18.2.23).** The measure
`v(2x² - 1) dx` on `(-1, 1)` is carried by `x ↦ 2x² - 1` to `(2(1 + t))^(-1/2) v(t) dt` on
`(-1, 1)`. -/
theorem map_two_sq_sub_one_withDensity (v : ℝ → ℝ≥0∞) :
    ((volume.restrict (Ioo (-1) 1)).withDensity fun x ↦ v (2 * x ^ 2 - 1)).map
        (fun x ↦ 2 * x ^ 2 - 1) =
      (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
        fun t ↦ ENNReal.ofReal ((2 * (1 + t)) ^ (-1 / 2 : ℝ)) * v t := by
  have hmono : StrictMonoOn (fun x : ℝ ↦ 2 * x ^ 2 - 1) (Icc 0 1) := by
    intro x hx y hy hxy
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left ((sq_lt_sq₀ hx.1 hy.1).2 hxy) two_pos) 1
  have himage : (fun x : ℝ ↦ 2 * x ^ 2 - 1) '' Ioo 0 1 = Ioo (-1) 1 := by
    have h := ContinuousOn.image_Ioo_of_strictMonoOn zero_le_one (by fun_prop) hmono
    norm_num at h
    exact h
  have hvol : volume.restrict (Ioo (-1 : ℝ) 1) =
      volume.restrict (Ioo 0 1) + volume.restrict (-Ioo 0 1) := by
    rw [neg_Ioo, neg_zero, add_comm, Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := (0 : ℝ))),
      ← Measure.restrict_union (disjoint_left.2 fun x (hx : x ∈ Ioo (-1) 0)
        (hx' : x ∈ Ico 0 1) ↦ hx.2.not_ge hx'.1)
        measurableSet_Ico, Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)]
  have hderiv (x : ℝ) : HasDerivAt (fun x ↦ 2 * x ^ 2 - 1) (4 * x) x :=
    (((hasDerivAt_pow 2 x).const_mul 2).sub_const 1).congr_deriv (by norm_num; ring)
  conv_lhs => rw [hvol]
  conv_rhs => rw [← himage]
  refine map_fold_of_inverse_deriv measurableSet_Ioo (fun x _ ↦ by rw [neg_sq])
    hderiv (hmono.injOn.mono Ioo_subset_Icc_self) (fun t ↦ (2 * (1 + t)) ^ (-1 / 2 : ℝ)) ?_ v
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
  have hsq : (2 * (1 + (2 * x ^ 2 - 1))) ^ (-1 / 2 : ℝ) = (2 * |x|)⁻¹ := by
    rw [show 2 * (1 + (2 * x ^ 2 - 1)) = (2 * |x|) ^ 2 by rw [mul_pow, sq_abs]; ring,
      ← Real.rpow_natCast_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  rw [hsq, abs_mul, abs_of_pos four_pos]
  field_simp [abs_ne_zero.2 hx]
  norm_num

/-- **The image of `x² v(2x² - 1) dx` under `x ↦ 2x² - 1` (DLMF 18.2.23).**
`x ↦ 2x² - 1` carries `x²` times the measure `v(2x² - 1) dx` on `(-1, 1)` to
`(2(1 + t))^(1/2) / 4 v(t) dt` on `(-1, 1)`. -/
theorem map_two_sq_sub_one_withDensity_sq (v : ℝ → ℝ≥0∞) :
    (((volume.restrict (Ioo (-1) 1)).withDensity fun x ↦ v (2 * x ^ 2 - 1)).withDensity
        fun x ↦ ENNReal.ofReal (x ^ 2)).map (fun x ↦ 2 * x ^ 2 - 1) =
      (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
        fun t ↦ ENNReal.ofReal ((2 * (1 + t)) ^ (1 / 2 : ℝ) / 4) * v t := by
  have hx (x : ℝ) : v (2 * x ^ 2 - 1) * ENNReal.ofReal (x ^ 2) =
      (fun t ↦ v t * ENNReal.ofReal ((1 + t) / 2)) (2 * x ^ 2 - 1) := by
    simp only
    congr 2
    ring
  rw [← withDensity_mul_of_ae_ne_top _ (by fun_prop) (by simp), funext hx,
    map_two_sq_sub_one_withDensity fun t ↦ v t * ENNReal.ofReal ((1 + t) / 2)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' : 0 < 2 * (1 + t) := by linarith [ht.1]
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht'.le _), mul_comm (v t),
    show (1 + t) / 2 = 2 * (1 + t) / 4 by ring, ← mul_div_assoc, ← Real.rpow_add_one ht'.ne']
  norm_num

end TauCeti.MeasureTheory
