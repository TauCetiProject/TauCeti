/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Cosine
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerSeries
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Products of Bessel functions

For `Re (μ + ν) > -1` and `z ≠ 0`, DLMF 10.9.26 gives

  `J_μ(z) J_ν(z) = (2/π) ∫₀^{π/2} J_{μ+ν}(2z cos θ) cos((μ - ν)θ) dθ`.

As a consequence, a series `∑ cₖ J_{nₖ}(w)` in Bessel functions of natural order gives a series in
the products `J_{(nₖ - ν)/2}(z) J_{(nₖ + ν)/2}(z)`, for every complex `ν`.

## Main results

* `Complex.besselJ_mul_besselJ_eq_integral_besselJ_mul_cos`: the integral for the product.
* `Complex.hasSum_mul_besselJ_mul_besselJ`: the series of products.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, <https://dlmf.nist.gov/10.9.E26>.

The argument follows B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Bessel/ProductIntegral.lean`, where the product integral is proved for `Re (μ + ν) > -1` and
`z` in the slit plane.
-/

public section

open MeasureTheory Set
open scoped Interval Nat Real

namespace Complex

/-- A bound for `cos(bθ)` on `[0, π/2]`. -/
private theorem norm_cos_mul_ofReal_le (b : ℂ) {θ : ℝ} (hθ : θ ∈ Ι 0 (π / 2)) :
    ‖cos (b * θ)‖ ≤ Real.exp (|b.im| * (π / 2)) := by
  rw [uIoc_of_le (by positivity)] at hθ
  refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.2 ?_)
  rw [im_mul_ofReal, abs_mul, abs_of_pos hθ.1]
  exact mul_le_mul_of_nonneg_left hθ.2 (abs_nonneg _)

/-- Compare the hypergeometric product coefficient with the integrated Bessel coefficient. -/
private theorem coeff_product_eq {μ ν : ℂ} (h : -1 < (μ + ν).re) (z : ℂ) (k : ℕ) :
    (z / 2) ^ (μ + ν) * ((ascPochhammer ℂ k).eval (μ + 1 + (ν + 1) + k - 1) /
      (k ! * Gamma (μ + 1 + k) * Gamma (ν + 1 + k)) * (-(z / 2) ^ 2) ^ k) =
      2 / π * (z ^ (μ + ν) * ((k ! * Gamma (μ + ν + 1 + k))⁻¹ * (-z ^ 2) ^ k) *
        (π * Gamma (μ + ν + 1 + k + k) * 2 ^ (-(μ + ν + 1 + k + k)) *
          (Gamma (μ + 1 + k))⁻¹ * (Gamma (ν + 1 + k))⁻¹)) := by
  have hp : 0 < (μ + ν + 1 + k).re := by
    simp only [add_re, one_re, natCast_re] at h ⊢
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hg := Gamma_ne_zero_of_re_pos hp
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hd : (z / 2) ^ (μ + ν) = z ^ (μ + ν) / 2 ^ (μ + ν) := by
    simpa using TauCeti.div_ofReal_cpow zero_le_two z (μ + ν)
  rw [hd, Gamma_add_natCast_eq_ascPochhammer_eval_mul (ne_neg_natCast_of_re_pos hp),
    show μ + 1 + (ν + 1) + k - 1 = μ + ν + 1 + k by ring, cpow_neg]
  rw [neg_pow, neg_pow (z ^ 2), div_pow, div_pow]
  simp only [cpow_add _ _ (two_ne_zero : (2 : ℂ) ≠ 0), cpow_natCast, cpow_one,
    mul_inv, div_eq_mul_inv]
  rw [pow_right_comm (2 : ℂ) 2 k]
  field_simp

/-- The product integral DLMF 10.9.26 for complex orders with `Re (μ + ν) > -1` and every
nonzero complex argument. The positive cosine on the open interval preserves the argument of
`z` in the principal power. -/
theorem besselJ_mul_besselJ_eq_integral_besselJ_mul_cos {μ ν z : ℂ}
    (h : -1 < (μ + ν).re) (hz : z ≠ 0) :
    besselJ μ z * besselJ ν z =
      2 / π * ∫ θ in (0 : ℝ)..π / 2,
        besselJ (μ + ν) (2 * z * Real.cos θ) * cos ((μ - ν) * θ) := by
  let s := μ + ν
  let F (θ : ℝ) := z ^ s * regularizedHGFun 0 {s + 1} (-z ^ 2 * (Real.cos θ : ℂ) ^ 2)
  let t (k : ℕ) := z ^ s * ((k ! * Gamma (s + 1 + k))⁻¹ * (-z ^ 2) ^ k)
  have ht (θ : ℝ) : HasSum (fun k ↦ t k * (Real.cos θ : ℂ) ^ (2 * k)) (F θ) := by
    refine ((hasSum_regularizedHGFun (a := 0) (b := {s + 1}) (by simp)
      (-z ^ 2 * (Real.cos θ : ℂ) ^ 2)).mul_left (z ^ s)).congr_fun fun k ↦ ?_
    rw [regularizedHGFunCoeff_zero_singleton, mul_pow, pow_mul]
    unfold t
    ring
  have hp : 0 < (s + 1).re := by rw [add_re, one_re]; unfold s; linarith
  have hg := (integral_cos_cpow_mul_cos hp (μ - ν)).1
  simp only [add_sub_cancel_right] at hg
  have hR := hg.hasSum_integral_pow_mul Real.continuous_cos.continuousOn
    (c := t) (fun k ↦ 2 * k) (fun θ _ ↦ ht θ)
  have hL := (hasSum_regularizedHGFun_zero_singleton_mul (μ + 1) (ν + 1) (-(z / 2) ^ 2)).mul_left
    ((z / 2) ^ s)
  have heq : besselJ μ z * besselJ ν z = (z / 2) ^ s *
      (regularizedHGFun 0 {μ + 1} (-(z / 2) ^ 2) * regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2)) := by
    rw [besselJ_def, show s = μ + ν from rfl, cpow_add _ _ (div_ne_zero hz two_ne_zero)]
    ring
  rw [heq]
  refine Eq.trans (hL.unique ((hR.mul_left (2 / π : ℂ)).congr_fun fun k ↦ ?_)) ?_
  · refine (coeff_product_eq h z k).trans ?_
    change 2 / (π : ℂ) * (t k * _) = _
    congr 2
    have hk : 0 < (s + 1 + k + k).re := by
      rw [add_re, add_re, natCast_re]
      positivity
    have hm := (integral_cos_cpow_mul_cos hk (μ - ν)).2
    rw [show (s + 1 + k + k + (μ - ν) + 1) / 2 = μ + 1 + k by unfold s; ring,
      show (s + 1 + k + k - (μ - ν) + 1) / 2 = ν + 1 + k by unfold s; ring] at hm
    refine hm.symm.trans (intervalIntegral.integral_congr_Ioo_of_le (by positivity) fun θ hθ ↦ ?_)
    have hc := Real.cos_pos_of_mem_Ioo (show θ ∈ Ioo (-(π / 2)) (π / 2) from
      ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    rw [show s + 1 + k + k - 1 = ((2 * k : ℕ) : ℂ) + s by push_cast; ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hc.ne'), cpow_natCast, mul_assoc]
  · congr 1
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by positivity)] at hθ
    have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(π / 2)) (π / 2) from
      ⟨le_trans (by linarith [Real.pi_pos]) hθ.1, hθ.2⟩)
    simp only [besselJ_def]
    rw [mul_assoc 2, mul_div_cancel_left₀ _ two_ne_zero, mul_ofReal_cpow z hc, mul_pow]
    unfold F s
    rw [neg_mul]
    ring

/-- Let `cₖ ∈ ℂ` and `nₖ ∈ ℕ` be such that `∑ |cₖ| |z|^{nₖ} / nₖ!` converges, where `z ≠ 0`. Then
`∑ cₖ J_{(nₖ - ν)/2}(z) J_{(nₖ + ν)/2}(z) = (2/π) ∫₀^{π/2} (∑ cₖ J_{nₖ}(2z cos θ)) cos(νθ) dθ`. -/
theorem hasSum_mul_besselJ_mul_besselJ {ι : Type*} {c : ι → ℂ} {n : ι → ℕ} {z : ℂ}
    (hz : z ≠ 0) (hc : Summable fun k ↦ ‖c k‖ * (‖z‖ ^ n k / (n k)!)) (ν : ℂ) :
    HasSum (fun k ↦ c k * (besselJ ((n k - ν) / 2) z * besselJ ((n k + ν) / 2) z))
      (2 / π * ∫ θ in (0 : ℝ)..π / 2,
        (∑' k, c k * besselJ (n k) (2 * z * Real.cos θ)) * cos (ν * θ)) := by
  have hbound (k : ι) (θ : ℝ) : ‖c k * besselJ (n k) (2 * z * Real.cos θ)‖ ≤
      ‖c k‖ * (‖z‖ ^ n k / (n k)!) * Real.exp (‖z‖ ^ 2) := by
    have hle : ‖2 * z * Real.cos θ‖ / 2 ≤ ‖z‖ := by
      rw [norm_mul, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, mul_assoc,
        mul_div_cancel_left₀ _ two_ne_zero]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one θ)
    rw [norm_mul, mul_assoc ‖c k‖]
    refine mul_le_mul_of_nonneg_left ((norm_besselJ_natCast_le _ _).trans ?_)
      (norm_nonneg (c k))
    gcongr
  have hcont (k : ι) : Continuous fun θ : ℝ ↦ besselJ (n k) (2 * z * Real.cos θ) := by
    have h := (analyticOnNhd_besselJ_int (n k : ℤ)).continuousOn
    rw [Int.cast_natCast, continuousOn_univ] at h
    exact h.comp (by fun_prop)
  let S := Function.support c
  have hs : S.Countable := by
    refine hc.countable_support.mono fun k hk ↦ mul_ne_zero (norm_ne_zero_iff.mpr hk) ?_
    positivity
  let : Countable S := hs.to_subtype
  have hsum (θ : ℝ) : HasSum (fun k : S ↦ c k * besselJ (n k) (2 * z * Real.cos θ))
      (∑' k, c k * besselJ (n k) (2 * z * Real.cos θ)) :=
    (hasSum_subtype_iff_of_support_subset (s := S)
      (f := fun k ↦ c k * besselJ (n k) (2 * z * Real.cos θ))
      (fun k hk he ↦ hk (by simp [he]))).mpr
        ((hc.mul_right _).of_norm_bounded fun k ↦ hbound k θ).hasSum
  refine (hasSum_subtype_iff_of_support_subset (s := S) (fun k hk he ↦ hk (by simp [he]))).mp ?_
  have hR := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := π / 2)
    (F := fun (k : S) (θ : ℝ) ↦ c k * besselJ (n k) (2 * z * Real.cos θ) * cos (ν * θ))
    (f := fun θ : ℝ ↦ (∑' k, c k * besselJ (n k) (2 * z * Real.cos θ)) * cos (ν * θ))
    (fun k _ ↦ ‖c k‖ * (‖z‖ ^ n k / (n k)!) * Real.exp (‖z‖ ^ 2) * Real.exp (|ν.im| * (π / 2)))
    (fun k ↦ ((continuous_const.mul (hcont k)).mul (by fun_prop)).aestronglyMeasurable)
    (fun k ↦ .of_forall fun θ hθ ↦ by
      rw [norm_mul]
      exact mul_le_mul (hbound k θ) (norm_cos_mul_ofReal_le _ hθ) (norm_nonneg _) (by positivity))
    (.of_forall fun θ _ ↦ ((hc.subtype (· ∈ S)).mul_right _).mul_right _) intervalIntegrable_const
    (.of_forall fun θ _ ↦
      (hsum θ).mul_right _)
  refine (hR.mul_left (2 / π : ℂ)).congr_fun fun k ↦ ?_
  simp only [Function.comp_apply]
  have hadd : ((n k : ℂ) - ν) / 2 + (n k + ν) / 2 = n k := by ring
  rw [besselJ_mul_besselJ_eq_integral_besselJ_mul_cos (by
    rw [hadd, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) (n k)]) hz,
    hadd]
  simp only [mul_assoc, intervalIntegral.integral_const_mul]
  rw [show (n k - ν) / 2 - (n k + ν) / 2 = -ν by ring]
  simp only [neg_mul, cos_neg]
  ring

end Complex
