/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Products of Bessel functions whose orders have a natural sum

If `μ + ν = n` is a natural number and `z ≠ 0`, then

  `J_μ(z) J_ν(z) = (2/π) ∫₀^{π/2} J_n(2z cos θ) cos((μ - ν)θ) dθ`,

which is DLMF 10.9.26 for these orders. Since `J_n` is entire, no condition on `arg z` is needed. As
a consequence, a series `∑ cₖ J_{nₖ}(w)` in Bessel functions of natural order gives a series in the
products `J_{(nₖ - ν)/2}(z) J_{(nₖ + ν)/2}(z)`, for every complex `ν`.

## Main results

* `Complex.besselJ_mul_besselJ_eq_integral_of_add_eq_natCast`: the integral for the product.
* `Complex.norm_besselJ_natCast_le`: `|J_n(z)| ≤ (|z|/2)ⁿ / n! exp(|z|²/4)`.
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

/-- The integral `∫₀^{π/2} cosᵐ θ cos(νθ) dθ` for `m ∈ ℕ` and complex `ν`. -/
private theorem integral_cos_pow_mul_cos (m : ℕ) (ν : ℂ) :
    ∫ θ in (0 : ℝ)..π / 2, (Real.cos θ : ℂ) ^ m * cos (ν * θ) =
      π * m ! / 2 ^ (m + 1) *
        ((Gamma ((m + ν) / 2 + 1))⁻¹ * (Gamma ((m - ν) / 2 + 1))⁻¹) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  induction m generalizing ν with
  | zero =>
    rcases eq_or_ne ν 0 with rfl | hν
    · simp
    have h := mul_inv_Gamma_one_add_mul_inv_Gamma_one_sub (ν / 2)
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, zero_sub, Nat.factorial_zero,
      Nat.cast_one, mul_one, pow_one, neg_div]
    rw [integral_cos_mul_complex hν, ofReal_zero, mul_zero, sin_zero, zero_div, sub_zero,
      div_eq_iff hν, neg_add_eq_sub, add_comm (ν / 2), ofReal_div, ofReal_ofNat,
      show ν * (π / 2 : ℂ) = π * (ν / 2) by ring, ← mul_right_inj' (inv_ne_zero hπ)]
    linear_combination -h - (ν / 2) * ((Gamma (1 + ν / 2))⁻¹ * (Gamma (1 - ν / 2))⁻¹) *
      mul_inv_cancel₀ hπ
  | succ m ih =>
    have hint (b : ℂ) : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ : ℂ) ^ m * cos (b * θ))
        volume 0 (π / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hcos (θ : ℝ) : (Real.cos θ : ℂ) ^ (m + 1) * cos (ν * θ) =
        2⁻¹ * ((Real.cos θ : ℂ) ^ m * cos ((ν + 1) * θ) +
          (Real.cos θ : ℂ) ^ m * cos ((ν - 1) * θ)) := by
      rw [add_mul, sub_mul, one_mul, cos_add, cos_sub, ofReal_cos]
      ring
    simp only [hcos]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hint _) (hint _),
      ih, ih]
    -- Both terms reduce to the same two reciprocal Gamma values.
    have h₁ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one ((m + 1 + ν) / 2)
    have h₂ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one ((m + 1 - ν) / 2)
    rw [show (m + (ν + 1)) / 2 + 1 = (m + 1 + ν) / 2 + 1 by ring,
      show (m - (ν + 1)) / 2 + 1 = (m + 1 - ν) / 2 by ring,
      show (m + (ν - 1)) / 2 + 1 = (m + 1 + ν) / 2 by ring,
      show (m - (ν - 1)) / 2 + 1 = (m + 1 - ν) / 2 + 1 by ring, h₁, h₂, Nat.factorial_succ]
    push_cast
    ring

/-- A bound for `cos(bθ)` on `[0, π/2]`. -/
private theorem norm_cos_mul_ofReal_le (b : ℂ) {θ : ℝ} (hθ : θ ∈ Ι 0 (π / 2)) :
    ‖cos (b * θ)‖ ≤ Real.exp (|b.im| * (π / 2)) := by
  rw [uIoc_of_le (by positivity)] at hθ
  refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.2 ?_)
  rw [im_mul_ofReal, abs_mul, abs_of_pos hθ.1]
  exact mul_le_mul_of_nonneg_left hθ.2 (abs_nonneg _)

/-- The coefficients of the two series compared in
`besselJ_mul_besselJ_eq_integral_of_add_eq_natCast`. -/
private theorem coeff_product_eq {μ ν : ℂ} {n : ℕ} (h : μ + ν = n) (z : ℂ) (k : ℕ) :
    (z / 2) ^ n * ((ascPochhammer ℂ k).eval (μ + 1 + (ν + 1) + k - 1) /
      (k ! * Gamma (μ + 1 + k) * Gamma (ν + 1 + k)) * (-(z / 2) ^ 2) ^ k) =
      2 / π * ((-1) ^ k * z ^ (2 * k + n) / (k ! * (k + n)!) *
        (π * (2 * k + n)! / 2 ^ (2 * k + n + 1) *
          ((Gamma (μ + 1 + k))⁻¹ * (Gamma (ν + 1 + k))⁻¹))) := by
  have hpoch : ((2 * k + n)! : ℂ) =
      (ascPochhammer ℂ k).eval (μ + 1 + (ν + 1) + k - 1) * (k + n)! := by
    rw [show μ + 1 + (ν + 1) + k - 1 = ((k + n : ℕ) : ℂ) + 1 by push_cast; rw [← h]; ring,
      ← Gamma_nat_eq_factorial (k + n), ← Gamma_add_natCast_eq_ascPochhammer_eval_mul
        (fun m hm ↦ Nat.cast_add_one_ne_zero (R := ℂ) (k + n + m) (by
          push_cast at hm ⊢; linear_combination hm)),
      ← Gamma_nat_eq_factorial]
    congr 1
    push_cast
    ring
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hf : ((k + n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [hpoch, neg_pow, div_pow, div_pow, div_pow, ← pow_mul]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp
  rw [← pow_mul (2 : ℂ) 2 k]
  ring

/-- The product of two Bessel functions whose orders have the natural sum `n`, as an integral of
`J_n`: `J_μ(z) J_ν(z) = (2/π) ∫₀^{π/2} J_n(2z cos θ) cos((μ - ν)θ) dθ` for `z ≠ 0`
(DLMF 10.9.26 for `μ + ν = n ∈ ℕ`). -/
theorem besselJ_mul_besselJ_eq_integral_of_add_eq_natCast {μ ν : ℂ} {n : ℕ} (h : μ + ν = n)
    {z : ℂ} (hz : z ≠ 0) :
    besselJ μ z * besselJ ν z =
      2 / π * ∫ θ in (0 : ℝ)..π / 2, besselJ n (2 * z * Real.cos θ) * cos ((μ - ν) * θ) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hL := (hasSum_regularizedHGFun_zero_singleton_mul (μ + 1) (ν + 1) (-(z / 2) ^ 2)).mul_left
    ((z / 2) ^ n)
  -- The series of `J_n(2z cos θ)` is integrated term by term.
  let t (k : ℕ) : ℂ := (-1) ^ k * z ^ (2 * k + n) / (k ! * (k + n)!)
  have ht (θ : ℝ) : HasSum (fun k ↦ t k * (Real.cos θ : ℂ) ^ (2 * k + n))
      (besselJ n (2 * z * Real.cos θ)) := by
    refine (hasSum_besselJ_natCast n (2 * z * Real.cos θ)).congr_fun fun k ↦ ?_
    rw [mul_assoc 2, mul_div_cancel_left₀ _ two_ne_zero, mul_pow]
    ring
  have htn : Summable fun k ↦ ‖t k‖ := by simpa using (ht 0).summable.norm
  have hR := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := π / 2)
    (F := fun k (θ : ℝ) ↦ t k * (Real.cos θ : ℂ) ^ (2 * k + n) * cos ((μ - ν) * θ))
    (f := fun θ : ℝ ↦ besselJ n (2 * z * Real.cos θ) * cos ((μ - ν) * θ))
    (fun k _ ↦ ‖t k‖ * Real.exp (|(μ - ν).im| * (π / 2)))
    (fun k ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun k ↦ .of_forall fun θ hθ ↦ by
      rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
      gcongr
      · exact mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
      · exact norm_cos_mul_ofReal_le _ hθ)
    (.of_forall fun θ _ ↦ htn.mul_right _) intervalIntegrable_const
    (.of_forall fun θ _ ↦ (ht θ).mul_right _)
  have hint (k : ℕ) : ∫ θ in (0 : ℝ)..π / 2,
      t k * (Real.cos θ : ℂ) ^ (2 * k + n) * cos ((μ - ν) * θ) =
      t k * (π * (2 * k + n)! / 2 ^ (2 * k + n + 1) *
        ((Gamma (μ + 1 + k))⁻¹ * (Gamma (ν + 1 + k))⁻¹)) := by
    simp only [mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_cos_pow_mul_cos]
    push_cast
    rw [← h, show (2 * k + (μ + ν) + (μ - ν)) / 2 + 1 = μ + 1 + k by ring,
      show (2 * k + (μ + ν) - (μ - ν)) / 2 + 1 = ν + 1 + k by ring]
  have hprod : besselJ μ z * besselJ ν z = (z / 2) ^ n *
      (regularizedHGFun 0 {μ + 1} (-(z / 2) ^ 2) * regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2)) := by
    rw [besselJ_def, ← cpow_natCast, ← h, cpow_add _ _ hz2]
    ring
  rw [hprod]
  refine hL.unique ((hR.mul_left (2 / π : ℂ)).congr_fun fun k ↦ ?_)
  rw [hint]
  exact coeff_product_eq h z k

/-- The bound `|J_n(z)| ≤ (|z|/2)ⁿ / n! exp(|z|²/4)` for `n ∈ ℕ` and complex `z`. -/
theorem norm_besselJ_natCast_le (n : ℕ) (z : ℂ) :
    ‖besselJ n z‖ ≤ (‖z‖ / 2) ^ n / n ! * Real.exp ((‖z‖ / 2) ^ 2) := by
  have hexp' : HasSum (fun j : ℕ ↦ ((‖z‖ / 2) ^ 2) ^ j / j !) (Real.exp ((‖z‖ / 2) ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hexp : HasSum (fun j : ℕ ↦ (‖z‖ / 2) ^ n / n ! * (((‖z‖ / 2) ^ 2) ^ j / j !))
      ((‖z‖ / 2) ^ n / n ! * Real.exp ((‖z‖ / 2) ^ 2)) := hexp'.mul_left _
  rw [← (hasSum_besselJ_natCast n z).tsum_eq]
  refine tsum_of_norm_bounded hexp fun j ↦ ?_
  have hn : (n ! : ℝ) ≤ (j + n)! := by exact_mod_cast Nat.factorial_le (Nat.le_add_left n j)
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
    norm_ofNat, norm_mul, norm_natCast, norm_natCast, div_mul_div_comm, ← pow_mul, ← pow_add,
    add_comm n, mul_comm (n ! : ℝ)]
  gcongr

/-- Let `cₖ ∈ ℂ` and `nₖ ∈ ℕ` be such that `∑ |cₖ| |z|^{nₖ} / nₖ!` converges, where `z ≠ 0`. Then
`∑ cₖ J_{(nₖ - ν)/2}(z) J_{(nₖ + ν)/2}(z) = (2/π) ∫₀^{π/2} (∑ cₖ J_{nₖ}(2z cos θ)) cos(νθ) dθ`. -/
theorem hasSum_mul_besselJ_mul_besselJ {c : ℕ → ℂ} {n : ℕ → ℕ} {z : ℂ}
    (hz : z ≠ 0) (hc : Summable fun k ↦ ‖c k‖ * (‖z‖ ^ n k / (n k)!)) (ν : ℂ) :
    HasSum (fun k ↦ c k * (besselJ ((n k - ν) / 2) z * besselJ ((n k + ν) / 2) z))
      (2 / π * ∫ θ in (0 : ℝ)..π / 2,
        (∑' k, c k * besselJ (n k) (2 * z * Real.cos θ)) * cos (ν * θ)) := by
  have hbound (k : ℕ) (θ : ℝ) : ‖c k * besselJ (n k) (2 * z * Real.cos θ)‖ ≤
      ‖c k‖ * (‖z‖ ^ n k / (n k)!) * Real.exp (‖z‖ ^ 2) := by
    have hle : ‖2 * z * Real.cos θ‖ / 2 ≤ ‖z‖ := by
      rw [norm_mul, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, mul_assoc,
        mul_div_cancel_left₀ _ two_ne_zero]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one θ)
    rw [norm_mul, mul_assoc ‖c k‖]
    refine mul_le_mul_of_nonneg_left ((norm_besselJ_natCast_le _ _).trans ?_)
      (norm_nonneg (c k))
    gcongr
  have hcont (k : ℕ) : Continuous fun θ : ℝ ↦ besselJ (n k) (2 * z * Real.cos θ) := by
    have h := (analyticOnNhd_besselJ_int (n k : ℤ)).continuousOn
    rw [Int.cast_natCast, continuousOn_univ] at h
    exact h.comp (by fun_prop)
  have hR := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := π / 2)
    (F := fun k (θ : ℝ) ↦ c k * besselJ (n k) (2 * z * Real.cos θ) * cos (ν * θ))
    (f := fun θ : ℝ ↦ (∑' k, c k * besselJ (n k) (2 * z * Real.cos θ)) * cos (ν * θ))
    (fun k _ ↦ ‖c k‖ * (‖z‖ ^ n k / (n k)!) * Real.exp (‖z‖ ^ 2) * Real.exp (|ν.im| * (π / 2)))
    (fun k ↦ ((continuous_const.mul (hcont k)).mul (by fun_prop)).aestronglyMeasurable)
    (fun k ↦ .of_forall fun θ hθ ↦ by
      rw [norm_mul]
      exact mul_le_mul (hbound k θ) (norm_cos_mul_ofReal_le _ hθ) (norm_nonneg _) (by positivity))
    (.of_forall fun θ _ ↦ (hc.mul_right _).mul_right _) intervalIntegrable_const
    (.of_forall fun θ _ ↦
      ((hc.mul_right _).of_norm_bounded fun k ↦ hbound k θ).hasSum.mul_right _)
  refine (hR.mul_left (2 / π : ℂ)).congr_fun fun k ↦ ?_
  rw [besselJ_mul_besselJ_eq_integral_of_add_eq_natCast (n := n k) (by ring) hz]
  simp only [mul_assoc, intervalIntegral.integral_const_mul]
  rw [show (n k - ν) / 2 - (n k + ν) / 2 = -ν by ring]
  simp only [neg_mul, cos_neg]
  ring

end Complex
