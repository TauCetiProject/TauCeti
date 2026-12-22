/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Basic
public import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The Anger and Weber functions of order `±½`

At the orders `±½` the Anger and Weber functions are combinations of Fresnel integrals
(DLMF 11.10.19–11.10.21): for every complex `z`,

`𝐉_{−1/2}(z) = 𝐄_{1/2}(z)`,  `𝐉_{1/2}(z) = −𝐄_{−1/2}(z)`,

and for `z ≠ 0`, with `w = (2z/π)^{1/2}`, the Fresnel integrals `C = TauCeti.fresnelC` and
`S = TauCeti.fresnelS`, and principal powers,

`𝐉_{−1/2}(z) = (πz/2)^{−1/2} ((C(w) + S(w)) cos z − (C(w) − S(w)) sin z)`,
`𝐉_{1/2}(z) = (πz/2)^{−1/2} ((C(w) + S(w)) sin z + (C(w) − S(w)) cos z)`.

The formulas hold on both sides of the branch cut and on the cut itself. At `z = 0` they fail:
the right-hand sides are `0` by the convention `0^{−1/2} = 0`, and `𝐉_{±1/2}(0) = 2/π`.

With `z = πw²/2` both sides, multiplied by `πw/2`, are entire functions of `w`. The derivatives of
`(πw/2) (𝐉_{1/2}(z) cos z − 𝐉_{−1/2}(z) sin z)` and of
`(πw/2) (𝐉_{1/2}(z) sin z + 𝐉_{−1/2}(z) cos z)` are `cos z − sin z` and `cos z + sin z`, by the
recurrences of the Anger function, so these functions are `C(w) − S(w)` and `C(w) + S(w)`.

## Main results

* `Complex.angerJ_neg_one_half_eq_weberE`, `Complex.angerJ_one_half_eq_neg_weberE`: the Anger and
  Weber functions of order `±½` agree up to sign.
* `Complex.angerJ_neg_half`: DLMF 11.10.19.
* `Complex.angerJ_half`: DLMF 11.10.20.

## References

* *NIST Digital Library of Mathematical Functions*, [§11.10(v)](https://dlmf.nist.gov/11.10.v),
  equations 11.10.19–11.10.21.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Springer, 1966, §3.10.4, p. 119.

The statements and the use of the weighted derivatives of `𝐉_{±1/2}` follow
`DLMF/Struve/AngerWeber/LommelSpecialValues.lean` (`anger_weber_half`,
`angerJ_neg_one_half_eq_fresnel`, `angerJ_one_half_eq_fresnel`) of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>). The proof here works with entire functions of `w` in
place of analytic continuation from the positive axis.
-/

public section

open TauCeti
open scoped Real

namespace Complex

/-! ### Anger and Weber functions of opposite half order -/

private theorem cos_pi_mul_one_half : cos (π * (1 / 2)) = 0 := by
  rw [mul_one_div, cos_pi_div_two]

private theorem sin_pi_mul_one_half : sin (π * (1 / 2)) = 1 := by
  rw [mul_one_div, sin_pi_div_two]

/-- `𝐉_{−1/2}(z) = 𝐄_{1/2}(z)` for every complex `z` (DLMF 11.10.19, first equality). -/
theorem angerJ_neg_one_half_eq_weberE (z : ℂ) : angerJ (-1 / 2) z = weberE (1 / 2) z := by
  rw [neg_div, angerJ_neg, cos_pi_mul_one_half, sin_pi_mul_one_half, zero_mul, zero_add, one_mul]

/-- `𝐉_{1/2}(z) = −𝐄_{−1/2}(z)` for every complex `z` (DLMF 11.10.20, first equality). -/
theorem angerJ_one_half_eq_neg_weberE (z : ℂ) : angerJ (1 / 2) z = -weberE (-1 / 2) z := by
  rw [neg_div, weberE_neg, cos_pi_mul_one_half, sin_pi_mul_one_half, zero_mul, zero_sub, one_mul,
    neg_neg]

/-! ### The Fresnel form in the variable `w` with `z = πw²/2` -/

/-- `z 𝐉_{1/2}′(z) + 𝐉_{1/2}(z)/2 = z 𝐉_{−1/2}(z) + 1/π`. -/
private theorem mul_deriv_angerJ_one_half (z : ℂ) :
    z * deriv (angerJ (1 / 2)) z + angerJ (1 / 2) z / 2 = z * angerJ (-1 / 2) z + 1 / π := by
  have h₁ := two_mul_deriv_angerJ (1 / 2) z
  have h₂ := two_mul_self_mul_angerJ (1 / 2) z
  rw [sin_pi_mul_one_half] at h₂
  rw [show (1 / 2 : ℂ) - 1 = -1 / 2 by norm_num] at h₁ h₂
  linear_combination z / 2 * h₁ + h₂ / 2

/-- `z 𝐉_{−1/2}′(z) + 𝐉_{−1/2}(z)/2 = −z 𝐉_{1/2}(z) + 1/π`. -/
private theorem mul_deriv_angerJ_neg_one_half (z : ℂ) :
    z * deriv (angerJ (-1 / 2)) z + angerJ (-1 / 2) z / 2 = -(z * angerJ (1 / 2) z) + 1 / π := by
  have h₁ := two_mul_deriv_angerJ (-1 / 2) z
  have h₂ := two_mul_self_mul_angerJ (-1 / 2) z
  rw [show (π : ℂ) * (-1 / 2) = -(π * (1 / 2)) by ring, sin_neg, sin_pi_mul_one_half] at h₂
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num] at h₁ h₂
  linear_combination z / 2 * h₁ - h₂ / 2

/-- The derivative of the Fresnel phase `z = πw²/2` is `πw`. -/
private theorem hasDerivAt_phase (w : ℂ) : HasDerivAt (fun w : ℂ => π * w ^ 2 / 2) (π * w) w := by
  refine (((hasDerivAt_pow 2 w).const_mul (π : ℂ)).div_const 2).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- The derivative of `(πw/2) 𝐉_ν(πw²/2)` from the recurrence `h` for `z 𝐉_ν′(z) + 𝐉_ν(z)/2` at
`z = πw²/2`. It is used for `ν = ±½`, with `c = ±1` and `J = 𝐉_{∓1/2}(z)`. -/
private theorem hasDerivAt_mul_angerJ_comp_sq {ν c J : ℂ} {w : ℂ}
    (h : π * w ^ 2 / 2 * deriv (angerJ ν) (π * w ^ 2 / 2) + angerJ ν (π * w ^ 2 / 2) / 2 =
      c * (π * w ^ 2 / 2 * J) + 1 / π) :
    HasDerivAt (fun w : ℂ => π * w / 2 * angerJ ν (π * w ^ 2 / 2))
      (1 + c * (π * w * (π * w / 2 * J))) w := by
  have hl : HasDerivAt (fun w : ℂ => π * w / 2) (π / 2) w := by
    simpa only [id, mul_one] using ((hasDerivAt_id w).const_mul (π : ℂ)).div_const 2
  have hJ := (hasDerivAt_angerJ ν (π * w ^ 2 / 2)).differentiableAt.hasDerivAt.comp w
    (hasDerivAt_phase w)
  refine (hl.mul hJ).congr_deriv ?_
  have hπ : (π : ℂ) * (1 / π) = 1 := mul_one_div_cancel (ofReal_ne_zero.2 Real.pi_ne_zero)
  simp only [Function.comp_apply]
  linear_combination π * h + hπ

/-- The two combinations of `(πw/2) 𝐉_{±1/2}(z)`, `z = πw²/2`, that are Fresnel integrals. -/
private theorem angerJ_half_combinations (w : ℂ) :
    π * w / 2 * angerJ (1 / 2) (π * w ^ 2 / 2) * cos (π * w ^ 2 / 2) -
        π * w / 2 * angerJ (-1 / 2) (π * w ^ 2 / 2) * sin (π * w ^ 2 / 2) =
      fresnelC w - fresnelS w ∧
    π * w / 2 * angerJ (1 / 2) (π * w ^ 2 / 2) * sin (π * w ^ 2 / 2) +
        π * w / 2 * angerJ (-1 / 2) (π * w ^ 2 / 2) * cos (π * w ^ 2 / 2) =
      fresnelC w + fresnelS w := by
  have hp (w : ℂ) := hasDerivAt_mul_angerJ_comp_sq (ν := 1 / 2) (c := 1) (w := w)
    (by rw [one_mul]; exact mul_deriv_angerJ_one_half _)
  have hm (w : ℂ) := hasDerivAt_mul_angerJ_comp_sq (ν := -1 / 2) (c := -1) (w := w)
    (by rw [neg_one_mul]; exact mul_deriv_angerJ_neg_one_half _)
  have hs (w : ℂ) := (hasDerivAt_phase w).csin
  have hc (w : ℂ) := (hasDerivAt_phase w).ccos
  have hzero {f : ℂ → ℂ} (hf : ∀ w, HasDerivAt f 0 w) (h0 : f 0 = 0) (w : ℂ) : f w = 0 :=
    (is_const_of_deriv_eq_zero (fun w => (hf w).differentiableAt) (fun w => (hf w).deriv) w 0).trans
      h0
  constructor
  · refine sub_eq_zero.1 (hzero (fun w => ((((hp w).mul (hc w)).sub ((hm w).mul (hs w))).sub
      ((hasDerivAt_fresnelC w).sub (hasDerivAt_fresnelS w))).congr_deriv ?_) (by simp) w)
    ring
  · refine sub_eq_zero.1 (hzero (fun w => ((((hp w).mul (hs w)).add ((hm w).mul (hc w))).sub
      ((hasDerivAt_fresnelC w).add (hasDerivAt_fresnelS w))).congr_deriv ?_) (by simp) w)
    ring

/-! ### The principal branch -/

/-- With `w = (2z/π)^{1/2}`, one has `πw²/2 = z` and `(πz/2)^{−1/2} = (πw/2)⁻¹`, for every `z`. -/
private theorem pi_mul_div_two_cpow (z : ℂ) :
    π * ((2 * z / π) ^ (1 / 2 : ℂ)) ^ 2 / 2 = z ∧
      (π * z / 2) ^ (-1 / 2 : ℂ) = (π * (2 * z / π) ^ (1 / 2 : ℂ) / 2)⁻¹ := by
  have hπ : (π : ℂ) ≠ 0 := (ofReal_ne_zero.2 Real.pi_ne_zero)
  constructor
  · rw [one_div, cpow_ofNat_inv_pow]
    field_simp
  · have ha : (0 : ℝ) ≤ (π / 2) ^ 2 := sq_nonneg _
    have hbase : π * z / 2 = (((π / 2) ^ 2 : ℝ) : ℂ) * (2 * z / π) := by
      push_cast
      field_simp
    have hsqrt : (((π / 2) ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = π / 2 := by
      have h : (((π / 2) ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = ((π / 2 : ℝ) : ℂ) := by
        rw [← ofReal_cpow ha, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
      simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using h
    rw [neg_div, cpow_neg, hbase, ofReal_mul_cpow ha, hsqrt, div_mul_eq_mul_div]

/-- The factor `πw/2` with `w = (2z/π)^{1/2}` vanishes only at `z = 0`. -/
private theorem pi_mul_cpow_div_two_ne_zero {z : ℂ} (hz : z ≠ 0) :
    π * (2 * z / π) ^ (1 / 2 : ℂ) / 2 ≠ 0 := by
  have hπ : (π : ℂ) ≠ 0 := (ofReal_ne_zero.2 Real.pi_ne_zero)
  exact div_ne_zero (mul_ne_zero hπ (cpow_ne_zero_iff.2
    (Or.inl (div_ne_zero (mul_ne_zero two_ne_zero hz) hπ)))) two_ne_zero

/-- **DLMF 11.10.19**: for `z ≠ 0` and `w = (2z/π)^{1/2}`,
`𝐉_{−1/2}(z) = (πz/2)^{−1/2} ((C(w) + S(w)) cos z − (C(w) − S(w)) sin z)`, with principal powers.
At `z = 0` the right-hand side is `0` and `𝐉_{−1/2}(0) = 2/π`. -/
theorem angerJ_neg_half {z : ℂ} (hz : z ≠ 0) :
    angerJ (-1 / 2) z = (π * z / 2) ^ (-1 / 2 : ℂ) *
      ((fresnelC ((2 * z / π) ^ (1 / 2 : ℂ)) + fresnelS ((2 * z / π) ^ (1 / 2 : ℂ))) * cos z -
        (fresnelC ((2 * z / π) ^ (1 / 2 : ℂ)) - fresnelS ((2 * z / π) ^ (1 / 2 : ℂ))) *
          sin z) := by
  obtain ⟨hw, hp⟩ := pi_mul_div_two_cpow z
  obtain ⟨h₁, h₂⟩ := angerJ_half_combinations ((2 * z / π) ^ (1 / 2 : ℂ))
  rw [hw] at h₁ h₂
  rw [hp, eq_inv_mul_iff_mul_eq₀ (pi_mul_cpow_div_two_ne_zero hz)]
  linear_combination cos z * h₂ - sin z * h₁ -
    π * (2 * z / π) ^ (1 / 2 : ℂ) / 2 * angerJ (-1 / 2) z * sin_sq_add_cos_sq z

/-- **DLMF 11.10.20**: for `z ≠ 0` and `w = (2z/π)^{1/2}`,
`𝐉_{1/2}(z) = (πz/2)^{−1/2} ((C(w) + S(w)) sin z + (C(w) − S(w)) cos z)`, with principal powers.
At `z = 0` the right-hand side is `0` and `𝐉_{1/2}(0) = 2/π`. -/
theorem angerJ_half {z : ℂ} (hz : z ≠ 0) :
    angerJ (1 / 2) z = (π * z / 2) ^ (-1 / 2 : ℂ) *
      ((fresnelC ((2 * z / π) ^ (1 / 2 : ℂ)) + fresnelS ((2 * z / π) ^ (1 / 2 : ℂ))) * sin z +
        (fresnelC ((2 * z / π) ^ (1 / 2 : ℂ)) - fresnelS ((2 * z / π) ^ (1 / 2 : ℂ))) *
          cos z) := by
  obtain ⟨hw, hp⟩ := pi_mul_div_two_cpow z
  obtain ⟨h₁, h₂⟩ := angerJ_half_combinations ((2 * z / π) ^ (1 / 2 : ℂ))
  rw [hw] at h₁ h₂
  rw [hp, eq_inv_mul_iff_mul_eq₀ (pi_mul_cpow_div_two_ne_zero hz)]
  linear_combination sin z * h₂ + cos z * h₁ -
    π * (2 * z / π) ^ (1 / 2 : ℂ) / 2 * angerJ (1 / 2) z * sin_sq_add_cos_sq z

end Complex
