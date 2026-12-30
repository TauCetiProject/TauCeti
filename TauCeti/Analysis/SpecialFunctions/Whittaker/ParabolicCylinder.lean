/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.ParabolicCylinder

/-!
# Weber's parabolic cylinder function as a Whittaker function

The Whittaker forms of the parabolic cylinder cases of Kummer's and Tricomi's functions
(`TauCeti/Analysis/SpecialFunctions/Hypergeometric/Kummer/Tricomi/ParabolicCylinder.lean`). With
Weber's function `U(a, z)` (`TauCeti.parabolicCylinderU`) and principal powers throughout:

* `W_{-a/2,±¼}(z²/2) = 2^{a/2} z^{1/2} U(a, z)` (DLMF 13.18.11);
* `M_{-a/2,-¼}(z²/2) = 2^{a/2-1} Γ(a/2 + ¾) (z/π)^{1/2} (U(a, z) + U(a, -z))` (DLMF 13.18.12);
* `M_{-a/2,¼}(z²/2) = 2^{a/2-2} Γ(a/2 + ¼) (z/π)^{1/2} (U(a, -z) - U(a, z))` (DLMF 13.18.13).

The Whittaker functions carry the principal power `(z²/2)^{½+μ}`, which agrees with
`(z/√2)^{1+2μ}` for `-π/2 < arg z ≤ π/2`, so the identities are stated in that range. At `z = 0`,
which it contains, both sides vanish. The Hermite cases are in
`TauCeti/Analysis/SpecialFunctions/Whittaker/Hermite.lean`.

## Main results

* `Complex.whittakerW_one_fourth_eq_parabolicCylinderU`,
  `Complex.whittakerW_neg_one_fourth_eq_parabolicCylinderU`: DLMF 13.18.11.
* `Complex.parabolicCylinderU_eq_whittakerW`: Weber's function through Whittaker's `W`, the last
  form of DLMF 12.7.14.
* `Complex.whittakerM_neg_one_fourth_eq_parabolicCylinderU`: DLMF 13.18.12.
* `Complex.whittakerM_one_fourth_eq_parabolicCylinderU`: DLMF 13.18.13.

## References

* NIST Digital Library of Mathematical Functions, §13.18(iv), <https://dlmf.nist.gov/13.18.iv>,
  and 12.7.14, <https://dlmf.nist.gov/12.7.E14>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §16.5, p. 347.
* H. Buchholz, *The Confluent Hypergeometric Function*, Springer, 1969, (3.22a,b), p. 39.
-/

public section

open TauCeti
open scoped Real

namespace Complex

/-- `(z²/2)^s = z^{2s} / 2^s` for `z ≠ 0` with `-π/2 < arg z ≤ π/2`: the principal powers in the
Whittaker functions at `z²/2`. -/
private theorem sq_div_two_cpow {z : ℂ} (hz : z ≠ 0) (h₁ : -(π / 2) < arg z)
    (h₂ : arg z ≤ π / 2) (s : ℂ) : (z ^ 2 / 2) ^ s = z ^ (2 * s) * 2 ^ (-s) := by
  rw [cpow_def_of_ne_zero (div_ne_zero (pow_ne_zero 2 hz) two_ne_zero), log_sq_div_two hz h₁ h₂,
    cpow_def_of_ne_zero hz, cpow_def_of_ne_zero two_ne_zero, ← exp_add]
  ring_nf

/-- **DLMF 13.18.11** at `μ = ¼`: `W_{-a/2,¼}(z²/2) = 2^{a/2} z^{1/2} U(a, z)` for
`-π/2 < arg z ≤ π/2`. -/
theorem whittakerW_one_fourth_eq_parabolicCylinderU (a : ℂ) {z : ℂ} (h₁ : -(π / 2) < arg z)
    (h₂ : arg z ≤ π / 2) :
    whittakerW (-(a / 2)) (1 / 4) (z ^ 2 / 2) =
      2 ^ (a / 2) * z ^ (1 / 2 : ℂ) * parabolicCylinderU a z := by
  rcases eq_or_ne z 0 with rfl | hz
  · norm_num [whittakerW_def]
  have h2 : (2 : ℂ) ^ (-(3 / 4) : ℂ) * 2 ^ (a / 2 + 3 / 4) = 2 ^ (a / 2) := by
    rw [← cpow_add _ _ two_ne_zero]
    ring_nf
  have he : exp (-(z ^ 2 / 2) / 2) * exp (z ^ 2 / 4) = 1 := by
    rw [← exp_add, ← exp_zero]
    ring_nf
  have hz' : z ^ (2 * (3 / 4) : ℂ) = z ^ (1 / 2 : ℂ) * z := by
    rw [show (2 * (3 / 4) : ℂ) = 1 / 2 + 1 by norm_num, cpow_add _ _ hz, cpow_one]
  rw [whittakerW_def, show (1 : ℂ) + 2 * (1 / 4) = 3 / 2 by norm_num,
    show (1 / 2 : ℂ) + 1 / 4 - -(a / 2) = a / 2 + 3 / 4 by ring,
    show (1 / 2 : ℂ) + 1 / 4 = 3 / 4 by norm_num, sq_div_two_cpow hz h₁ h₂, hz',
    kummerU_three_halves_eq_parabolicCylinderU a hz h₁ h₂, ← h2]
  rw [mul_div_assoc', div_eq_iff hz]
  linear_combination z ^ (1 / 2 : ℂ) * z * 2 ^ (-(3 / 4) : ℂ) * 2 ^ (a / 2 + 3 / 4) *
    parabolicCylinderU a z * he

/-- **DLMF 13.18.11** at `μ = -¼`: `W_{-a/2,-¼}(z²/2) = 2^{a/2} z^{1/2} U(a, z)` for
`-π/2 < arg z ≤ π/2`. -/
theorem whittakerW_neg_one_fourth_eq_parabolicCylinderU (a : ℂ) {z : ℂ} (h₁ : -(π / 2) < arg z)
    (h₂ : arg z ≤ π / 2) :
    whittakerW (-(a / 2)) (-(1 / 4)) (z ^ 2 / 2) =
      2 ^ (a / 2) * z ^ (1 / 2 : ℂ) * parabolicCylinderU a z := by
  rcases eq_or_ne z 0 with rfl | hz
  · norm_num [whittakerW_def]
  rw [whittakerW_neg _ _ (div_ne_zero (pow_ne_zero 2 hz) two_ne_zero),
    whittakerW_one_fourth_eq_parabolicCylinderU a h₁ h₂]

/-- **Weber's function through Whittaker's `W`** (DLMF 12.7.14, last form):
`U(a, z) = 2^{-a/2} z^{-1/2} W_{-a/2,¼}(z²/2)` for `z ≠ 0` with `-π/2 < arg z ≤ π/2`. -/
theorem parabolicCylinderU_eq_whittakerW (a : ℂ) {z : ℂ} (hz : z ≠ 0) (h₁ : -(π / 2) < arg z)
    (h₂ : arg z ≤ π / 2) :
    parabolicCylinderU a z =
      2 ^ (-(a / 2)) * z ^ (-(1 / 2 : ℂ)) * whittakerW (-(a / 2)) (1 / 4) (z ^ 2 / 2) := by
  have h2 : (2 : ℂ) ^ (a / 2) ≠ 0 := by simp [cpow_eq_zero_iff]
  have hz' : z ^ (1 / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff, hz]
  rw [whittakerW_one_fourth_eq_parabolicCylinderU a h₁ h₂, cpow_neg, cpow_neg]
  field_simp

/-- **DLMF 13.18.12**:
`M_{-a/2,-¼}(z²/2) = 2^{a/2-1} Γ(a/2 + ¾) z^{1/2} (U(a, z) + U(a, -z)) / √π` for
`-π/2 < arg z ≤ π/2` and `a/2 + ¾` not a nonpositive integer. -/
theorem whittakerM_neg_one_fourth_eq_parabolicCylinderU {a : ℂ}
    (ha : ∀ n : ℕ, a / 2 + 3 / 4 ≠ -n) {z : ℂ} (h₁ : -(π / 2) < arg z) (h₂ : arg z ≤ π / 2) :
    whittakerM (-(a / 2)) (-(1 / 4)) (z ^ 2 / 2) =
      2 ^ (a / 2 - 1) * Gamma (a / 2 + 3 / 4) * z ^ (1 / 2 : ℂ) *
        (parabolicCylinderU a z + parabolicCylinderU a (-z)) / √π := by
  rcases eq_or_ne z 0 with rfl | hz
  · norm_num [whittakerM_def]
  have h2 : (2 : ℂ) ^ (-(1 / 4) : ℂ) * 2 ^ (a / 2 - 3 / 4) = 2 ^ (a / 2 - 1) := by
    rw [← cpow_add _ _ two_ne_zero]
    ring_nf
  have he : exp (-(z ^ 2 / 2 / 2)) * exp (z ^ 2 / 4) = 1 := by
    rw [← exp_add, ← exp_zero]
    ring_nf
  have h := Gamma_one_half_mul_regularizedHGFun ha z
  rw [whittakerM_def, show (1 : ℂ) + 2 * -(1 / 4) = 1 / 2 by norm_num,
    show (1 / 2 : ℂ) + -(1 / 4) - -(a / 2) = a / 2 + 1 / 4 by ring,
    show (1 / 2 : ℂ) + -(1 / 4) = 1 / 4 by norm_num, sq_div_two_cpow hz h₁ h₂,
    show (2 * (1 / 4) : ℂ) = 1 / 2 by norm_num, ← h2]
  linear_combination exp (-(z ^ 2 / 2 / 2)) * (z ^ (1 / 2 : ℂ) * 2 ^ (-(1 / 4) : ℂ)) * h +
    2 ^ (-(1 / 4) : ℂ) * 2 ^ (a / 2 - 3 / 4) * Gamma (a / 2 + 3 / 4) * z ^ (1 / 2 : ℂ) *
      (parabolicCylinderU a z + parabolicCylinderU a (-z)) / √π * he

/-- **DLMF 13.18.13**:
`M_{-a/2,¼}(z²/2) = 2^{a/2-2} Γ(a/2 + ¼) z^{1/2} (U(a, -z) - U(a, z)) / √π` for
`-π/2 < arg z ≤ π/2` and `a/2 + ¼` not a nonpositive integer. -/
theorem whittakerM_one_fourth_eq_parabolicCylinderU {a : ℂ}
    (ha : ∀ n : ℕ, a / 2 + 1 / 4 ≠ -n) {z : ℂ} (h₁ : -(π / 2) < arg z) (h₂ : arg z ≤ π / 2) :
    whittakerM (-(a / 2)) (1 / 4) (z ^ 2 / 2) =
      2 ^ (a / 2 - 2) * Gamma (a / 2 + 1 / 4) * z ^ (1 / 2 : ℂ) *
        (parabolicCylinderU a (-z) - parabolicCylinderU a z) / √π := by
  rcases eq_or_ne z 0 with rfl | hz
  · norm_num [whittakerM_def]
  have h2 : (2 : ℂ) ^ (-(3 / 4) : ℂ) * 2 ^ (a / 2 - 5 / 4) = 2 ^ (a / 2 - 2) := by
    rw [← cpow_add _ _ two_ne_zero]
    ring_nf
  have he : exp (-(z ^ 2 / 2 / 2)) * exp (z ^ 2 / 4) = 1 := by
    rw [← exp_add, ← exp_zero]
    ring_nf
  have hz' : z ^ (2 * (3 / 4) : ℂ) = z ^ (1 / 2 : ℂ) * z := by
    rw [show (2 * (3 / 4) : ℂ) = 1 / 2 + 1 by norm_num, cpow_add _ _ hz, cpow_one]
  have h := Gamma_three_halves_mul_regularizedHGFun ha hz
  rw [← div_div, eq_div_iff_mul_eq (by simp [Real.pi_ne_zero, Real.pi_nonneg]),
    eq_div_iff_mul_eq hz] at h
  rw [whittakerM_def, show (1 : ℂ) + 2 * (1 / 4) = 3 / 2 by norm_num,
    show (1 / 2 : ℂ) + 1 / 4 - -(a / 2) = a / 2 + 3 / 4 by ring,
    show (1 / 2 : ℂ) + 1 / 4 = 3 / 4 by norm_num, sq_div_two_cpow hz h₁ h₂, hz', ← h2,
    eq_div_iff_mul_eq (by simp [Real.pi_ne_zero, Real.pi_nonneg])]
  linear_combination exp (-(z ^ 2 / 2 / 2)) * (z ^ (1 / 2 : ℂ) * 2 ^ (-(3 / 4) : ℂ)) * h +
    2 ^ (-(3 / 4) : ℂ) * 2 ^ (a / 2 - 5 / 4) * Gamma (a / 2 + 1 / 4) * z ^ (1 / 2 : ℂ) *
      (parabolicCylinderU a (-z) - parabolicCylinderU a z) * he

end Complex
