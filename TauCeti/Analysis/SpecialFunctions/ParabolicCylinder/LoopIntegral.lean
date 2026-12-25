/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Annulus.HankelLoop
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Hermite
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Recurrences

/-!
# The loop integral of Weber's parabolic cylinder function

Weber's function `U(a, z)` is a loop integral around the origin (DLMF 12.5.5):

`U(a, z) = Γ(½ - a) e^{-z²/4} / (2πi) · ∫_{-∞}^{(0+)} e^{z w - w²/2} w ^ (a - ½) dw`,

for every complex `z` and every `a ≠ ½, 3/2, 5/2, …`. The loop runs from `-∞` along the lower side
of the negative real axis, counterclockwise around the circle `|w| = r`, and back to `-∞` along the
upper side; the value does not depend on `r > 0`. Unlike the Laplace form DLMF 12.5.1, which needs
`Re a > -½`, the loop avoids the singularity of the power at `w = 0`. With `1 / Γ(½ - a)` on the
other side the identity holds for every `a`; at `a = ½, 3/2, …` both sides vanish.

For `Re a > -½` the loop collapses onto the cut, where it is the integral of the Laplace form, and
the reflection formula for `Γ` gives the factor. Integration by parts along the loop is the
recurrence DLMF 12.8.1 for `U`, which carries the identity to all `a`.

## Main results

* `TauCeti.hankelLoopIntegral_cexp_mul_sub_sq_div_two`: the loop integral of `e^{z w - w²/2} w ^ s`
  is `2πi e^{z²/4} / Γ(-s) · U(s + ½, z)`, for all complex `s` and `z`.
* `TauCeti.parabolicCylinderU_eq_loop_integral`: DLMF 12.5.5, with the two rays and the circle
  written out.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.5(ii)](https://dlmf.nist.gov/12.5.ii),
  equation 12.5.5.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §16.6, p. 349.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, 3rd ed., Springer, 1966, §8.1.4, p. 328.
-/

public section

open Complex MeasureTheory Set TauCeti.Complex

open scoped Real

namespace TauCeti

/-- The integrand of the loop integral along the cut, in the form of the Gaussian–Laplace
integrand. -/
private theorem cpow_smul_cexp_neg_eq (s z : ℂ) (t : ℝ) :
    (t : ℂ) ^ s • cexp (z * -t - (-t) ^ 2 / 2) =
      (t : ℂ) ^ (s + 1 - 1) * cexp (-(1 / 2) * (t : ℂ) ^ 2 - z * t) := by
  rw [add_sub_cancel_right, smul_eq_mul]
  ring_nf

/-- The integrand of the loop integral is absolutely integrable along the cut away from the
origin, for every power. -/
private theorem integrableOn_cpow_smul_cexp_neg (s z : ℂ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s • cexp (z * -t - (-t) ^ 2 / 2)) (Ioi r) := by
  simp only [cpow_smul_cexp_neg_eq]
  exact integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_of_pos hr (by norm_num) _ z

/-- The derivative of the entire factor `e^{z w - w²/2}` of the loop integrand. -/
private theorem hasDerivAt_cexp_mul_sub_sq_div_two (z w : ℂ) :
    HasDerivAt (fun w ↦ cexp (z * w - w ^ 2 / 2))
      (z • cexp (z * w - w ^ 2 / 2) + (-1 : ℂ) • w • cexp (z * w - w ^ 2 / 2)) w := by
  have h : HasDerivAt (fun w ↦ z * w - w ^ 2 / 2) (z - w) w := by
    simpa using ((hasDerivAt_id' w).const_mul z).fun_sub ((hasDerivAt_pow 2 w).div_const 2)
  refine h.cexp.congr_deriv ?_
  simp only [smul_eq_mul]
  ring

/-- **The recurrence of the loop integral** in the power, by integration by parts: with
`L_s = ∫_{-∞}^{(0+)} e^{z w - w²/2} w ^ s dw`, `L_{s+1} = z L_s + s L_{s-1}`. -/
private theorem hankelLoopIntegral_cexp_recurrence (s z : ℂ) {r : ℝ} (hr : 0 < r) :
    hankelLoopIntegral (s + 1) (fun w ↦ cexp (z * w - w ^ 2 / 2)) r =
      z * hankelLoopIntegral s (fun w ↦ cexp (z * w - w ^ 2 / 2)) r +
        s * hankelLoopIntegral (s - 1) (fun w ↦ cexp (z * w - w ^ 2 / 2)) r := by
  set F : ℂ → ℂ := fun w ↦ cexp (z * w - w ^ 2 / 2) with hF
  have hd : deriv F = fun w ↦ z • F w + (-1 : ℂ) • w • F w :=
    funext fun w ↦ (hasDerivAt_cexp_mul_sub_sq_div_two z w).deriv
  have hi (s : ℂ) := integrableOn_cpow_smul_cexp_neg s z hr
  have hi₁ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s • z • F (-t)) (Ioi r) :=
    ((hi s).fun_smul z).congr (.of_forall fun t ↦ smul_comm _ _ _)
  have hi₂ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s • (-1 : ℂ) • (-t : ℂ) • F (-t)) (Ioi r) :=
    (hi (s + 1)).congr_fun (fun t (ht : r < t) ↦ by
      simp only [cpow_add _ _ (ofReal_ne_zero.2 (hr.trans ht).ne'), cpow_one, hF, smul_eq_mul]
      ring) measurableSet_Ioi
  have hparts := hankelLoopIntegral_deriv hr (s := s) (F := F) (by fun_prop) (hi s) (by
    simp only [hd, smul_add]
    exact hi₁.add hi₂)
  rw [hd, hankelLoopIntegral_add hr (by fun_prop) (by fun_prop) hi₁ hi₂,
    hankelLoopIntegral_const_smul, hankelLoopIntegral_const_smul,
    ← hankelLoopIntegral_add_one hr] at hparts
  simp only [smul_eq_mul] at hparts
  linear_combination -hparts

/-- `2πi / Γ(-s) = -2i sin(πs) Γ(s + 1)` for `Re s > -1`, including `s = 0, 1, 2, …`, where both
sides vanish. -/
private theorem two_pi_I_mul_inv_Gamma_neg {s : ℂ} (hs : -1 < s.re) :
    2 * π * I * (Gamma (-s))⁻¹ = -2 * I * sin (π * s) * Gamma (s + 1) := by
  have hΓ : Gamma (s + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hrefl := inv_Gamma_mul_inv_Gamma_one_sub (-s)
  rw [sub_neg_eq_add, add_comm 1 s, mul_neg, sin_neg,
    eq_div_iff (ofReal_ne_zero.2 Real.pi_ne_zero)] at hrefl
  linear_combination 2 * I * Gamma (s + 1) * hrefl -
    2 * π * I * (Gamma (-s))⁻¹ * mul_inv_cancel₀ hΓ

/-- The loop integral for `Re s > -1`, collapsed onto the cut and evaluated by the Laplace form. -/
private theorem hankelLoopIntegral_cexp_of_neg_one_lt_re {s : ℂ} (hs : -1 < s.re) (z : ℂ) {r : ℝ}
    (hr : 0 < r) :
    hankelLoopIntegral s (fun w ↦ cexp (z * w - w ^ 2 / 2)) r =
      2 * π * I * cexp (z ^ 2 / 4) * (Gamma (-s))⁻¹ * parabolicCylinderU (s + 1 / 2) z := by
  have hs₁ : 0 < (s + 1).re := by simp; linarith
  rw [hankelLoopIntegral_eq_smul_integral_Ioi hr.le hs (by fun_prop) (by fun_prop) (by
      simp only [cpow_smul_cexp_neg_eq]
      exact integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi (by norm_num) hs₁ z),
    parabolicCylinderU_eq_integral (by simp; linarith) z]
  have hint : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ s • cexp (z * -t - (-t) ^ 2 / 2) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s + 1 / 2 - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2 - z * t) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [add_sub_cancel_right, smul_eq_mul]
    ring_nf
  have hexp : cexp (z ^ 2 / 4) * cexp (-z ^ 2 / 4) = 1 := by
    rw [← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]
  have hΓ := mul_inv_cancel₀ (Gamma_ne_zero_of_re_pos hs₁)
  rw [hint, smul_eq_mul, show 1 / 2 + (s + 1 / 2) = s + 1 by ring,
    div_eq_mul_inv (cexp _)]
  set J := ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s + 1 / 2 - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2 - z * t)
  linear_combination -(cexp (z ^ 2 / 4) * cexp (-z ^ 2 / 4) * (Gamma (s + 1))⁻¹ * J) *
    two_pi_I_mul_inv_Gamma_neg hs +
    2 * I * sin (π * s) * J * (cexp (z ^ 2 / 4) * cexp (-z ^ 2 / 4) * hΓ + hexp)

/-- **The loop integral of Weber's function**, for every power: for all complex `s` and `z` and
every radius `r > 0`,
`∫_{-∞}^{(0+)} e^{z w - w²/2} w ^ s dw = 2πi e^{z²/4} / Γ(-s) · U(s + ½, z)`.
At `s = 0, 1, 2, …` both sides vanish, Mathlib's `(Gamma (-s))⁻¹` being `0` there. -/
theorem hankelLoopIntegral_cexp_mul_sub_sq_div_two (s z : ℂ) {r : ℝ} (hr : 0 < r) :
    hankelLoopIntegral s (fun w ↦ cexp (z * w - w ^ 2 / 2)) r =
      2 * π * I * cexp (z ^ 2 / 4) * (Gamma (-s))⁻¹ * parabolicCylinderU (s + 1 / 2) z := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-1 - s.re)
  induction n generalizing s with
  | zero => exact hankelLoopIntegral_cexp_of_neg_one_lt_re (by norm_num at hn; linarith) z hr
  | succ n ih =>
    push_cast at hn
    rcases eq_or_ne (s + 1) 0 with h0 | h0
    · -- the power `w⁻¹`, where the recurrence degenerates, is Cauchy's formula
      obtain rfl : s = -1 := eq_neg_of_add_eq_zero_left h0
      rw [hankelLoopIntegral_neg_one hr (Differentiable.diffContOnCl (by fun_prop)),
        show (-1 : ℂ) + 1 / 2 = -1 / 2 by norm_num, parabolicCylinderU_neg_one_half]
      have hexp : cexp (z ^ 2 / 4) * cexp (-z ^ 2 / 4) = 1 := by
        rw [← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]
      simp only [neg_neg, Gamma_one, inv_one, smul_eq_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, sub_zero, Complex.exp_zero, mul_one]
      linear_combination -(2 * π * I) * hexp
    · have h₁ := ih (s + 1) (by simp; linarith)
      have h₂ := ih (s + 1 + 1) (by simp; linarith)
      have hrec := hankelLoopIntegral_cexp_recurrence (s + 1) z hr
      have hU := parabolicCylinderU_recurrence (s + 1 + 1 / 2) z
      -- `1 / Γ(-s)` through `1 / Γ(-s - 1)` and `1 / Γ(-s - 2)`
      have hΓ (w : ℂ) : (Gamma (-(w + 1)))⁻¹ = -(w + 1) * (Gamma (-w))⁻¹ := by
        have := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-(w + 1))
        rwa [show -(w + 1) + 1 = -w by ring] at this
      rw [h₁, h₂, add_sub_cancel_right, hΓ (s + 1), hΓ s] at hrec
      rw [show s + 1 + 1 / 2 - 1 = s + 1 / 2 by ring,
        show s + 1 + 1 / 2 + 1 / 2 = s + 1 + 1 by ring,
        show s + 1 + 1 / 2 + 1 = s + 1 + 1 + 1 / 2 by ring] at hU
      refine mul_left_cancel₀ h0 ?_
      linear_combination (s + 1) * (2 * π * I * cexp (z ^ 2 / 4) * (Gamma (-s))⁻¹) * hU - hrec

/-- **The loop integral** DLMF 12.5.5 of Weber's function: for every complex `z`, every
`a ≠ ½, 3/2, 5/2, …` and every radius `r > 0`, `U(a, z)` is `Γ(½ - a) e^{-z²/4} / (2πi)` times the
integral of `e^{z w - w²/2} w ^ (a - ½)` along the loop from `-∞` to `-r` on the lower side of the
negative real axis, counterclockwise around `|w| = r`, and back to `-∞` on the upper side. The power
is continuous along the loop: its phase is `e^{∓ i π (a - ½)}` on the lower and the upper ray, which
are combined into the first integral, and `e^{i θ (a - ½)}` at the angle `θ ∈ [-π, π]` of the
circle. -/
theorem parabolicCylinderU_eq_loop_integral {a : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1 / 2) (z : ℂ) {r : ℝ}
    (hr : 0 < r) :
    parabolicCylinderU a z = Gamma (1 / 2 - a) * cexp (-z ^ 2 / 4) / (2 * π * I) *
      ((cexp (-(π * (a - 1 / 2) * I)) - cexp (π * (a - 1 / 2) * I)) *
          (∫ s in Ioi r, (s : ℂ) ^ (a - 1 / 2) * cexp (-z * s - (s : ℂ) ^ 2 / 2)) +
        ∫ θ in -π..π, (r : ℂ) ^ (a - 1 / 2) * cexp ((a - 1 / 2) * θ * I) *
          (r * cexp (θ * I) * I) *
            cexp (z * (r * cexp (θ * I)) - (r * cexp (θ * I)) ^ 2 / 2)) := by
  have h := hankelLoopIntegral_cexp_mul_sub_sq_div_two (a - 1 / 2) z hr
  rw [hankelLoopIntegral_eq_add_intervalIntegral hr, neg_sub, sub_add_cancel] at h
  simp only [smul_eq_mul, neg_sq, mul_neg, ← neg_mul z] at h
  rw [h]
  have hΓ : Gamma (1 / 2 - a) ≠ 0 := Gamma_ne_zero fun n hn ↦ ha n (by linear_combination -hn)
  have hexp : cexp (-z ^ 2 / 4) * cexp (z ^ 2 / 4) = 1 := by
    rw [← Complex.exp_add, neg_div, neg_add_cancel, Complex.exp_zero]
  rw [div_mul_eq_mul_div, eq_div_iff two_pi_I_ne_zero]
  linear_combination -(2 * π * I * parabolicCylinderU a z) *
    (Gamma (1 / 2 - a) * (Gamma (1 / 2 - a))⁻¹ * hexp + mul_inv_cancel₀ hΓ)

end TauCeti
