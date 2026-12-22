/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Addition
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.LogDeriv
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Derivatives of Jacobi's theta functions at `z = 0`

With the nome `q = e^{iπτ}` and `0 < Im τ`, the ratios of the first nonvanishing higher
derivatives of the four theta functions at `z = 0` are Lambert-type series in `q`
(DLMF 20.4.8–20.4.11):

  `θ₁′′′(0)/θ₁′(0) = -1 + 24 ∑_{n ≥ 1} q^{2n} / (1 - q^{2n})²`,
  `θ₂′′(0)/θ₂(0) = -1 - 8 ∑_{n ≥ 1} q^{2n} / (1 + q^{2n})²`,
  `θ₃′′(0)/θ₃(0) = -8 ∑_{n ≥ 1} q^{2n-1} / (1 + q^{2n-1})²`,
  `θ₄′′(0)/θ₄(0) = 8 ∑_{n ≥ 1} q^{2n-1} / (1 - q^{2n-1})²`,

and they satisfy `θ₁′′′(0)/θ₁′(0) = θ₂′′(0)/θ₂(0) + θ₃′′(0)/θ₃(0) + θ₄′′(0)/θ₄(0)` (DLMF 20.4.12).

Each theta function is an elementary factor (`sin z`, `cos z` or `1`) times a constant times a
cosine product `F(z) = ∏_{k ≥ 0} (1 - 2 b Qᵏ cos 2z + b² Q²ᵏ)`
(`TauCeti.jacobiThetaOne_eq_mul_sin_mul_tprod_cos`, …). Differentiating the series of the
logarithmic derivative of `F` (`TauCeti.hasSumLocallyUniformlyOn_logDeriv_tprod_cos`) term by term
at `0` gives `F′′(0)/F(0) = 8 ∑_{k ≥ 0} b Qᵏ / (1 - b Qᵏ)²`, and the product rule gives the four
series. The relation between the four ratios follows from the series, since
`x / (1 - x)² - x / (1 + x)² = 4 x² / (1 - x²)²`.

## Main results

* `TauCeti.hasSum_iteratedDeriv_two_tprod_cos_div`: the series of `F′′(0)/F(0)` for the cosine
  product `F`.
* `TauCeti.hasSum_iteratedDeriv_three_jacobiThetaOne`,
  `TauCeti.hasSum_iteratedDeriv_two_jacobiThetaTwo`,
  `TauCeti.hasSum_iteratedDeriv_two_jacobiThetaThree`,
  `TauCeti.hasSum_iteratedDeriv_two_jacobiThetaFour`: the four series.
* `TauCeti.iteratedDeriv_three_jacobiThetaOne_div_deriv_eq_add`: the relation between the four
  ratios.
* `TauCeti.iteratedDeriv_two_jacobiThetaFour_div_sub_iteratedDeriv_two_jacobiThetaThree_div`,
  `TauCeti.iteratedDeriv_two_jacobiThetaTwo_div_sub_iteratedDeriv_two_jacobiThetaThree_div`:
  `θ₄′′(0)/θ₄(0) - θ₃′′(0)/θ₃(0) = θ₂(0)⁴` and `θ₂′′(0)/θ₂(0) - θ₃′′(0)/θ₃(0) = -θ₄(0)⁴`, from the
  addition formulas.
* `TauCeti.jacobiThetaThree_mul_iteratedDeriv_four_sub_three_mul_sq_eq`:
  `θ₃(0) θ₃⁽⁴⁾(0) - 3 θ₃′′(0)² = 2 θ₃(0)² θ₂(0)⁴ θ₄(0)⁴`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §21.41, pp. 470–471.
* D. F. Lawden, *Elliptic Functions and Applications*, Applied Mathematical Sciences 80,
  Springer, 1989, Ch. 1, Ex. 13–14, pp. 22–23.
* NIST *Digital Library of Mathematical Functions*, §20.4(ii), 20.4.8–20.4.12.

The proofs of the four series are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Theta/ZeroValues.lean`
(`hasSum_iteratedDeriv_two_thetaCosProduct_div`, `jacobiThetaOne_third_deriv_ratio`,
`jacobiThetaTwo_second_deriv_ratio`, `jacobiThetaThree_second_deriv_ratio`,
`jacobiThetaFour_second_deriv_ratio`), with the cosine products of
`TauCeti.Analysis.SpecialFunctions.JacobiTheta.LogDeriv` in place of the source's.
-/

public section

open Complex Set Filter
open scoped Real Topology

namespace TauCeti

/-! ### The cosine product -/

section CosProduct

variable {b Q : ℂ}

/-- The derivative at `0` of a term of the logarithmic derivative of the cosine product. -/
private theorem hasDerivAt_four_mul_mul_sin_div_zero {c : ℂ} (hc : c ≠ 1) :
    HasDerivAt (fun w ↦ 4 * c * sin (2 * w) / (1 - 2 * c * cos (2 * w) + c ^ 2))
      (8 * c / (1 - c) ^ 2) 0 := by
  have h2 := (hasDerivAt_id' (0 : ℂ)).const_mul 2
  have hN := h2.csin.const_mul (4 * c)
  have hD := ((h2.ccos.const_mul (2 * c)).const_sub 1).add_const (c ^ 2)
  have hc' : 1 - c ≠ 0 := sub_ne_zero.2 hc.symm
  have e : 1 - 2 * c * cos (2 * 0) + c ^ 2 = (1 - c) ^ 2 := by
    rw [mul_zero, cos_zero]
    ring
  convert hN.div hD (e ▸ pow_ne_zero 2 hc') using 1
  rw [e, mul_zero, sin_zero, cos_zero]
  field_simp
  ring

/-- The value at `0` of the cosine product. -/
private theorem tprod_cos_zero (b Q : ℂ) :
    ∏' k : ℕ, (1 - 2 * (b * Q ^ k) * cos (2 * 0) + (b * Q ^ k) ^ 2) =
      ∏' k : ℕ, (1 - b * Q ^ k) ^ 2 :=
  tprod_congr fun k ↦ by
    rw [mul_zero, cos_zero]
    ring

/-- **The second derivative of the cosine product at `0`**: for `‖Q‖ < 1` and `b Qᵏ ≠ 1` for all
`k`, the cosine product `F(z) = ∏_{k ≥ 0} (1 - 2 b Qᵏ cos 2z + b² Q²ᵏ)` satisfies
`F′′(0)/F(0) = 8 ∑_{k ≥ 0} b Qᵏ / (1 - b Qᵏ)²`, where `F(0) = ∏_{k ≥ 0} (1 - b Qᵏ)²`. -/
theorem hasSum_iteratedDeriv_two_tprod_cos_div (hQ : ‖Q‖ < 1) (h : ∀ k : ℕ, b * Q ^ k ≠ 1) :
    HasSum (fun k : ℕ ↦ 8 * (b * Q ^ k) / (1 - b * Q ^ k) ^ 2)
      (iteratedDeriv 2
          (fun w ↦ ∏' k : ℕ, (1 - 2 * (b * Q ^ k) * cos (2 * w) + (b * Q ^ k) ^ 2)) 0 /
        ∏' k : ℕ, (1 - b * Q ^ k) ^ 2) := by
  set F : ℂ → ℂ := fun w ↦ ∏' k : ℕ, (1 - 2 * (b * Q ^ k) * cos (2 * w) + (b * Q ^ k) ^ 2)
    with hF
  have hFd : Differentiable ℂ F := differentiable_tprod_cos hQ
  have hF0 : F 0 ≠ 0 := tprod_cos_ne_zero hQ fun k ↦ by
    rw [mul_zero, cos_zero, show 1 - 2 * (b * Q ^ k) * 1 + (b * Q ^ k) ^ 2 = (1 - b * Q ^ k) ^ 2 by
      ring]
    exact pow_ne_zero 2 (sub_ne_zero.2 (h k).symm)
  have hVo : IsOpen {z | F z ≠ 0} := isOpen_ne_fun hFd.continuous continuous_const
  have hV : ∀ k : ℕ, ∀ z ∈ {z | F z ≠ 0},
      1 - 2 * (b * Q ^ k) * cos (2 * z) + (b * Q ^ k) ^ 2 ≠ 0 :=
    fun k z hz hk ↦ hz (tprod_of_exists_eq_zero ⟨k, hk⟩)
  -- Termwise differentiation of the series of the logarithmic derivative.
  have hS := ((hasSumLocallyUniformlyOn_logDeriv_tprod_cos hQ hV).deriv hVo fun k ↦
    .div (by fun_prop) (by fun_prop) (hV k)).hasSum (mem_ofPred.2 hF0)
  -- `F′ = F · (F′/F)` near `0`, and `F′(0) = 0` since `F` is even.
  have hev : deriv F =ᶠ[𝓝 0] fun w ↦ F w * logDeriv F w := by
    filter_upwards [hVo.mem_nhds (mem_ofPred.2 hF0)] with w hw
    rw [logDeriv_apply, mul_div_cancel₀ _ hw]
  have hF' : deriv F 0 = 0 :=
    Function.Even.deriv_zero fun w ↦ by simp only [hF, mul_neg, cos_neg]
  have h2 : iteratedDeriv 2 F 0 = F 0 * deriv (logDeriv F) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      deriv_fun_mul (hFd 0) ((hFd.analyticAt 0).logDeriv hF0).differentiableAt, hF', zero_mul,
      zero_add]
  rw [← tprod_cos_zero, h2, mul_div_cancel_left₀ _ hF0]
  exact hS.congr_fun fun k ↦ (hasDerivAt_four_mul_mul_sin_div_zero (h k)).deriv.symm

/-- The series of `F′′(0)/F(0)` for the cosine product `F`, with `F(0) ≠ 0` as hypothesis. -/
private theorem hasSum_iteratedDeriv_two_tprod_cos_div_of_ne_zero (hQ : ‖Q‖ < 1)
    (h0 : ∏' k : ℕ, (1 - 2 * (b * Q ^ k) * cos (2 * 0) + (b * Q ^ k) ^ 2) ≠ 0) :
    HasSum (fun k : ℕ ↦ 8 * (b * Q ^ k) / (1 - b * Q ^ k) ^ 2)
      (iteratedDeriv 2
          (fun w ↦ ∏' k : ℕ, (1 - 2 * (b * Q ^ k) * cos (2 * w) + (b * Q ^ k) ^ 2)) 0 /
        ∏' k : ℕ, (1 - 2 * (b * Q ^ k) * cos (2 * 0) + (b * Q ^ k) ^ 2)) := by
  rw [tprod_cos_zero] at h0 ⊢
  exact hasSum_iteratedDeriv_two_tprod_cos_div hQ fun k hk ↦ h0 <|
    tprod_of_exists_eq_zero ⟨k, by rw [hk, sub_self, zero_pow two_ne_zero]⟩

end CosProduct

/-! ### The product rule at `0` -/

section ProductRule

variable {F : ℂ → ℂ} {C : ℂ}

/-- For `g(w) = C cos w · F(w)`: `g′′(0) / (C F(0)) + 1 = F′′(0)/F(0)`. -/
private theorem iteratedDeriv_two_mul_cos_mul_div_add_one (hF : ContDiffAt ℂ 2 F 0) (hC : C ≠ 0)
    (hF0 : F 0 ≠ 0) :
    iteratedDeriv 2 (fun w ↦ C * (cos w * F w)) 0 / (C * F 0) + 1 =
      iteratedDeriv 2 F 0 / F 0 := by
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_two_fun_mul contDiff_cos.contDiffAt hF]
  simp only [iteratedDeriv_add_one_cos, iteratedDeriv_one, Complex.deriv_sin, Pi.neg_apply,
    cos_zero, neg_mul, one_mul, deriv_cos', sin_zero, neg_zero, zero_mul, mul_zero, add_zero]
  field_simp
  ring

/-- For `g(w) = C sin w · F(w)`: `g′′′(0) / g′(0) + 1 = 3 F′′(0)/F(0)`. -/
private theorem iteratedDeriv_three_mul_sin_mul_div_add_one (hF : ContDiffAt ℂ 3 F 0)
    (hC : C ≠ 0) (hF0 : F 0 ≠ 0) :
    iteratedDeriv 3 (fun w ↦ C * (sin w * F w)) 0 / deriv (fun w ↦ C * (sin w * F w)) 0 + 1 =
      3 * (iteratedDeriv 2 F 0 / F 0) := by
  rw [deriv_const_mul_field, deriv_fun_mul differentiableAt_sin (hF.differentiableAt (by simp)),
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul contDiff_sin.contDiffAt hF]
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.choose_zero_right, Nat.cast_one, iteratedDeriv_zero, sin_zero, mul_zero, tsub_zero,
    zero_mul, Nat.choose_one_right, Nat.cast_ofNat, iteratedDeriv_one, Complex.deriv_sin, cos_zero,
    mul_one, Nat.add_one_sub_one, zero_add, Nat.choose_succ_self_right, iteratedDeriv_add_one_sin,
    deriv_cos', neg_zero, Nat.reduceSub, add_zero, Nat.choose_self, iteratedDeriv_add_one_cos,
    Pi.neg_apply, mul_neg, tsub_self, neg_mul, one_mul]
  field_simp
  ring

end ProductRule

/-! ### The theta functions -/

section Theta

variable {τ : ℂ}

/-- **The third derivative of `θ₁` at `0`** (DLMF 20.4.8): for `0 < τ.im`, with `q = e^{iπτ}`,
`θ₁′′′(0|τ)/θ₁′(0|τ) = -1 + 24 ∑_{n ≥ 1} q^{2n} / (1 - q^{2n})²`. -/
theorem hasSum_iteratedDeriv_three_jacobiThetaOne (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ 24 * cexp (π * I * τ) ^ (2 * n + 2) /
        (1 - cexp (π * I * τ) ^ (2 * n + 2)) ^ 2)
      (iteratedDeriv 3 (fun z ↦ jacobiThetaOne z τ) 0 /
        deriv (fun z ↦ jacobiThetaOne z τ) 0 + 1) := by
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  have hg := jacobiThetaOne_eq_mul_sin_mul_tprod_cos hτ
  have h0 := deriv_jacobiThetaOne_zero_ne_zero hτ
  have hFd := differentiable_tprod_cos (b := cexp (π * I * τ) ^ 2) hq2
  rw [funext hg, deriv_const_mul_field, deriv_fun_mul differentiableAt_sin (hFd 0),
    Complex.deriv_sin, cos_zero, sin_zero, one_mul, zero_mul, add_zero] at h0
  rw [funext hg, iteratedDeriv_three_mul_sin_mul_div_add_one hFd.contDiff.contDiffAt
    (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
  refine ((hasSum_iteratedDeriv_two_tprod_cos_div_of_ne_zero hq2
    (right_ne_zero_of_mul h0)).mul_left 3).congr_fun fun n ↦ ?_
  rw [show cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ n = cexp (π * I * τ) ^ (2 * n + 2) by
    ring]
  ring

/-- **The second derivative of `θ₂` at `0`** (DLMF 20.4.9): for `0 < τ.im`, with `q = e^{iπτ}`,
`θ₂′′(0|τ)/θ₂(0|τ) = -1 - 8 ∑_{n ≥ 1} q^{2n} / (1 + q^{2n})²`. -/
theorem hasSum_iteratedDeriv_two_jacobiThetaTwo (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ -8 * cexp (π * I * τ) ^ (2 * n + 2) /
        (1 + cexp (π * I * τ) ^ (2 * n + 2)) ^ 2)
      (iteratedDeriv 2 (fun z ↦ jacobiThetaTwo z τ) 0 / jacobiThetaTwo 0 τ + 1) := by
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  have hg := jacobiThetaTwo_eq_mul_cos_mul_tprod_cos hτ
  have h0 := jacobiThetaTwo_zero_ne_zero hτ
  rw [hg, cos_zero, one_mul] at h0
  rw [funext hg, hg 0, cos_zero, one_mul, iteratedDeriv_two_mul_cos_mul_div_add_one
    (differentiable_tprod_cos hq2).contDiff.contDiffAt (left_ne_zero_of_mul h0)
    (right_ne_zero_of_mul h0)]
  refine (hasSum_iteratedDeriv_two_tprod_cos_div_of_ne_zero hq2
    (right_ne_zero_of_mul h0)).congr_fun fun n ↦ ?_
  rw [show -cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ n =
    -cexp (π * I * τ) ^ (2 * n + 2) by ring]
  ring

/-- **The second derivative of `θ₃` at `0`** (DLMF 20.4.10): for `0 < τ.im`, with `q = e^{iπτ}`,
`θ₃′′(0|τ)/θ₃(0|τ) = -8 ∑_{n ≥ 1} q^{2n-1} / (1 + q^{2n-1})²`. -/
theorem hasSum_iteratedDeriv_two_jacobiThetaThree (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ -8 * cexp (π * I * τ) ^ (2 * n + 1) /
        (1 + cexp (π * I * τ) ^ (2 * n + 1)) ^ 2)
      (iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 / jacobiThetaThree 0 τ) := by
  have hg := jacobiThetaThree_eq_mul_tprod_cos hτ
  have h0 := jacobiThetaThree_zero_ne_zero hτ
  rw [hg] at h0
  rw [funext hg, hg 0, iteratedDeriv_const_mul_field, mul_div_mul_left _ _ (left_ne_zero_of_mul h0)]
  refine (hasSum_iteratedDeriv_two_tprod_cos_div_of_ne_zero
    (Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ) (right_ne_zero_of_mul h0)).congr_fun fun n ↦ ?_
  rw [show -cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ n = -cexp (π * I * τ) ^ (2 * n + 1) by
    ring]
  ring

/-- **The second derivative of `θ₄` at `0`** (DLMF 20.4.11): for `0 < τ.im`, with `q = e^{iπτ}`,
`θ₄′′(0|τ)/θ₄(0|τ) = 8 ∑_{n ≥ 1} q^{2n-1} / (1 - q^{2n-1})²`. -/
theorem hasSum_iteratedDeriv_two_jacobiThetaFour (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ 8 * cexp (π * I * τ) ^ (2 * n + 1) /
        (1 - cexp (π * I * τ) ^ (2 * n + 1)) ^ 2)
      (iteratedDeriv 2 (fun z ↦ jacobiThetaFour z τ) 0 / jacobiThetaFour 0 τ) := by
  have hg := jacobiThetaFour_eq_mul_tprod_cos hτ
  have h0 := jacobiThetaFour_zero_ne_zero hτ
  rw [hg] at h0
  rw [funext hg, hg 0, iteratedDeriv_const_mul_field, mul_div_mul_left _ _ (left_ne_zero_of_mul h0)]
  refine (hasSum_iteratedDeriv_two_tprod_cos_div_of_ne_zero
    (Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ) (right_ne_zero_of_mul h0)).congr_fun fun n ↦ ?_
  rw [show cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ n = cexp (π * I * τ) ^ (2 * n + 1) by ring]

/-- **The relation between the derivatives at `0`** (DLMF 20.4.12):
`θ₁′′′(0|τ)/θ₁′(0|τ) = θ₂′′(0|τ)/θ₂(0|τ) + θ₃′′(0|τ)/θ₃(0|τ) + θ₄′′(0|τ)/θ₄(0|τ)`. For `τ.im ≤ 0`
the four theta functions vanish identically and both sides are `0`. -/
theorem iteratedDeriv_three_jacobiThetaOne_div_deriv_eq_add (τ : ℂ) :
    iteratedDeriv 3 (fun z ↦ jacobiThetaOne z τ) 0 / deriv (fun z ↦ jacobiThetaOne z τ) 0 =
      iteratedDeriv 2 (fun z ↦ jacobiThetaTwo z τ) 0 / jacobiThetaTwo 0 τ +
        iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 / jacobiThetaThree 0 τ +
        iteratedDeriv 2 (fun z ↦ jacobiThetaFour z τ) 0 / jacobiThetaFour 0 τ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiThetaOne_undef _ hτ, jacobiThetaTwo_undef _ hτ, jacobiThetaThree_undef _ hτ,
      jacobiThetaFour_undef _ hτ]
  have h₁ := hasSum_iteratedDeriv_three_jacobiThetaOne hτ
  have h₂ := hasSum_iteratedDeriv_two_jacobiThetaTwo hτ
  have h₃₄ := (hasSum_iteratedDeriv_two_jacobiThetaThree hτ).add
    (hasSum_iteratedDeriv_two_jacobiThetaFour hτ)
  have hq : ‖cexp (π * I * τ)‖ < 1 := Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.2 hτ
  generalize cexp (π * I * τ) = q at h₁ h₂ h₃₄ hq
  -- `x / (1 - x)² - x / (1 + x)² = 4 x² / (1 - x²)²` at `x = q ^ (m + 1)`
  have key (m : ℕ) : q ^ (m + 1) / (1 - q ^ (m + 1)) ^ 2 - q ^ (m + 1) / (1 + q ^ (m + 1)) ^ 2 =
      4 * (q ^ (m + 1)) ^ 2 / (1 - (q ^ (m + 1)) ^ 2) ^ 2 := by
    have hx : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero m)
    have h1 : 1 - q ^ (m + 1) ≠ 0 := sub_ne_zero.2 fun h ↦ by
      rw [← h, norm_one] at hx
      exact lt_irrefl _ hx
    have h2 : 1 + q ^ (m + 1) ≠ 0 := fun h ↦ by
      rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hx
      exact lt_irrefl _ hx
    have h3 : 1 - (q ^ (m + 1)) ^ 2 ≠ 0 := by
      rw [show 1 - (q ^ (m + 1)) ^ 2 = (1 - q ^ (m + 1)) * (1 + q ^ (m + 1)) by ring]
      exact mul_ne_zero h1 h2
    field_simp
    ring
  -- Split the series of `θ₁` into its terms of even and of odd index.
  have hE := (h₁.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))).hasSum
  have hO := (h₁.summable.comp_injective
    ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))).hasSum
  have e₁ := (hE.even_add_odd hO).unique h₁
  have e₃₄ := (hE.mul_left (4 / 3)).unique (h₃₄.congr_fun fun n ↦ by
    simp only [Function.comp_apply]
    rw [show q ^ (2 * (2 * n) + 2) = (q ^ (2 * n + 1)) ^ 2 by ring]
    linear_combination (-8 : ℂ) * key (2 * n))
  have e₂ := ((hO.mul_left (4 / 3)).sub (h₁.mul_left (1 / 3))).unique (h₂.congr_fun fun n ↦ by
    simp only [Function.comp_apply]
    rw [show q ^ (2 * (2 * n + 1) + 2) = (q ^ (2 * n + 2)) ^ 2 by ring]
    linear_combination (-8 : ℂ) * key (2 * n + 1))
  linear_combination (-4 / 3 : ℂ) * e₁ + e₃₄ + e₂

end Theta

/-! ### Relations between the second and fourth derivatives at `0`

Differentiating the addition formulas of `TauCeti.Analysis.SpecialFunctions.JacobiTheta.Addition`
twice in `z` at `z = 0` (`TauCeti.iteratedDeriv_two_const_mul_sq_sub_const_mul_sq`) relates the
second derivatives of the even theta functions at `0`. Differentiating once more twice in the
second argument gives a relation for the fourth derivative of `θ₃`. -/

section HigherOrder

/-- **The second derivatives of `θ₄` and `θ₃` at `0`**:
`θ₄′′(0|τ)/θ₄(0|τ) - θ₃′′(0|τ)/θ₃(0|τ) = θ₂(0|τ)⁴`. For `τ.im ≤ 0` the theta functions vanish
identically and both sides are `0`. -/
theorem iteratedDeriv_two_jacobiThetaFour_div_sub_iteratedDeriv_two_jacobiThetaThree_div (τ : ℂ) :
    iteratedDeriv 2 (fun z ↦ jacobiThetaFour z τ) 0 / jacobiThetaFour 0 τ -
        iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 / jacobiThetaThree 0 τ =
      jacobiThetaTwo 0 τ ^ 4 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiThetaTwo_undef _ hτ, jacobiThetaThree_undef _ hτ, jacobiThetaFour_undef _ hτ]
  -- the addition formula at `w = 0`: `θ₄(0)² θ₃(z)² = θ₃(0)² θ₄(z)² - θ₂(0)² θ₁(z)²`
  have hEq : (fun z ↦ jacobiThetaFour 0 τ ^ 2 * jacobiThetaThree z τ ^ 2) =
      fun z ↦ jacobiThetaThree 0 τ ^ 2 * jacobiThetaFour z τ ^ 2 -
        jacobiThetaTwo 0 τ ^ 2 * jacobiThetaOne z τ ^ 2 := by
    funext z
    have h := jacobiThetaThree_add_mul_jacobiThetaThree_sub z 0 τ
    simp only [add_zero, sub_zero] at h
    linear_combination h
  have e₃ : Function.Even (fun z ↦ jacobiThetaThree z τ) := fun z ↦ jacobiThetaThree_neg z τ
  have e₄ : Function.Even (fun z ↦ jacobiThetaFour z τ) := fun z ↦ jacobiThetaFour_neg z τ
  have h := congrArg (fun f : ℂ → ℂ ↦ iteratedDeriv 2 f 0) hEq
  rw [iteratedDeriv_two_const_mul_sq_of_deriv_eq_zero _
      (differentiable_jacobiThetaThree hτ).contDiff.contDiffAt e₃.deriv_zero,
    iteratedDeriv_two_const_mul_sq_sub_const_mul_sq _ _
      (differentiable_jacobiThetaFour hτ).contDiff.contDiffAt
      (differentiable_jacobiThetaOne hτ).contDiff.contDiffAt e₄.deriv_zero
      (jacobiThetaOne_zero τ), deriv_jacobiThetaOne_zero] at h
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  rw [div_sub_div _ _ h4 h3, div_eq_iff (mul_ne_zero h4 h3)]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero h3) h4)
  linear_combination -h

/-- **The second derivatives of `θ₂` and `θ₃` at `0`**:
`θ₂′′(0|τ)/θ₂(0|τ) - θ₃′′(0|τ)/θ₃(0|τ) = -θ₄(0|τ)⁴`. For `τ.im ≤ 0` both sides are `0`. -/
theorem iteratedDeriv_two_jacobiThetaTwo_div_sub_iteratedDeriv_two_jacobiThetaThree_div (τ : ℂ) :
    iteratedDeriv 2 (fun z ↦ jacobiThetaTwo z τ) 0 / jacobiThetaTwo 0 τ -
        iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 / jacobiThetaThree 0 τ =
      -jacobiThetaFour 0 τ ^ 4 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiThetaTwo_undef _ hτ, jacobiThetaThree_undef _ hτ, jacobiThetaFour_undef _ hτ]
  -- the addition formula at `w = 0`: `θ₃(0)² θ₂(z)² = θ₂(0)² θ₃(z)² - θ₄(0)² θ₁(z)²`
  have hEq : (fun z ↦ jacobiThetaThree 0 τ ^ 2 * jacobiThetaTwo z τ ^ 2) =
      fun z ↦ jacobiThetaTwo 0 τ ^ 2 * jacobiThetaThree z τ ^ 2 -
        jacobiThetaFour 0 τ ^ 2 * jacobiThetaOne z τ ^ 2 := by
    funext z
    have h := jacobiThetaOne_add_mul_jacobiThetaOne_sub z 0 τ
    simp only [add_zero, sub_zero] at h
    linear_combination h
  have e₂ : Function.Even (fun z ↦ jacobiThetaTwo z τ) := fun z ↦ jacobiThetaTwo_neg z τ
  have e₃ : Function.Even (fun z ↦ jacobiThetaThree z τ) := fun z ↦ jacobiThetaThree_neg z τ
  have h := congrArg (fun f : ℂ → ℂ ↦ iteratedDeriv 2 f 0) hEq
  rw [iteratedDeriv_two_const_mul_sq_of_deriv_eq_zero _
      (differentiable_jacobiThetaTwo hτ).contDiff.contDiffAt e₂.deriv_zero,
    iteratedDeriv_two_const_mul_sq_sub_const_mul_sq _ _
      (differentiable_jacobiThetaThree hτ).contDiff.contDiffAt
      (differentiable_jacobiThetaOne hτ).contDiff.contDiffAt e₃.deriv_zero
      (jacobiThetaOne_zero τ), deriv_jacobiThetaOne_zero] at h
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  rw [div_sub_div _ _ h2 h3, div_eq_iff (mul_ne_zero h2 h3)]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero h2) h3)
  linear_combination h

/-- The second `z`-derivative at `0` of `θ₃(z + w) θ₃(z - w)` is
`2 θ₃(w) θ₃′′(w) - 2 θ₃′(w)²`, by the product rule and the parity of `θ₃`. -/
private theorem iteratedDeriv_two_jacobiThetaThree_add_mul_sub {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    iteratedDeriv 2 (fun z ↦ jacobiThetaThree (z + w) τ * jacobiThetaThree (z - w) τ) 0 =
      2 * jacobiThetaThree w τ * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) w -
        2 * deriv (fun z ↦ jacobiThetaThree z τ) w ^ 2 := by
  have c₃ : ContDiff ℂ 2 (fun z ↦ jacobiThetaThree z τ) :=
    (differentiable_jacobiThetaThree hτ).contDiff
  have e₃ : ∀ᶠ y in nhds w, jacobiThetaThree (-y) τ = jacobiThetaThree y τ :=
    Filter.Eventually.of_forall fun y ↦ jacobiThetaThree_neg y τ
  have cp : ContDiffAt ℂ 2 (fun z ↦ jacobiThetaThree (z + w) τ) 0 :=
    c₃.contDiffAt.comp 0 (by fun_prop)
  have cm : ContDiffAt ℂ 2 (fun z ↦ jacobiThetaThree (z - w) τ) 0 :=
    c₃.contDiffAt.comp 0 (by fun_prop)
  rw [iteratedDeriv_two_fun_mul cp cm]
  simp only [zero_add, zero_sub, iteratedDeriv_comp_add_const (f := fun z ↦ jacobiThetaThree z τ),
    iteratedDeriv_comp_sub_const (f := fun z ↦ jacobiThetaThree z τ),
    deriv_comp_add_const (f := fun z ↦ jacobiThetaThree z τ),
    deriv_comp_sub_const (f := fun z ↦ jacobiThetaThree z τ)]
  -- `θ₃′` is odd and `θ₃′′` is even
  have hderiv : deriv (fun z ↦ jacobiThetaThree z τ) (-w) =
      -deriv (fun z ↦ jacobiThetaThree z τ) w :=
    deriv_neg_eq_neg_of_eventually_even e₃
  have hsecond : iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) (-w) =
      iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) w := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    exact deriv_neg_eq_of_eventually_odd (Filter.Eventually.of_forall fun x ↦
      deriv_neg_eq_neg_of_eventually_even (Filter.Eventually.of_forall fun y ↦
        jacobiThetaThree_neg y τ))
  rw [jacobiThetaThree_neg, hderiv, hsecond]
  ring

/-- The addition formula `θ₃(z + w) θ₃(z - w) θ₄(0)² = θ₄(z)² θ₃(w)² - θ₁(z)² θ₂(w)²`,
differentiated twice in `z` at `z = 0`, as an identity of functions of `w`. -/
private theorem jacobiThetaFour_sq_mul_iteratedDeriv_two_add_mul_sub {τ : ℂ} (hτ : 0 < τ.im) :
    (fun w ↦ jacobiThetaFour 0 τ ^ 2 *
      (2 * jacobiThetaThree w τ * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) w -
        2 * deriv (fun z ↦ jacobiThetaThree z τ) w ^ 2)) =
    fun w ↦
      (2 * jacobiThetaFour 0 τ * iteratedDeriv 2 (fun z ↦ jacobiThetaFour z τ) 0) *
          jacobiThetaThree w τ ^ 2 -
        (2 * deriv (fun z ↦ jacobiThetaOne z τ) 0 ^ 2) * jacobiThetaTwo w τ ^ 2 := by
  funext w
  have hEq : (fun z ↦ jacobiThetaFour 0 τ ^ 2 *
      (jacobiThetaThree (z + w) τ * jacobiThetaThree (z - w) τ)) =
      fun z ↦ jacobiThetaThree w τ ^ 2 * jacobiThetaFour z τ ^ 2 -
        jacobiThetaTwo w τ ^ 2 * jacobiThetaOne z τ ^ 2 := by
    funext z
    linear_combination jacobiThetaThree_add_mul_jacobiThetaThree_sub z w τ
  have h := congrArg (fun F : ℂ → ℂ ↦ iteratedDeriv 2 F 0) hEq
  have e₄ : Function.Even (fun z ↦ jacobiThetaFour z τ) := fun z ↦ jacobiThetaFour_neg z τ
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_two_jacobiThetaThree_add_mul_sub hτ w,
    iteratedDeriv_two_const_mul_sq_sub_const_mul_sq _ _
      (differentiable_jacobiThetaFour hτ).contDiff.contDiffAt
      (differentiable_jacobiThetaOne hτ).contDiff.contDiffAt e₄.deriv_zero
      (jacobiThetaOne_zero τ)] at h
  linear_combination h

/-- The second derivative at `0` of `w ↦ 2 θ₃(w) θ₃′′(w) - 2 θ₃′(w)²` is
`2 θ₃(0) θ₃⁽⁴⁾(0) - 2 θ₃′′(0)²`, since `θ₃′(0) = 0`. -/
private theorem iteratedDeriv_two_mul_iteratedDeriv_two_sub_deriv_sq {τ : ℂ} (hτ : 0 < τ.im) :
    iteratedDeriv 2 (fun w ↦
      2 * jacobiThetaThree w τ * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) w -
        2 * deriv (fun z ↦ jacobiThetaThree z τ) w ^ 2) 0 =
      2 * jacobiThetaThree 0 τ * iteratedDeriv 4 (fun z ↦ jacobiThetaThree z τ) 0 -
        2 * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 ^ 2 := by
  have a₃ : AnalyticAt ℂ (fun z ↦ jacobiThetaThree z τ) 0 :=
    (differentiable_jacobiThetaThree hτ).analyticAt 0
  have c₃ : ContDiffAt ℂ 2 (fun z ↦ jacobiThetaThree z τ) 0 := a₃.contDiffAt
  have cd₂ : ContDiffAt ℂ 2 (iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ)) 0 := by
    simpa only [iteratedDeriv_eq_iterate] using (a₃.iterated_deriv 2).contDiffAt (n := 2)
  have cd₁ : ContDiffAt ℂ 2 (deriv (fun z ↦ jacobiThetaThree z τ)) 0 := a₃.deriv.contDiffAt
  have hd₃ : deriv (fun z ↦ jacobiThetaThree z τ) 0 = 0 :=
    Function.Even.deriv_zero fun z ↦ jacobiThetaThree_neg z τ
  have hfun : (fun w ↦
      2 * jacobiThetaThree w τ * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) w -
        2 * deriv (fun z ↦ jacobiThetaThree z τ) w ^ 2) = fun w ↦
      2 * (jacobiThetaThree w τ * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) w) -
        2 * deriv (fun z ↦ jacobiThetaThree z τ) w ^ 2 := by
    funext w
    ring
  rw [hfun, iteratedDeriv_fun_sub (contDiffAt_const.mul (c₃.mul cd₂))
      (contDiffAt_const.mul (cd₁.pow 2)),
    iteratedDeriv_const_mul_field, iteratedDeriv_two_fun_mul c₃ cd₂,
    iteratedDeriv_const_mul_field, iteratedDeriv_two_fun_sq cd₁, hd₃]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, zero_mul, mul_zero, zero_add]
  ring

/-- **The fourth derivative of `θ₃` at `0`**:
`θ₃(0|τ) θ₃⁽⁴⁾(0|τ) - 3 θ₃′′(0|τ)² = 2 θ₃(0|τ)² θ₂(0|τ)⁴ θ₄(0|τ)⁴` (both sides are `0` for
`τ.im ≤ 0`). Through the heat equation this
is the differential relation satisfied by `θ₃(0|τ)²` in the variable `λ(τ)`. -/
theorem jacobiThetaThree_mul_iteratedDeriv_four_sub_three_mul_sq_eq (τ : ℂ) :
    jacobiThetaThree 0 τ * iteratedDeriv 4 (fun z ↦ jacobiThetaThree z τ) 0 -
        3 * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 ^ 2 =
      2 * jacobiThetaThree 0 τ ^ 2 * jacobiThetaTwo 0 τ ^ 4 * jacobiThetaFour 0 τ ^ 4 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiThetaTwo_undef _ hτ, jacobiThetaThree_undef _ hτ, jacobiThetaFour_undef _ hτ]
  have e₂ : Function.Even (fun z ↦ jacobiThetaTwo z τ) := fun z ↦ jacobiThetaTwo_neg z τ
  have e₃ : Function.Even (fun z ↦ jacobiThetaThree z τ) := fun z ↦ jacobiThetaThree_neg z τ
  -- differentiate the identity of `jacobiThetaFour_sq_mul_iteratedDeriv_two_add_mul_sub` twice
  -- at `w = 0`
  have h := congrArg (fun f : ℂ → ℂ ↦ iteratedDeriv 2 f 0)
    (jacobiThetaFour_sq_mul_iteratedDeriv_two_add_mul_sub hτ)
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_two_mul_iteratedDeriv_two_sub_deriv_sq hτ,
    iteratedDeriv_fun_sub (contDiffAt_const.mul
        ((differentiable_jacobiThetaThree hτ).contDiff.contDiffAt.pow 2))
      (contDiffAt_const.mul ((differentiable_jacobiThetaTwo hτ).contDiff.contDiffAt.pow 2)),
    iteratedDeriv_two_const_mul_sq_of_deriv_eq_zero _
      (differentiable_jacobiThetaThree hτ).contDiff.contDiffAt e₃.deriv_zero,
    iteratedDeriv_two_const_mul_sq_of_deriv_eq_zero _
      (differentiable_jacobiThetaTwo hτ).contDiff.contDiffAt e₂.deriv_zero,
    deriv_jacobiThetaOne_zero] at h
  -- eliminate `θ₄′′(0)` and `θ₂′′(0)` with the two second-order relations
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  have h43 := iteratedDeriv_two_jacobiThetaFour_div_sub_iteratedDeriv_two_jacobiThetaThree_div τ
  have h23 := iteratedDeriv_two_jacobiThetaTwo_div_sub_iteratedDeriv_two_jacobiThetaThree_div τ
  rw [div_sub_div _ _ h4 h3, div_eq_iff (mul_ne_zero h4 h3)] at h43
  rw [div_sub_div _ _ h2 h3, div_eq_iff (mul_ne_zero h2 h3)] at h23
  apply mul_left_cancel₀ (pow_ne_zero 2 h4)
  linear_combination h / 2 +
    2 * jacobiThetaFour 0 τ * iteratedDeriv 2 (fun z ↦ jacobiThetaThree z τ) 0 * h43 -
    2 * jacobiThetaFour 0 τ ^ 2 * jacobiThetaTwo 0 τ ^ 3 * jacobiThetaThree 0 τ * h23

end HigherOrder

end TauCeti
