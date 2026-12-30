/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Real
public import TauCeti.Analysis.SpecialFunctions.Airy.Zeta

import Mathlib.Analysis.Calculus.LHopital
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.SpecialFunctions.Airy.CubicIntegral
import TauCeti.Analysis.SpecialFunctions.Airy.LargeArgument.Real
import TauCeti.Analysis.SpecialFunctions.Airy.Primitives.Basic
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The primitives of the Airy functions at the two ends of the real axis

On the negative axis `Ai` and `Bi` oscillate with amplitude of order `|x|^{-1/4}`, and their
integrals over `(−∞, 0]` converge only as improper integrals (DLMF 9.10.11–9.10.12):

`∫_{−∞}^0 Ai = 2/3`,  `∫_{−∞}^0 Bi = 0`,

so that `∫_{−∞}^x Ai = 2/3 + ∫₀^x Ai` and `∫_{−∞}^x Bi = ∫₀^x Bi` for every real `x`. Both
integrals over `(−∞, x]` are `O(|x|^{−3/4})` as `x → −∞`. As `x → +∞`, with
`ζ = (2/3) x^{3/2}` (DLMF 9.10.4–9.10.5),

`∫_x^∞ Ai ∼ e^{−ζ}/(2√π x^{3/4})`,  `∫₀^x Bi ∼ e^{ζ}/(√π x^{3/4})`.

## Main results

* `Real.isBigO_two_div_three_add_integral_airyAi_atBot`, `Real.isBigO_integral_airyBi_atBot`:
  `2/3 + ∫₀^x Ai` and `∫₀^x Bi` are `O(|x|^{−3/4})` as `x → −∞`.
* `Real.tendsto_integral_airyAi_atBot`, `Real.tendsto_integral_airyBi_atBot`: the improper
  integrals of `Ai` and `Bi` over `(−∞, x]`.
* `Real.isEquivalent_integral_airyAi_Ioi`: the leading form of `∫_x^∞ Ai` as `x → +∞`.
* `Real.isEquivalent_integral_airyBi_atTop`: the leading form of `∫₀^x Bi` as `x → +∞`.

## References

* NIST Digital Library of Mathematical Functions, §9.10(i)–(ii), <https://dlmf.nist.gov/9.10>.

The statements, and the proof of the limits at `−∞` through the Scorer function `Hi`, are adapted
from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Airy/Integrals/Primitives.lean` (`airyAi_lower_integral_scorerHi`,
`airyBi_lower_integral_scorer`, `airyAi_tail_integral_asymptotic`,
`airyBi_integral_asymptotic`). The leading forms at `+∞` are proved here by comparing derivatives
instead of through `Gi`.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-! ### The negative axis -/

/-- If `|w| ≤ M` and `|v| ≤ N` for the Airy moduli `M` and `N`, then `π (w Hi′ − v Hi)` is
`O(|x|^{−3/4})` as `x → −∞`. -/
private theorem isBigO_pi_mul_mul_deriv_scorerHi_sub {w v : ℝ → ℝ}
    (hw : ∀ x, |w x| ≤ Real.airyModulus x) (hv : ∀ x, |v x| ≤ Real.airyDerivModulus x) :
    (fun x ↦ π * (w x * deriv Real.scorerHi x - v x * Real.scorerHi x)) =O[atBot]
      fun x ↦ |x| ^ (-(3 / 4) : ℝ) := by
  have hHi : Real.scorerHi =O[atBot] fun x ↦ |x| ^ (-1 : ℝ) := by
    refine .of_bound π⁻¹ ((eventually_lt_atBot 0).mono fun x hx ↦ ?_)
    have h := Nat.norm_iterate_deriv_scorerHi_le 0 (z := x) (by simpa using hx)
    simpa [abs_of_neg hx, Real.rpow_neg_one, mul_comm] using h
  have hHi' : deriv Real.scorerHi =O[atBot] fun x ↦ |x| ^ (-2 : ℝ) := by
    refine .of_bound π⁻¹ ((eventually_lt_atBot 0).mono fun x hx ↦ ?_)
    have h := Nat.norm_iterate_deriv_scorerHi_le 1 (z := x) (by simpa using hx)
    simpa [abs_of_neg hx, Real.rpow_neg, mul_comm] using h
  have hmod {F G : ℝ → ℝ} {a : ℝ} (hF : ∀ x, |F x| ≤ G x)
      (hG : G ~[atBot] fun x ↦ (√π)⁻¹ * (-x) ^ a) : F =O[atBot] fun x ↦ |x| ^ a :=
    (IsBigO.of_norm_le hF).trans ((hG.isBigO.trans (isBigO_const_mul_self _ _ _)).congr' .rfl
      ((eventually_lt_atBot 0).mono fun x hx ↦ by simp only [abs_of_neg hx]))
  have hw' := hmod hw Real.isEquivalent_airyModulus_atBot
  have hv' := hmod hv Real.isEquivalent_airyDerivModulus_atBot
  refine (IsBigO.sub ((hw'.mul hHi').trans (.of_bound 1 ?_))
    ((hv'.mul hHi).trans (.of_bound 1 ?_))).const_mul_left π
  all_goals
    filter_upwards [eventually_le_atBot (-1)] with x hx
    have hx1 : 1 ≤ |x| := by rw [abs_of_neg (by linarith)]; linarith
    rw [← Real.rpow_add (by linarith), one_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)

/-- `2/3 + ∫₀^x Ai = O(|x|^{−3/4})` as `x → −∞`; the left side is the improper integral of `Ai`
over `(−∞, x]`, by `Real.tendsto_integral_airyAi_atBot`. -/
theorem _root_.Real.isBigO_two_div_three_add_integral_airyAi_atBot :
    (fun x ↦ 2 / 3 + ∫ t in 0..x, Real.airyAi t) =O[atBot] fun x ↦ |x| ^ (-(3 / 4) : ℝ) := by
  simp_rw [Real.two_div_three_add_integral_airyAi_eq_scorerHi]
  refine isBigO_pi_mul_mul_deriv_scorerHi_sub (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [Real.airyModulus_def]
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · rw [Real.airyDerivModulus_def]
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- `∫₀^x Bi = O(|x|^{−3/4})` as `x → −∞`; the left side is the improper integral of `Bi`
over `(−∞, x]`, by `Real.tendsto_integral_airyBi_atBot`. -/
theorem _root_.Real.isBigO_integral_airyBi_atBot :
    (fun x ↦ ∫ t in 0..x, Real.airyBi t) =O[atBot] fun x ↦ |x| ^ (-(3 / 4) : ℝ) := by
  simp_rw [Real.integral_airyBi_eq_scorerHi]
  refine isBigO_pi_mul_mul_deriv_scorerHi_sub (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [Real.airyModulus_def]
    exact Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  · rw [Real.airyDerivModulus_def]
    exact Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- **The improper integral of `Ai` over `(−∞, x]`** is `2/3 + ∫₀^x Ai` for every real `x`. At
`x = 0` this is `∫_{−∞}^0 Ai = 2/3` (DLMF 9.10.11). -/
theorem _root_.Real.tendsto_integral_airyAi_atBot (x : ℝ) :
    Tendsto (fun y ↦ ∫ t in y..x, Real.airyAi t) atBot
      (𝓝 (2 / 3 + ∫ t in 0..x, Real.airyAi t)) := by
  have hc := Real.differentiable_airyAi.continuous
  have h := (Real.isBigO_two_div_three_add_integral_airyAi_atBot.trans_tendsto
    ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_abs_atBot_atTop)).const_sub
      (2 / 3 + ∫ t in 0..x, Real.airyAi t)
  rw [sub_zero] at h
  refine h.congr fun y ↦ ?_
  rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

/-- **The improper integral of `Bi` over `(−∞, x]`** is `∫₀^x Bi` for every real `x`. At `x = 0`
this is `∫_{−∞}^0 Bi = 0` (DLMF 9.10.12). -/
theorem _root_.Real.tendsto_integral_airyBi_atBot (x : ℝ) :
    Tendsto (fun y ↦ ∫ t in y..x, Real.airyBi t) atBot (𝓝 (∫ t in 0..x, Real.airyBi t)) := by
  have hc := Real.differentiable_airyBi.continuous
  have h := (Real.isBigO_integral_airyBi_atBot.trans_tendsto
    ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_abs_atBot_atTop)).const_sub
      (∫ t in 0..x, Real.airyBi t)
  rw [sub_zero] at h
  exact h.congr fun y ↦ intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

/-! ### The positive axis -/

/-- Let `v′ = x w`, and let `w ∼ e / x^{1/4}` and `v ∼ c x^{1/4} e` as `x → +∞`. Then `v/x` has a
derivative equivalent to `w` and is itself equivalent to `c e / x^{3/4}`. For a solution `w` of
Airy's equation this applies to `v = w′`. -/
private theorem hasDerivAt_div_self_and_isEquivalent {w v e : ℝ → ℝ} {c : ℝ}
    (hode : ∀ x, HasDerivAt v (x * w x) x)
    (hw : w ~[atTop] fun x ↦ e x / x ^ (1 / 4 : ℝ))
    (hv : v ~[atTop] fun x ↦ c * (x ^ (1 / 4 : ℝ) * e x)) :
    (∀ x ≠ 0, HasDerivAt (fun y ↦ v y / y) (w x - v x / x ^ 2) x) ∧
      ((fun x ↦ w x - v x / x ^ 2) ~[atTop] w) ∧
      (fun x ↦ v x / x) ~[atTop] fun x ↦ c * (e x / x ^ (3 / 4 : ℝ)) := by
  refine ⟨fun x hx ↦ ((hode x).div (hasDerivAt_id' x) hx).congr_deriv (by field_simp), ?_, ?_⟩
  · -- `v/x² = O(x^{−3/2} e / x^{1/4})`
    refine IsEquivalent.refl.sub_isLittleO ?_
    have h1 : (fun x : ℝ ↦ x ^ (-(3 / 2) : ℝ)) =o[atTop] fun _ ↦ (1 : ℝ) :=
      (isLittleO_one_iff ℝ).2 (tendsto_rpow_neg_atTop (by norm_num))
    have h2 := h1.mul_isBigO hw.symm.isBigO
    simp only [one_mul] at h2
    refine IsBigO.trans_isLittleO ?_ h2
    have h3 := hv.isBigO.mul (isBigO_refl (fun x : ℝ ↦ (x ^ 2)⁻¹) atTop)
    refine (h3.trans (.of_bound |c| ?_)).congr_left fun x ↦ (div_eq_mul_inv _ _).symm
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h4 : x ^ (1 / 4 : ℝ) * (x ^ 2)⁻¹ = x ^ (-(3 / 2) : ℝ) * (x ^ (1 / 4 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_add hx,
        ← Real.rpow_add hx]
      norm_num
    rw [show c * (x ^ (1 / 4 : ℝ) * e x) * (x ^ 2)⁻¹ =
        c * (x ^ (-(3 / 2) : ℝ) * (e x / x ^ (1 / 4 : ℝ))) by
      linear_combination c * e x * h4, norm_mul, Real.norm_eq_abs]
  · refine (hv.div .refl).congr_right ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)
    have h : x ^ (1 / 4 : ℝ) / x = (x ^ (3 / 4 : ℝ))⁻¹ := by
      rw [← Real.rpow_sub_one hx.ne', ← Real.rpow_neg hx.le]
      norm_num
    rw [Pi.div_apply]
    linear_combination c * e x * h

/-- **The tail integral of `Ai`** (DLMF 9.10.4): `∫_x^∞ Ai ∼ e^{−ζ}/(2√π x^{3/4})` as `x → +∞`,
with `ζ = (2/3) x^{3/2}`. -/
theorem _root_.Real.isEquivalent_integral_airyAi_Ioi :
    (fun x ↦ ∫ t in Ioi x, Real.airyAi t) ~[atTop]
      fun x ↦ Real.exp (-Real.airyZeta x) / (2 * √π * x ^ (3 / 4 : ℝ)) := by
  -- Compare `∫_x^∞ Ai` with `-Ai′(x)/x`, whose derivative `-(Ai - Ai′/x²)` is equivalent to `-Ai`.
  obtain ⟨hderiv, hd, hlead⟩ := hasDerivAt_div_self_and_isEquivalent (c := -1)
    (e := fun x ↦ Real.exp (-Real.airyZeta x) / (2 * √π)) Real.hasDerivAt_deriv_airyAi
    (Real.isEquivalent_airyAi.congr_right (.of_forall fun x ↦ div_mul_eq_div_div _ _ _))
    (Real.isEquivalent_deriv_airyAi.congr_right (.of_forall fun x ↦ by ring))
  have hne : ∀ᶠ x in atTop, Real.airyAi x ≠ 0 :=
    (eventually_ge_atTop 0).mono fun x hx ↦ (Real.airyAi_pos hx).ne'
  have hd0 : ∀ᶠ x in atTop, Real.airyAi x - deriv Real.airyAi x / x ^ 2 ≠ 0 :=
    (hd.isBigO_symm.eq_zero_imp.and hne).mono fun x hx h ↦ hx.2 (hx.1 h)
  have hquot := HasDerivAt.lhopital_zero_atTop (l := 𝓝 1)
    ((eventually_gt_atTop 0).mono fun x hx ↦ Real.integrableOn_airyAi_Ioi.hasDerivAt_integral_Ioi
      Real.differentiable_airyAi.continuous.continuousAt hx)
    ((eventually_ne_atTop 0).mono fun x hx ↦ (hderiv x hx).fun_neg)
    (hd0.mono fun x hx ↦ neg_ne_zero.2 hx) (tendsto_integral_Ioi_zero tendsto_id)
    (by simpa using (Real.tendsto_deriv_airyAi_atTop.div_atTop tendsto_id).neg)
    (((isEquivalent_iff_tendsto_one hd0).1 hd.symm).congr fun x ↦ (neg_div_neg_eq _ _).symm)
  exact (isEquivalent_of_tendsto_one hquot).trans
    (hlead.neg.congr_right (.of_forall fun x ↦ by ring))

/-- **The primitive of `Bi`** (DLMF 9.10.5): `∫₀^x Bi ∼ e^{ζ}/(√π x^{3/4})` as `x → +∞`, with
`ζ = (2/3) x^{3/2}`. -/
theorem _root_.Real.isEquivalent_integral_airyBi_atTop :
    (fun x ↦ ∫ t in 0..x, Real.airyBi t) ~[atTop]
      fun x ↦ Real.exp (Real.airyZeta x) / (√π * x ^ (3 / 4 : ℝ)) := by
  -- Compare `∫₀^x Bi` with `Bi′(x)/x`, whose derivative `Bi - Bi′/x²` is equivalent to `Bi`.
  have hc := Real.differentiable_airyBi.continuous
  obtain ⟨hderiv, hd, hlead⟩ := hasDerivAt_div_self_and_isEquivalent (c := 1)
    (e := fun x ↦ Real.exp (Real.airyZeta x) / √π) Real.hasDerivAt_deriv_airyBi
    (Real.isEquivalent_airyBi.congr_right (.of_forall fun x ↦ div_mul_eq_div_div _ _ _))
    (Real.isEquivalent_deriv_airyBi.congr_right (.of_forall fun x ↦ by ring))
  have hI (x : ℝ) : HasDerivAt (fun x ↦ ∫ t in 0..x, Real.airyBi t) (Real.airyBi x) x :=
    (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hlim : Tendsto (fun x ↦ ∫ t in 0..x, Real.airyBi t) atTop atTop :=
    tendsto_atTop_atTop_of_hasDerivAt_le (.of_forall hI) (.of_forall hasDerivAt_id)
      (Real.tendsto_airyBi_atTop.eventually_ge_atTop 1) tendsto_id
  have h := isEquivalent_atTop_of_hasDerivAt ((eventually_ne_atTop 0).mono hderiv)
    (.of_forall hI) ((eventually_ge_atTop 0).mono fun x hx ↦ (Real.airyBi_pos hx).le) hlim hd
  exact h.symm.trans (hlead.congr_right (.of_forall fun x ↦ by ring))

end TauCeti
