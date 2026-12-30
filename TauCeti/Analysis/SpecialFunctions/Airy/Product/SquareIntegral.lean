/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.SpecialFunctions.Airy.Real
import TauCeti.Analysis.Calculus.ParametricIntegral.ParabolicAverage
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.Convolution
import TauCeti.Analysis.SpecialFunctions.Airy.Mellin
import TauCeti.Analysis.SpecialFunctions.Airy.ProductEquation
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic

/-!
# The square of `Ai` as an integral of `Ai`, and its Mellin transform

For every real `x`,
`Ai(x) ^ 2 = 2 ^ (2 / 3) / π * ∫₀^∞ Ai(2 ^ (2 / 3) (x + t ^ 2)) dt`,
and for `Re α > 0` (DLMF 9.11.15)
`∫₀^∞ t ^ (α - 1) Ai(t) ^ 2 dt = 2 Γ(α) / (√π 12 ^ ((2 α + 5) / 6) Γ(α / 3 + 5 / 6))`.

## Main results

* `TauCeti.integrable_airyAi_mul_add_sq`: the integral in the first formula converges absolutely.
* `TauCeti.airyAi_sq_eq_integral`: the first formula.
* `TauCeti.hasMellin_airyAi_sq`, `TauCeti.airyAi_sq_mellin`: the second formula, with absolute
  convergence of the integral.

## Implementation notes

Let `c = 2 ^ (2 / 3)`, so that `c ^ 3 = 4`, and let `F(x)` be the integral in the first formula.
Differentiation under the integral sign (`TauCeti.HasExpDecay.hasDerivAt_integral`) and one
integration by parts in `t` show that `F` solves `w''' = 4 x w' + 2 w`, as `Ai ^ 2` does. The
difference `w = c F - π Ai ^ 2` tends to zero at `+∞` with its derivatives, and `w(0) = 0`, so
`w = 0` by `TauCeti.eq_zero_of_productEquation_of_tendsto`. The value `F(0)` is a Mellin transform
of `Ai`, and `w(0) = 0` follows from the duplication and reflection formulas for `Γ`.

For the second formula, the substitution `t ^ 2 = x (u - 1)` gives
`Ai(x)² = c √x / (2π) ∫₀^∞ K(u) Ai(c x u) du` for `x > 0`, where
`K(u) = (u - 1) ^ (-1 / 2)` for `u > 1` and zero elsewhere. The integral is the Mellin
convolution of `y ↦ K(1/y)/y` on `(0, 1)` with `x ↦ Ai(c x)`. Its Mellin transform factors
into Euler's Beta integral (`Complex.hasMellin_indicator_sub_one_cpow`) and the Mellin
transform of the scaled Airy function.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §9.11, <https://dlmf.nist.gov/9.11>.

The statements of the two formulas are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), files `DLMF/Airy/SquareTools.lean` and
`DLMF/Airy/Products.lean`. The differentiation under the integral sign
(`Analysis/Calculus/ParametricIntegral/ParabolicAverage.lean`) follows the first of these; the
identification with `Ai ^ 2` and the proof of the second formula are different.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Real Topology

namespace TauCeti

/-! ### The integral of `Ai` -/

/-- `Ai`, `Ai'` and their products with `u` are continuous and `O(exp (-u / 2))` at `+∞`. -/
private theorem hasExpDecay_airyAi :
    (HasExpDecay (1 / 2) Real.airyAi ∧ HasExpDecay (1 / 2) fun u ↦ u * Real.airyAi u) ∧
      HasExpDecay (1 / 2) (deriv Real.airyAi) ∧
      HasExpDecay (1 / 2) fun u ↦ u * deriv Real.airyAi u := by
  obtain ⟨C, hC⟩ := Real.exists_abs_airyAi_le_mul_exp_neg 0
  have ha : HasExpDecay 1 Real.airyAi := by
    refine ⟨Real.differentiable_airyAi.continuous, Asymptotics.IsBigO.of_bound C ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    simpa using (hC u hu).1
  have hd : HasExpDecay 1 (deriv Real.airyAi) := by
    refine ⟨Real.differentiable_deriv_airyAi.continuous, Asymptotics.IsBigO.of_bound C ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    simpa using (hC u hu).2
  have hr : (1 : ℝ) / 2 < 1 := by norm_num
  exact ⟨⟨ha.mono hr.le, ha.id_smul hr⟩, hd.mono hr.le, hd.id_smul hr⟩

/-- For `0 < c` and real `x`, the function `t ↦ Ai(c (x + t ^ 2))` is integrable on `ℝ`. -/
theorem integrable_airyAi_mul_add_sq {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Integrable fun t : ℝ ↦ Real.airyAi (c * (x + t ^ 2)) :=
  hasExpDecay_airyAi.1.1.integrable_comp_mul_add_sq (half_pos one_pos) hc x

/-- Integration by parts in `t`: the integral over `(0, ∞)` of the derivative of
`t ↦ t * Ai(c * (x + t ^ 2))` is zero. -/
private theorem integral_airyAi_add_mul_deriv {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (∫ t in Ioi 0, Real.airyAi (c * (x + t ^ 2))) +
      2 * ∫ t in Ioi 0, c * (x + t ^ 2) * deriv Real.airyAi (c * (x + t ^ 2)) =
        2 * (c * x) * ∫ t in Ioi 0, deriv Real.airyAi (c * (x + t ^ 2)) := by
  obtain ⟨⟨hA, hmA⟩, hD, hmD⟩ := hasExpDecay_airyAi
  have hr : (0 : ℝ) < 1 / 2 := half_pos one_pos
  have iA := (hA.integrable_comp_mul_add_sq hr hc x).integrableOn (s := Ioi 0)
  have iD := ((hD.integrable_comp_mul_add_sq hr hc x).integrableOn
    (s := Ioi 0)).const_mul (2 * (c * x))
  have imD := ((hmD.integrable_comp_mul_add_sq hr hc x).integrableOn
    (s := Ioi 0)).const_mul 2
  have hd (t : ℝ) : HasDerivAt (fun t ↦ t * Real.airyAi (c * (x + t ^ 2)))
      (Real.airyAi (c * (x + t ^ 2)) + 2 * (c * (x + t ^ 2) * deriv Real.airyAi (c * (x + t ^ 2))) -
        2 * (c * x) * deriv Real.airyAi (c * (x + t ^ 2))) t := by
    refine ((hasDerivAt_id t).fun_mul ((Real.differentiable_airyAi _).hasDerivAt.comp t
      (((hasDerivAt_pow 2 t).const_add x).const_mul c))).congr_deriv ?_
    simp only [id, Function.comp_apply]
    push_cast
    ring
  have hu : Tendsto (fun t : ℝ ↦ c * (x + t ^ 2)) atTop atTop :=
    (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)).const_mul_atTop hc
  -- The boundary term: `t ≤ 1 + t ^ 2 = 1 - x + u / c` with `u = c * (x + t ^ 2)`.
  have hlim : Tendsto (fun t ↦ t * Real.airyAi (c * (x + t ^ 2))) atTop (𝓝 0) := by
    have h := (((hA.tendsto hr).comp hu).const_mul (1 - x)).add
      (((hmA.tendsto hr).comp hu).const_mul c⁻¹)
    refine squeeze_zero_norm (fun t ↦ ?_) (by simpa using h.norm)
    have ht : (1 - x) * Real.airyAi (c * (x + t ^ 2)) +
        c⁻¹ * (c * (x + t ^ 2) * Real.airyAi (c * (x + t ^ 2))) =
          (1 + t ^ 2) * Real.airyAi (c * (x + t ^ 2)) := by
      field_simp
      ring
    simp only [ht, norm_mul, abs_mul, ← Real.norm_eq_abs]
    gcongr
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (t + 1)], by nlinarith [sq_nonneg (t - 1)]⟩
  have hiA : Integrable (fun t ↦ Real.airyAi (c * (x + t ^ 2)) +
      2 * (c * (x + t ^ 2) * deriv Real.airyAi (c * (x + t ^ 2)))) (volume.restrict (Ioi 0)) :=
    iA.add imD
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t) (hiA.sub iD) hlim
  rw [integral_sub hiA iD, integral_add iA imD, integral_const_mul, integral_const_mul] at h
  linarith

/-- The value at `x = 0`, from the Mellin transform of `Ai` at `1 / 2`. -/
private theorem two_rpow_mul_integral_airyAi_sq :
    2 ^ (2 / 3 : ℝ) * ∫ t in Ioi 0, Real.airyAi (2 ^ (2 / 3 : ℝ) * (0 + t ^ 2)) =
      π * Real.airyAi 0 ^ 2 := by
  have hcc : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 ^ (2 / 3 : ℝ)) ^ (-(1 / 2) : ℝ) = 2 ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    norm_num
  set c : ℝ := 2 ^ (2 / 3 : ℝ)
  have hc : 0 < c := by positivity
  -- The Mellin transform of `Ai`, after the substitution `t ↦ t ^ 2 * c`.
  have hM := (((hasMellin_airyAi (α := 1 / 2) (by norm_num)).comp_mul_right hc).comp_sq (s := 1)).2
  have hV : Complex.Gamma (1 / 2) /
      (3 ^ ((1 / 2 + 2) / 3 : ℂ) * Complex.Gamma (1 / 2 / 3 + 2 / 3)) =
      ((√π / (3 ^ (5 / 6 : ℝ) * Real.Gamma (5 / 6)) : ℝ) : ℂ) := by
    rw [Complex.Gamma_one_half_eq_sqrt]
    push_cast [Complex.ofReal_cpow zero_le_three, ← Complex.Gamma_ofReal]
    norm_num
  -- the Mellin integrand at `1` is the integrand of `F(0)`
  have hint : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) • airyAi ↑(t ^ 2 * c) =
      ((Real.airyAi (c * (0 + t ^ 2)) : ℝ) : ℂ) := fun t _ ↦ by
    rw [sub_self, Complex.cpow_zero, one_smul, Real.ofReal_real_airyAi, zero_add, mul_comm]
  have hI : ∫ t in Ioi 0, Real.airyAi (c * (0 + t ^ 2)) =
      2⁻¹ * (c ^ (-(1 / 2) : ℝ) * (√π / (3 ^ (5 / 6 : ℝ) * Real.Gamma (5 / 6)))) := by
    apply Complex.ofReal_injective
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi hint, integral_complex_ofReal, hV] at hM
    rw [hM, Complex.real_smul, smul_eq_mul]
    push_cast [Complex.ofReal_cpow hc.le]
    ring
  have hdup : Real.Gamma (1 / 3) * Real.Gamma (5 / 6) =
      Real.Gamma (2 / 3) * 2 ^ (1 / 3 : ℝ) * √π := by
    rw [show (5 / 6 : ℝ) = 1 / 3 + 1 / 2 by norm_num, Real.Gamma_mul_Gamma_add_half]
    norm_num
  have hrefl := Real.Gamma_one_third_mul_Gamma_two_thirds
  have h3 : ((3 : ℝ) ^ (-2 / 3 : ℝ)) ^ 2 * (3 ^ (5 / 6 : ℝ) * √3) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add three_pos, ← Real.rpow_mul_natCast zero_le_three,
      ← Real.rpow_add three_pos]
    norm_num
  have hG₂ := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
  have hG₅ := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 6)).ne'
  have e₁ : (2 : ℝ) ^ (1 / 3 : ℝ) * √π =
      Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (2 / 3) := by
    rw [eq_div_iff hG₂, hdup]
    ring
  have e₂ : Real.Gamma (1 / 3) = 2 * π / √3 / Real.Gamma (2 / 3) := by rw [eq_div_iff hG₂, hrefl]
  rw [hI, realAiryAi_zero, div_pow, eq_one_div_of_mul_eq_one_left h3]
  calc _ = c * c ^ (-(1 / 2) : ℝ) * √π / (2 * 3 ^ (5 / 6 : ℝ) * Real.Gamma (5 / 6)) := by ring
    _ = _ := by
      rw [hcc, e₁, e₂]
      field_simp

/-- For `c ^ 3 = 4`, `G₀(x) = c ∫ t in (0, ∞), Ai(c (x + t ^ 2))` solves the product
equation `G₀''' = 4 x G₀' + 2 G₀`, with `G₀' = c ^ 2 ∫ Ai'(c (x + t ^ 2))` and
`G₀'' = c ^ 3 ∫ c (x + t ^ 2) Ai(c (x + t ^ 2))`. The third derivative is reduced by the
integration by parts `TauCeti.integral_airyAi_add_mul_deriv`. -/
private theorem hasDerivAt_integral_airyAi_productEquation {c : ℝ} (hc3 : c ^ 3 = 4) (x : ℝ) :
    HasDerivAt (fun x ↦ c * ∫ t in Ioi 0, Real.airyAi (c * (x + t ^ 2)))
        (c ^ 2 * ∫ t in Ioi 0, deriv Real.airyAi (c * (x + t ^ 2))) x ∧
      HasDerivAt (fun x ↦ c ^ 2 * ∫ t in Ioi 0, deriv Real.airyAi (c * (x + t ^ 2)))
        (c ^ 3 * ∫ t in Ioi 0, c * (x + t ^ 2) * Real.airyAi (c * (x + t ^ 2))) x ∧
      HasDerivAt (fun x ↦ c ^ 3 * ∫ t in Ioi 0, c * (x + t ^ 2) * Real.airyAi (c * (x + t ^ 2)))
        (4 * x * (c ^ 2 * ∫ t in Ioi 0, deriv Real.airyAi (c * (x + t ^ 2))) +
          2 * (c * ∫ t in Ioi 0, Real.airyAi (c * (x + t ^ 2)))) x := by
  have hc : 0 < c := by
    by_contra h
    nlinarith [sq_nonneg c, not_lt.1 h]
  obtain ⟨⟨hA, hmA⟩, hD, hmD⟩ := hasExpDecay_airyAi
  have hr : (0 : ℝ) < 1 / 2 := half_pos one_pos
  have hA' (u : ℝ) : HasDerivAt Real.airyAi (deriv Real.airyAi u) u :=
    (Real.differentiable_airyAi u).hasDerivAt
  have hmA' (u : ℝ) : HasDerivAt (fun u ↦ u * Real.airyAi u)
      (Real.airyAi u + u * deriv Real.airyAi u) u := by
    simpa using (hasDerivAt_id u).fun_mul (hA' u)
  refine ⟨((hA.hasDerivAt_integral hD hA' hr hc x).const_mul c).congr_deriv (by ring),
    ((hD.hasDerivAt_integral hmA Real.hasDerivAt_deriv_airyAi hr hc x).const_mul
      (c ^ 2)).congr_deriv
      (by ring),
    ((hmA.hasDerivAt_integral (hA.add hmD) hmA' hr hc x).const_mul (c ^ 3)).congr_deriv ?_⟩
  -- `G₀''' = 4 x G₀' + 2 G₀`, by the integration by parts and `c ^ 3 = 4`
  rw [integral_add (hA.integrable_comp_mul_add_sq hr hc x).integrableOn
    (hmD.integrable_comp_mul_add_sq hr hc x).integrableOn]
  linear_combination 2 * c * integral_airyAi_add_mul_deriv hc x +
    c * ((∫ t in Ioi 0, Real.airyAi (c * (x + t ^ 2))) +
      ∫ t in Ioi 0, c * (x + t ^ 2) * deriv Real.airyAi (c * (x + t ^ 2))) * hc3

/-- `P₀ = π Ai ^ 2` solves the product equation `P₀''' = 4 x P₀' + 2 P₀`, with
`P₀' = π (2 Ai Ai')` and `P₀'' = π (2 Ai' ^ 2 + 2 x Ai ^ 2)`. -/
private theorem hasDerivAt_pi_mul_airyAi_sq_productEquation (x : ℝ) :
    HasDerivAt (fun x ↦ π * Real.airyAi x ^ 2)
        (π * (2 * Real.airyAi x * deriv Real.airyAi x)) x ∧
      HasDerivAt (fun x ↦ π * (2 * Real.airyAi x * deriv Real.airyAi x))
        (π * (2 * deriv Real.airyAi x ^ 2 + 2 * (x * Real.airyAi x) * Real.airyAi x)) x ∧
      HasDerivAt
        (fun x ↦ π * (2 * deriv Real.airyAi x ^ 2 + 2 * (x * Real.airyAi x) * Real.airyAi x))
        (4 * x * (π * (2 * Real.airyAi x * deriv Real.airyAi x)) +
          2 * (π * Real.airyAi x ^ 2)) x := by
  have hA' := (Real.differentiable_airyAi x).hasDerivAt
  have hD' := Real.hasDerivAt_deriv_airyAi x
  have hmA' : HasDerivAt (fun u ↦ u * Real.airyAi u)
      (Real.airyAi x + x * deriv Real.airyAi x) x := by
    simpa using (hasDerivAt_id x).fun_mul hA'
  refine ⟨((hA'.fun_pow 2).const_mul π).congr_deriv (by push_cast; ring),
    (((hA'.const_mul 2).fun_mul hD').const_mul π).congr_deriv (by ring),
    ((((hD'.fun_pow 2).const_mul 2).fun_add ((hmA'.const_mul 2).fun_mul hA')).const_mul
      π).congr_deriv (by push_cast; ring)⟩

/-- For every real `x`, `Ai(x) ^ 2 = 2 ^ (2 / 3) / π * ∫ t in (0, ∞), Ai(2 ^ (2 / 3) (x + t ^ 2))`.
The integral converges absolutely, by `TauCeti.integrable_airyAi_mul_add_sq`. -/
theorem airyAi_sq_eq_integral (x : ℝ) :
    Real.airyAi x ^ 2 = 2 ^ (2 / 3 : ℝ) / π *
      ∫ t in Ioi (0 : ℝ), Real.airyAi (2 ^ (2 / 3 : ℝ) * (x + t ^ 2)) := by
  have h0 := two_rpow_mul_integral_airyAi_sq
  have hc3 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 4 := by
    rw [← Real.rpow_mul_natCast zero_le_two]
    norm_num
  set c : ℝ := 2 ^ (2 / 3 : ℝ)
  have hc : 0 < c := by positivity
  obtain ⟨⟨hA, hmA⟩, hD, -⟩ := hasExpDecay_airyAi
  have hr : (0 : ℝ) < 1 / 2 := half_pos one_pos
  have hF := hasDerivAt_integral_airyAi_productEquation hc3
  have hP := hasDerivAt_pi_mul_airyAi_sq_productEquation
  have lA := Real.tendsto_airyAi_atTop
  have lD := Real.tendsto_deriv_airyAi_atTop
  have key := eq_zero_of_productEquation_of_tendsto
    (w := fun x ↦ c * (∫ t in Ioi 0, Real.airyAi (c * (x + t ^ 2))) - π * Real.airyAi x ^ 2)
    (w₁ := fun x ↦ c ^ 2 * (∫ t in Ioi 0, deriv Real.airyAi (c * (x + t ^ 2))) -
      π * (2 * Real.airyAi x * deriv Real.airyAi x))
    (w₂ := fun x ↦ c ^ 3 * (∫ t in Ioi 0, c * (x + t ^ 2) * Real.airyAi (c * (x + t ^ 2))) -
      π * (2 * deriv Real.airyAi x ^ 2 + 2 * (x * Real.airyAi x) * Real.airyAi x))
    (fun x ↦ (hF x).1.fun_sub (hP x).1)
    (fun x ↦ (hF x).2.1.fun_sub (hP x).2.1)
    (fun x ↦ ((hF x).2.2.fun_sub (hP x).2.2).congr_deriv (by ring))
    (by linarith)
    (by
      have h := ((hA.tendsto_pow_smul_integral hr hc 1).const_mul c).sub
        (((hmA.tendsto hr).mul lA).const_mul π)
      simp only [smul_eq_mul, mul_zero, sub_zero] at h
      exact h.congr fun x ↦ by ring)
    (by simpa using ((hD.tendsto_pow_smul_integral hr hc 0).const_mul (c ^ 2)).sub
          (((lA.const_mul 2).mul lD).const_mul π))
    (by simpa using ((hmA.tendsto_pow_smul_integral hr hc 0).const_mul (c ^ 3)).sub
          ((((lD.pow 2).const_mul 2).add
      (((hmA.tendsto hr).const_mul 2).mul lA)).const_mul π))
  have hx := congrFun key x
  simp only [Pi.zero_apply] at hx
  field_simp
  linarith

/-! ### The Mellin transform of `Ai²` -/

/-- Substituting `t ^ 2 = x * (u - 1)` in the integral formula for `Ai ^ 2` gives an integral
of `Ai(c x u)` against `(u - 1) ^ (-1 / 2) du` over `(1, ∞)`. -/
private theorem smul_integral_indicator_mul_airyAi {x : ℝ} (hx : 0 < x) :
    ((2 ^ (2 / 3 : ℝ) / (2 * π) : ℝ) : ℂ) • (x : ℂ) ^ (1 / 2 : ℂ) •
      ∫ u in Ioi 0, (Ioi 1).indicator (fun u : ℝ ↦ ((u - 1 : ℝ) : ℂ) ^ (1 / 2 - 1 : ℂ)) u *
        airyAi ↑(x * u * 2 ^ (2 / 3 : ℝ)) = airyAi x ^ 2 := by
  -- the first formula, cast to `ℂ`
  have hs : airyAi x ^ 2 = ((2 ^ (2 / 3 : ℝ) / π : ℝ) : ℂ) *
      ∫ t in Ioi 0, airyAi ↑(2 ^ (2 / 3 : ℝ) * (x + t ^ 2) : ℝ) := by
    have h := congrArg Complex.ofReal (airyAi_sq_eq_integral x)
    rw [Complex.ofReal_pow, Real.ofReal_real_airyAi, Complex.ofReal_mul,
      ← integral_complex_ofReal] at h
    simpa only [Real.ofReal_real_airyAi] using h
  have hF : (∫ t in Ioi 0, airyAi ↑(2 ^ (2 / 3 : ℝ) * (x + t ^ 2) : ℝ)) =
      2⁻¹ * mellin (fun t ↦ airyAi ↑(2 ^ (2 / 3 : ℝ) * (x + t) : ℝ)) (1 / 2) := by
    have h := mellin_comp_rpow (fun t ↦ airyAi ↑(2 ^ (2 / 3 : ℝ) * (x + t) : ℝ)) 1 2
    simpa only [mellin, Real.rpow_two, sub_self, Complex.cpow_zero, one_smul, abs_two,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat] using h
  have hG := mellin_comp_mul_right (fun t ↦ airyAi ↑(2 ^ (2 / 3 : ℝ) * (x + t) : ℝ)) (1 / 2) hx
  have hfun (t : ℝ) : x * (t + 1) * 2 ^ (2 / 3 : ℝ) = 2 ^ (2 / 3 : ℝ) * (x + t * x) := by ring
  have hx' : (x : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hx.ne']
  rw [Complex.integral_indicator_sub_one_cpow_mul, hs, hF]
  simp only [hfun]
  rw [hG, Complex.cpow_neg, smul_inv_smul₀ hx', smul_eq_mul]
  push_cast
  ring

/-- The powers of `2` and `3` that arise in the Mellin transform of `Ai²`. -/
private theorem two_rpow_mul_cpow_mul_twelve_cpow (α : ℂ) :
    ((2 ^ (2 / 3 : ℝ) : ℝ) : ℂ) * ((2 ^ (2 / 3 : ℝ) : ℝ) : ℂ) ^ (-(α + 1 / 2)) *
      12 ^ ((2 * α + 5) / 6) = 4 * 3 ^ ((2 * α + 5) / 6) := by
  -- powers of the positive reals `2 ^ y` as powers of `2`
  have hc (y : ℝ) (s : ℂ) : ((2 ^ y : ℝ) : ℂ) ^ s = 2 ^ (y * s) := by
    rw [← Complex.cpow_mul_ofReal_nonneg zero_le_two, Complex.ofReal_ofNat]
  have h12 : (12 : ℂ) ^ ((2 * α + 5) / 6) =
      2 ^ (2 * ((2 * α + 5) / 6)) * 3 ^ ((2 * α + 5) / 6) := by
    rw [show (12 : ℂ) = ((2 ^ (2 : ℝ) : ℝ) : ℂ) * 3 by norm_num,
      Complex.ofReal_mul_cpow (by positivity), hc, Complex.ofReal_ofNat]
  have h1 : ((2 ^ (2 / 3 : ℝ) : ℝ) : ℂ) = 2 ^ (2 / 3 : ℂ) := by simpa using hc (2 / 3) 1
  have h4 : (4 : ℂ) = 2 ^ (2 : ℂ) := by norm_num
  rw [hc, h1, h12, h4]
  push_cast
  simp only [← mul_assoc, ← Complex.cpow_add _ _ two_ne_zero]
  ring_nf

/-- **The Mellin transform of `Ai²`** (DLMF 9.11.15), with its absolute convergence: for
`Re α > 0` it is `2 Γ(α) / (√π 12 ^ ((2 α + 5) / 6) Γ(α / 3 + 5 / 6))`. -/
theorem hasMellin_airyAi_sq {α : ℂ} (hα : 0 < α.re) :
    HasMellin (fun t : ℝ ↦ airyAi t ^ 2) α
      (2 * Complex.Gamma α /
        (√π * 12 ^ ((2 * α + 5) / 6) * Complex.Gamma (α / 3 + 5 / 6))) := by
  have hc0 : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
  have hα' : 0 < (α + 1 / 2).re := by
    simpa using add_pos hα (by norm_num : (0 : ℝ) < 2⁻¹)
  -- Euler's Beta integral for the kernel `(u - 1) ^ (-1 / 2)` on `(1, ∞)`
  have hK : HasMellin ((Ioi 1).indicator fun u : ℝ ↦ ((u - 1 : ℝ) : ℂ) ^ (1 / 2 - 1 : ℂ))
      (1 - (α + 1 / 2)) (√π * Complex.Gamma α / Complex.Gamma (α + 1 / 2)) := by
    have h := Complex.hasMellin_indicator_sub_one_cpow (s := 1 / 2) (a := α + 1 / 2)
      (by norm_num) (by simpa using hα)
    rwa [add_sub_cancel_right, Complex.Gamma_one_half_eq_sqrt] at h
  -- Transform `∫₀^∞ K(u) Ai(c x u) du` at `α + 1 / 2` to account for the factor `√x`.
  have h := hasMellin_integral_mul_comp_mul (z := α + 1 / 2) hK.1
    ((hasMellin_airyAi hα').comp_mul_right hc0).1
  rw [hK.2, ((hasMellin_airyAi hα').comp_mul_right hc0).2] at h
  have h' := hasMellin_const_smul h.cpow_smul.1 ((2 ^ (2 / 3 : ℝ) / (2 * π) : ℝ) : ℂ)
  rw [h.cpow_smul.2] at h'
  have hval : ((2 ^ (2 / 3 : ℝ) / (2 * π) : ℝ) : ℂ) • (√π * Complex.Gamma α /
      Complex.Gamma (α + 1 / 2) * (((2 ^ (2 / 3 : ℝ) : ℝ) : ℂ) ^ (-(α + 1 / 2)) •
        (Complex.Gamma (α + 1 / 2) / (3 ^ ((α + 1 / 2 + 2) / 3) *
          Complex.Gamma ((α + 1 / 2) / 3 + 2 / 3))))) =
      2 * Complex.Gamma α / (√π * 12 ^ ((2 * α + 5) / 6) * Complex.Gamma (α / 3 + 5 / 6)) := by
    have hpi : (√π : ℂ) ^ 2 = π := mod_cast Real.sq_sqrt Real.pi_pos.le
    have hpi0 : (√π : ℂ) ≠ 0 := mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hΓ := Complex.Gamma_ne_zero_of_re_pos hα'
    have hp := two_rpow_mul_cpow_mul_twelve_cpow α
    have h3 : (3 : ℂ) ^ ((2 * α + 5) / 6) ≠ 0 := by simp [Complex.cpow_eq_zero_iff]
    have h12 : (12 : ℂ) ^ ((2 * α + 5) / 6) ≠ 0 := by simp [Complex.cpow_eq_zero_iff]
    have hΓ' : Complex.Gamma (α / 3 + 5 / 6) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by
        simpa using add_pos (div_pos hα three_pos) (by norm_num : (0 : ℝ) < 5 / 6))
    rw [show (α + 1 / 2 + 2) / 3 = (2 * α + 5) / 6 by ring,
      show (α + 1 / 2) / 3 + 2 / 3 = α / 3 + 5 / 6 by ring, smul_eq_mul, smul_eq_mul]
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, ← hpi]
    generalize Complex.Gamma (α + 1 / 2) = G, Complex.Gamma (α / 3 + 5 / 6) = G',
      (3 : ℂ) ^ ((2 * α + 5) / 6) = p, (12 : ℂ) ^ ((2 * α + 5) / 6) = q,
      ((2 ^ (2 / 3 : ℝ) : ℝ) : ℂ) ^ (-(α + 1 / 2)) = r at *
    field_simp
    linear_combination Complex.Gamma α * hp
  rw [← hval]
  exact (hasMellin_congr fun _ hx ↦ smul_integral_indicator_mul_airyAi hx).1 h'

/-- **The Mellin transform of `Ai²`** (DLMF 9.11.15): for `Re α > 0`,
`∫₀^∞ t ^ (α - 1) Ai(t) ^ 2 dt = 2 Γ(α) / (√π 12 ^ ((2 α + 5) / 6) Γ(α / 3 + 5 / 6))`. -/
theorem airyAi_sq_mellin {α : ℂ} (hα : 0 < α.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * airyAi t ^ 2 =
      2 * Complex.Gamma α / (√π * 12 ^ ((2 * α + 5) / 6) * Complex.Gamma (α / 3 + 5 / 6)) := by
  simpa only [mellin, smul_eq_mul] using (hasMellin_airyAi_sq hα).2

end TauCeti
