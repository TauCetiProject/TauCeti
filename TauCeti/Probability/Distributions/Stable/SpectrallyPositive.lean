/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# The spectrally positive stable law with Laplace exponent `λ ^ α`

For `1 < α ≤ 2`, the spectrally positive `α`-stable law with Laplace exponent `ψ(λ) = λ ^ α`,
that is `log E e^{-λ X} = λ ^ α` for `λ ≥ 0`, is Nolan's `S₀(α, 1, s_α, m_α)` with
`s_α = (-cos (π α / 2)) ^ (1 / α)` (`stableScale`) and `m_α = s_α tan (π α / 2)`
(`stableLocation`); its `S₁` location is `0`. This file proves the law-level statements: the
Laplace exponent, the characteristic function `E e^{itX} = exp ((-it) ^ α)` for `t ≥ 0`, and
the value of the density at the origin,

`p₁(0) = Γ(1 + 1/α) sin (π / α) / π = 1 / (α Γ(1 - 1/α))`,

computed from Fourier inversion with the stretched-exponential integral at a complex rate. The
density `p_t(y) = t^{-1/α} p₁(t^{-1/α} y)` (`stableDensity`) is the scaled density of the law at
time `t` of a spectrally positive `α`-stable Lévy process.

For `α = 2`, `s_2 = 1`, `m_2 = 0`, the law is the centred normal law of variance `2`, and
`p₁(0) = 1 / (2 √π)`. The definitions are meant for `1 < α ≤ 2`; outside this range they carry
no meaning (`Real.toNNReal` clips a negative power to `0`).

## Main definitions

* `TauCeti.Probability.stableScale`, `TauCeti.Probability.stableLocation`: `s_α` and `m_α`.
* `TauCeti.Probability.stableDensity`: `p_t(y) = t^{-1/α} p₁(t^{-1/α} y)`.

## Main results

* `TauCeti.Probability.stableS1Location_stableScale_stableLocation`: the `S₁` location is `0`.
* `TauCeti.Probability.cgf_id_stableMeasure_stableScale`: `log E e^{-λ X} = λ ^ α` for `λ ≥ 0`.
* `TauCeti.Probability.charFun_stableMeasure_stableScale`: `E e^{itX} = exp ((-it) ^ α)` for
  `t ≥ 0`, written `exp (t ^ α e^{-iπα/2})`.
* `TauCeti.Probability.stablePDFReal_stableScale_stableLocation_zero`:
  `p₁(0) = Γ(1 + 1/α) sin (π / α) / π`.
* `TauCeti.Probability.stableDensity_one_zero`: `p₁(0) = 1 / (α Γ(1 - 1/α))`.

## References

* I. Kortchemski, A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees, in *Séminaire de Probabilités XLV*, Lecture Notes in Math. 2078,
  Springer, 2013, pp. 537–558, (6)–(7), p. 546.
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281, Société Mathématique de France, 2002, §1.1, p. 19.
* J. P. Nolan, *Univariate Stable Distributions: Models for Heavy Tailed Data*, Springer, 2020,
  chapter 1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Complex
open scoped NNReal ENNReal Real

namespace TauCeti.Probability

variable {α : ℝ}

/-- The `S₀` scale `s_α = (-cos (π α / 2)) ^ (1 / α)` of the spectrally positive `α`-stable law
with Laplace exponent `λ ^ α`. It is meant for `1 < α ≤ 2`, where the base is positive. -/
def stableScale (α : ℝ) : ℝ≥0 :=
  Real.toNNReal ((-Real.cos (π * α / 2)) ^ (1 / α))

/-- The `S₀` location `m_α = s_α tan (π α / 2)` of the spectrally positive `α`-stable law with
Laplace exponent `λ ^ α`; its `S₁` location is `0`. -/
def stableLocation (α : ℝ) : ℝ :=
  stableScale α * Real.tan (π * α / 2)

/-- The density `p_t(y) = t^{-1/α} p₁(t^{-1/α} y)` at time `t`, where `p₁` is the density
`stablePDFReal α 1 s_α m_α` of the spectrally positive `α`-stable law with Laplace exponent
`λ ^ α`. -/
def stableDensity (α t y : ℝ) : ℝ :=
  t ^ (-1 / α) * stablePDFReal α 1 (stableScale α) (stableLocation α) (t ^ (-1 / α) * y)

theorem stableScale_def (α : ℝ) :
    stableScale α = Real.toNNReal ((-Real.cos (π * α / 2)) ^ (1 / α)) := by
  rw [stableScale]

theorem stableLocation_def (α : ℝ) : stableLocation α = stableScale α * Real.tan (π * α / 2) := by
  rw [stableLocation]

theorem stableDensity_def (α t y : ℝ) : stableDensity α t y =
    t ^ (-1 / α) * stablePDFReal α 1 (stableScale α) (stableLocation α) (t ^ (-1 / α) * y) := by
  rw [stableDensity]

/-- At time `1` the density is the `S₀` density `stablePDFReal α 1 s_α m_α`. -/
@[simp]
theorem stableDensity_one (α y : ℝ) :
    stableDensity α 1 y = stablePDFReal α 1 (stableScale α) (stableLocation α) y := by
  rw [stableDensity_def, Real.one_rpow, one_mul, one_mul]

/-- For `1 < α ≤ 2`, `π α / 2 ∈ (π/2, π]`, so `-cos (π α / 2) > 0`. -/
private theorem neg_cos_pos (hα : α ∈ Ioc 1 2) : 0 < -Real.cos (π * α / 2) := by
  have := Real.pi_pos
  refine neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_) <;> nlinarith [hα.1, hα.2]

/-- For `1 < α ≤ 2`, `s_α = (-cos (π α / 2)) ^ (1 / α)`. -/
theorem coe_stableScale (hα : α ∈ Ioc 1 2) :
    (stableScale α : ℝ) = (-Real.cos (π * α / 2)) ^ (1 / α) := by
  rw [stableScale_def, Real.coe_toNNReal _ (Real.rpow_nonneg (neg_cos_pos hα).le _)]

/-- For `1 < α ≤ 2` the scale `s_α` is positive, as a real number. -/
theorem coe_stableScale_pos (hα : α ∈ Ioc 1 2) : 0 < (stableScale α : ℝ) := by
  rw [coe_stableScale hα]
  exact Real.rpow_pos_of_pos (neg_cos_pos hα) _

/-- For `1 < α ≤ 2` the scale `s_α` is positive. -/
theorem stableScale_pos (hα : α ∈ Ioc 1 2) : 0 < stableScale α :=
  NNReal.coe_pos.mp (coe_stableScale_pos hα)

/-- For `1 < α ≤ 2`, `s_α ^ α = -cos (π α / 2)`. -/
theorem stableScale_rpow (hα : α ∈ Ioc 1 2) :
    (stableScale α : ℝ) ^ α = -Real.cos (π * α / 2) := by
  rw [coe_stableScale hα, one_div, Real.rpow_inv_rpow (neg_cos_pos hα).le (by linarith [hα.1])]

/-- The Gaussian case: `s_2 = 1`. -/
@[simp]
theorem stableScale_two : stableScale 2 = 1 := by
  rw [stableScale_def, show π * 2 / 2 = π by ring, Real.cos_pi, neg_neg, Real.one_rpow,
    Real.toNNReal_one]

/-- The Gaussian case: `m_2 = 0`. -/
@[simp]
theorem stableLocation_two : stableLocation 2 = 0 := by
  rw [stableLocation_def, show π * 2 / 2 = π by ring, Real.tan_pi, mul_zero]

/-- The `S₁` location of `S₀(α, 1, s_α, m_α)` is `0`, for every `α`. -/
@[simp]
theorem stableS1Location_stableScale_stableLocation (α : ℝ) :
    stableS1Location α 1 (stableScale α) (stableLocation α) = 0 := by
  rcases eq_or_ne α 1 with rfl | hα
  · have h0 : stableScale 1 = 0 := by
      rw [stableScale_def, mul_one, Real.cos_pi_div_two, neg_zero, div_one,
        Real.zero_rpow one_ne_zero, Real.toNNReal_zero]
    rw [h0, stableS1Location_zero_scale, stableLocation_def, h0, NNReal.coe_zero, zero_mul]
  · rw [stableS1Location_of_ne_one hα, stableLocation_def, one_mul, sub_self]

/-- **The Laplace exponent.** For `1 < α ≤ 2` and `λ ≥ 0`, the law `S₀(α, 1, s_α, m_α)` has
`log E e^{-λ X} = λ ^ α`. -/
theorem cgf_id_stableMeasure_stableScale (hα : α ∈ Ioc 1 2) {l : ℝ} (hl : 0 ≤ l) :
    cgf id (stableMeasure α 1 (stableScale α) (stableLocation α)) (-l) = l ^ α := by
  have hcos : Real.cos (π * α / 2) ≠ 0 := by linarith [neg_cos_pos hα]
  rw [cgf_id_stableMeasure_of_ne_one ⟨by linarith [hα.1], hα.2⟩ (by linarith [hα.1]) abs_one _ _
    (by linarith), stableS1Location_stableScale_stableLocation, abs_neg, abs_of_nonneg hl,
    Real.mul_rpow (stableScale α).coe_nonneg hl, stableScale_rpow hα]
  field_simp
  ring

/-- **The characteristic function.** For `1 < α ≤ 2` and `t ≥ 0`, the law `S₀(α, 1, s_α, m_α)`
has `E e^{itX} = exp (t ^ α e^{-iπα/2}) = exp ((-it) ^ α)`. -/
theorem charFun_stableMeasure_stableScale (hα : α ∈ Ioc 1 2) {t : ℝ} (ht : 0 ≤ t) :
    charFun (stableMeasure α 1 (stableScale α) (stableLocation α)) t =
      cexp ((t ^ α : ℝ) * cexp (-((π * α / 2 : ℝ) * I))) := by
  have hα0 : α ≠ 0 := by linarith [hα.1]
  rw [charFun_stableMeasure ⟨by linarith [hα.1], hα.2⟩ (by simp)]
  rcases ht.eq_or_lt with rfl | ht
  · simp [Real.zero_rpow hα0]
  have hst : 0 < (stableScale α : ℝ) * t := mul_pos (coe_stableScale_pos hα) ht
  have hcos : Real.cos (π * α / 2) ≠ 0 := by linarith [neg_cos_pos hα]
  have hpow : |(stableScale α : ℝ) * t| ^ α = -Real.cos (π * α / 2) * t ^ α := by
    rw [abs_of_pos hst, Real.mul_rpow (stableScale α).coe_nonneg ht.le, stableScale_rpow hα]
  have he : cexp (-((π * α / 2 : ℝ) * I)) =
      (Real.cos (π * α / 2) : ℂ) - (Real.sin (π * α / 2) : ℂ) * I := by
    rw [← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [stableCharacteristicExponent_of_ne_one_of_ne_zero (by linarith [hα.1]) 1 hst.ne',
    Real.sign_of_pos hst, hpow,
    stableLocation_def, he, Real.tan_eq_sin_div_cos]
  congr 1
  generalize Real.cos (π * α / 2) = c at hcos ⊢
  generalize Real.sin (π * α / 2) = d
  have hc : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hcos
  push_cast
  field_simp
  ring

/-- For `1 < α ≤ 2`, the rate `b = -e^{-iπα/2}` of the characteristic function on `t ≥ 0` has
`Re b = -cos (π α / 2) > 0`. -/
private theorem re_neg_exp_pos (hα : α ∈ Ioc 1 2) :
    0 < (-cexp (-((π * α / 2 : ℝ) * I))).re := by
  rw [← neg_mul, ← ofReal_neg, neg_re, exp_ofReal_mul_I_re, Real.cos_neg]
  exact neg_cos_pos hα

/-- The principal power `(-e^{-iπα/2}) ^ (-1/α) = e^{i(π/2 - π/α)}`, for `1 < α ≤ 2`. -/
private theorem neg_exp_cpow (hα : α ∈ Ioc 1 2) :
    (-cexp (-((π * α / 2 : ℝ) * I))) ^ (-1 / (α : ℂ)) = cexp ((π / 2 - π / α : ℝ) * I) := by
  have hα0 : α ≠ 0 := by linarith [hα.1]
  have hb : -cexp (-((π * α / 2 : ℝ) * I)) = cexp ((π - π * α / 2 : ℝ) * I) := by
    rw [ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I, exp_neg]
    ring
  have h1 : -π < (((π - π * α / 2 : ℝ) : ℂ) * I).im := by
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one]
    nlinarith [Real.pi_pos, hα.2]
  have h2 : (((π - π * α / 2 : ℝ) : ℂ) * I).im ≤ π := by
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one]
    nlinarith [Real.pi_pos, hα.1]
  rw [hb, cpow_def_of_ne_zero (exp_ne_zero _), log_exp h1 h2]
  congr 1
  push_cast
  field_simp
  ring

/-- **The density at the origin.** For `1 < α ≤ 2`, the density of `S₀(α, 1, s_α, m_α)` at `0`
is `Γ(1 + 1/α) sin (π / α) / π`. -/
theorem stablePDFReal_stableScale_stableLocation_zero (hα : α ∈ Ioc 1 2) :
    stablePDFReal α 1 (stableScale α) (stableLocation α) 0 =
      Real.Gamma (1 / α + 1) * Real.sin (π / α) / π := by
  set μ := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hint : Integrable (charFun μ) :=
    integrable_charFun_stableMeasure α 1 (stableScale_pos hα) _
  -- The real part of the characteristic function is even.
  have heven : ∀ t, (charFun μ t).re = (charFun μ |t|).re := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, charFun_neg, conj_re]
  have hIoi : ∫ t in Ioi (0 : ℝ), charFun μ t =
      cexp ((π / 2 - π / α : ℝ) * I) * Gamma (1 / α + 1) := by
    rw [← neg_exp_cpow hα, ← integral_exp_neg_mul_rpow_Ioi_of_re_pos (by linarith [hα.1])
      (re_neg_exp_pos hα)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [charFun_stableMeasure_stableScale hα ht.le]
    ring_nf
  have hre : ∀ {s : Set ℝ}, ∫ t in s, (charFun μ t).re = (∫ t in s, charFun μ t).re :=
    fun {s} => integral_re hint.integrableOn
  -- By evenness, the integral of the real part is twice its integral over `t > 0`.
  have hsym : ∫ t, (charFun μ t).re = 2 * (∫ t in Ioi (0 : ℝ), charFun μ t).re := by
    rw [integral_congr_ae (ae_of_all _ heven),
      integral_comp_abs (f := fun u ↦ (charFun μ u).re), hre]
  have hval : (cexp ((π / 2 - π / α : ℝ) * I) * Gamma (1 / α + 1)).re =
      Real.sin (π / α) * Real.Gamma (1 / α + 1) := by
    rw [← Real.cos_pi_div_two_sub, ← exp_ofReal_mul_I_re, ← re_mul_ofReal, ← Gamma_ofReal,
      ofReal_add, ofReal_div, ofReal_one]
  rw [stablePDFReal_def, Measure.charFunDensity_def]
  simp only [ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  rw [← setIntegral_univ, ← hre, setIntegral_univ, hsym, hIoi, hval]
  field_simp

/-- **`p₁(0) = 1 / (α Γ(1 - 1/α))`.** For `1 < α ≤ 2`, the density at time `1` of the spectrally
positive `α`-stable law with Laplace exponent `λ ^ α` takes the value `1 / (α Γ(1 - 1/α))` at
the origin; by Euler's reflection formula this is `Γ(1 + 1/α) sin (π / α) / π`
(`stablePDFReal_stableScale_stableLocation_zero`). -/
theorem stableDensity_one_zero (hα : α ∈ Ioc 1 2) :
    stableDensity α 1 0 = 1 / (α * Real.Gamma (1 - 1 / α)) := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hsin : 0 < Real.sin (π / α) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by linarith [hα.1]))
  have hG : 0 < Real.Gamma (1 - 1 / α) :=
    Real.Gamma_pos_of_pos (by rw [sub_pos, div_lt_one hα0]; exact hα.1)
  have hrefl : Real.Gamma (1 / α) * Real.Gamma (1 - 1 / α) = π / Real.sin (π / α) := by
    rw [Real.Gamma_mul_Gamma_one_sub, mul_one_div]
  rw [stableDensity_one, stablePDFReal_stableScale_stableLocation_zero hα,
    Real.Gamma_add_one (one_div_ne_zero hα0.ne'), eq_div_iff (by positivity)]
  field_simp at hrefl ⊢
  linear_combination hrefl

end TauCeti.Probability
