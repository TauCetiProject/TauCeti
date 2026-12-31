/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Pow.NhdsZero
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.NegInvariant
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Stable.Operations
public import TauCeti.Probability.Distributions.Stable.Classification

/-!
# The spectrally positive stable law with Laplace exponent `λ ^ α`

For `1 < α ≤ 2`, the spectrally positive `α`-stable law with Laplace exponent `ψ(λ) = λ ^ α`,
that is `log E e^{-λ X} = λ ^ α` for `λ ≥ 0`, is Nolan's `S₀(α, 1, s_α, m_α)` with
`s_α = (-cos (π α / 2)) ^ (1 / α)` (`stableScale`) and `m_α = s_α tan (π α / 2)`
(`stableLocation`); its `S₁` location is `0`. This file proves the law-level statements: the
Laplace exponent, the characteristic function `E e^{itX} = exp ((-it) ^ α)`, and the value of the
density at the origin,

`p₁(0) = Γ(1 + 1/α) sin (π / α) / π = 1 / (α Γ(1 - 1/α))`,

computed from Fourier inversion with the stretched-exponential integral at a complex rate. The
density `p_t(y) = t^{-1/α} p₁(t^{-1/α} y)` (`stableDensity`) is the scaled density of the law at
time `t` of a spectrally positive `α`-stable Lévy process, whose characteristic function is
`u ↦ exp (t (-iu) ^ α)`.

For `α = 2`, `s_2 = 1`, `m_2 = 0`, the law is the centred normal law of variance `2`, and
`p₁(0) = 1 / (2 √π)`. The definitions are meant for `1 < α ≤ 2`; outside this range they carry
no meaning (`Real.toNNReal` clips a negative power to `0`).

## Main definitions

* `TauCeti.Probability.stableScale`, `TauCeti.Probability.stableLocation`: `s_α` and `m_α`.
* `TauCeti.Probability.stableDensity`: `p_t(y) = t^{-1/α} p₁(t^{-1/α} y)`.

## Main results

* `TauCeti.Probability.stableS1Location_stableScale_stableLocation`: the `S₁` location is `0`.
* `TauCeti.Probability.stableMeasure_one_skew_map_stableScale_div_mul_sub`: for `s > 0`, the affine
  image of `S₀(α, 1, s, m)` that is `S₀(α, 1, s_α, m_α)`.
* `TauCeti.Probability.cgf_id_stableMeasure_stableScale`: `log E e^{-λ X} = λ ^ α` for `λ ≥ 0`.
* `TauCeti.Probability.charFun_stableMeasure_stableScale`: `E e^{itX} = exp ((-it) ^ α)` for
  `t ≥ 0`, written `exp (t ^ α e^{-iπα/2})`;
  `TauCeti.Probability.charFun_stableMeasure_stableScale_eq_exp_cpow` is the formula with the
  principal power, for all real `t`.
* `TauCeti.Probability.charFun_stableMeasure_rpow_inv_mul_stableScale` and
  `TauCeti.Probability.stablePDFReal_rpow_inv_mul_stableScale`: the characteristic function and the
  density of `m + t ^ (1 / α) X`. `TauCeti.Probability.stableS1Location_rpow_inv_mul_stableScale`:
  its `S₁` location is `m`.
* `TauCeti.Probability.stablePDFReal_stableScale_stableLocation_zero`:
  `p₁(0) = Γ(1 + 1/α) sin (π / α) / π`.
* `TauCeti.Probability.stableDensity_one_zero`: `p₁(0) = 1 / (α Γ(1 - 1/α))`, and
  `TauCeti.Probability.stableDensity_zero_right` and `TauCeti.Probability.stableDensity_zero_pos`:
  the value of `p_t(0)` and its positivity.
* `TauCeti.Probability.continuous_stableDensity`: `p_t` is continuous.
* `TauCeti.Probability.cgf_id_stableMeasure_one_skew` and
  `TauCeti.Probability.stablePDFReal_one_skew`: the Laplace exponent and the density of
  `S₀(α, 1, s, m)`, for every scale `s` and location `m`.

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
  simp [stableScale_def]

/-- The Gaussian case: `m_2 = 0`. -/
@[simp]
theorem stableLocation_two : stableLocation 2 = 0 := by
  rw [stableLocation_def, show π * 2 / 2 = π by ring, Real.tan_pi, mul_zero]

/-- The `S₁` location of `S₀(α, 1, s_α, m_α)` is `0`, for every `α`. -/
@[simp]
theorem stableS1Location_stableScale_stableLocation (α : ℝ) :
    stableS1Location α 1 (stableScale α) (stableLocation α) = 0 := by
  rcases eq_or_ne α 1 with rfl | hα
  · have h0 : stableScale 1 = 0 := by simp [stableScale_def]
    rw [h0, stableS1Location_zero_scale, stableLocation_def, h0, NNReal.coe_zero, zero_mul]
  · rw [stableS1Location_of_ne_one hα, stableLocation_def, one_mul, sub_self]

/-- **Normalization of a spectrally positive stable law.** If `Y` has law `S₀(α, 1, s, m)` with
`s > 0`, and `m₁` is its `S₁` location, then `(s_α / s) (Y - m₁)` has law `S₀(α, 1, s_α, m_α)`. For
`1 < α ≤ 2`, `m₁` is the mean of `Y`, and the law obtained is the one with Laplace exponent `λ ^ α`.
If `s_α = 0`, as for `α = 1`, or if `α` is not in `(0, 2]`, both sides are the point mass at `0` or
the zero measure. -/
theorem stableMeasure_one_skew_map_stableScale_div_mul_sub (α : ℝ) {s : ℝ≥0} (hs : s ≠ 0) (m : ℝ) :
    (stableMeasure α 1 s m).map
        (fun x ↦ (stableScale α / s : ℝ) * (x - stableS1Location α 1 s m)) =
      stableMeasure α 1 (stableScale α) (stableLocation α) := by
  by_cases hv : α ∈ Ioc 0 2 ∧ |(1 : ℝ)| ≤ 1
  swap
  · simp [stableMeasure_of_not_valid hv]
  have := isProbabilityMeasure_stableMeasure hv.1 hv.2 s m
  rcases eq_or_ne (stableScale α) 0 with h0 | h0
  · simp [stableLocation_def, h0, stableMeasure_zero_scale hv.1 hv.2, Measure.map_const]
  have hα1 : α ≠ 1 := by
    rintro rfl
    simp [stableScale_def] at h0
  have hs' : (s : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hs
  have hr : (0 : ℝ) < stableScale α / s := by positivity
  have h := stableMeasure_map_affine (α := α) (β := 1) (s := s) (m := m)
    (a := -(stableScale α / s * stableS1Location α 1 s m)) (.inl hr.ne')
  rw [Real.sign_of_pos hr, one_mul] at h
  simp_rw [mul_sub, sub_eq_neg_add]
  rw [h]
  congr 1
  · ext
    simp [hs']
  · rw [stableS1Location_of_ne_one hα1, stableLocation_def]
    field_simp
    ring

/-- **The Laplace exponent of a spectrally positive stable law.** For `1 < α ≤ 2` and `l ≥ 0`, the
law `S₀(α, 1, s, m)` has `log E e^{-l X} = (s / s_α) ^ α l ^ α - l m₁`, where the `S₁` location `m₁`
is its mean. -/
theorem cgf_id_stableMeasure_one_skew (hα : α ∈ Ioc 1 2) (s : ℝ≥0) (m : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    cgf id (stableMeasure α 1 s m) (-l) =
      (s / stableScale α : ℝ) ^ α * l ^ α - l * stableS1Location α 1 s m := by
  rw [cgf_id_stableMeasure_of_ne_one ⟨by linarith [hα.1], hα.2⟩ hα.1.ne' abs_one _ _ (by linarith),
    abs_neg, abs_of_nonneg hl, Real.mul_rpow s.coe_nonneg hl,
    Real.div_rpow s.coe_nonneg (stableScale α).coe_nonneg, stableScale_rpow hα, div_neg]
  ring

/-- **The Laplace exponent.** For `1 < α ≤ 2` and `λ ≥ 0`, the law `S₀(α, 1, s_α, m_α)` has
`log E e^{-λ X} = λ ^ α`. -/
theorem cgf_id_stableMeasure_stableScale (hα : α ∈ Ioc 1 2) {l : ℝ} (hl : 0 ≤ l) :
    cgf id (stableMeasure α 1 (stableScale α) (stableLocation α)) (-l) = l ^ α := by
  simpa [div_self (coe_stableScale_pos hα).ne'] using
    cgf_id_stableMeasure_one_skew hα (stableScale α) (stableLocation α) hl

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

/-- **The characteristic function**, on the whole line. For `1 < α ≤ 2`, the law
`S₀(α, 1, s_α, m_α)` has `E e^{itX} = exp ((-it) ^ α)`, with the principal power. -/
theorem charFun_stableMeasure_stableScale_eq_exp_cpow (hα : α ∈ Ioc 1 2) (t : ℝ) :
    charFun (stableMeasure α 1 (stableScale α) (stableLocation α)) t =
      cexp ((-(t * I)) ^ (α : ℂ)) := by
  rcases le_total 0 t with ht | ht
  · rw [charFun_stableMeasure_stableScale hα ht, neg_ofReal_mul_I_cpow ht]
  · -- For `t ≤ 0` both sides are the conjugates of their values at `-t`.
    have h := congrArg (starRingEnd ℂ)
      (charFun_stableMeasure_stableScale hα (t := -t) (neg_nonneg.2 ht))
    rw [charFun_neg, conj_conj, ← neg_ofReal_mul_I_cpow (neg_nonneg.2 ht), ← exp_conj] at h
    have harg : (-(((-t : ℝ) : ℂ) * I)).arg ≠ π := by simp [arg_eq_pi_iff]
    rw [h, ← conj_ofReal α, ← conj_cpow _ _ harg]
    simp

/-- For `1 < α ≤ 2`, `t ≥ 0` and `m : ℝ`, the law of `m + t ^ (1 / α) X`, where `X` has law
`S₀(α, 1, s_α, m_α)`, has characteristic function `u ↦ exp (i m u) exp (t (-iu) ^ α)`. For `m = 0`
this is the law at time `t` of the spectrally positive Lévy process with Laplace exponent
`λ ^ α`. -/
theorem charFun_stableMeasure_rpow_inv_mul_stableScale (hα : α ∈ Ioc 1 2) {t : ℝ} (ht : 0 ≤ t)
    (m u : ℝ) :
    charFun (stableMeasure α 1 (Real.toNNReal (t ^ α⁻¹) * stableScale α)
      (m + t ^ α⁻¹ * stableLocation α)) u = cexp (m * u * I) * cexp (t * (-(u * I)) ^ (α : ℂ)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  rcases ht.eq_or_lt with rfl | ht
  · simp [Real.zero_rpow (inv_ne_zero hα0.ne'), charFun_dirac,
      stableMeasure_zero_scale ⟨hα0, hα.2⟩, mul_comm (u : ℂ)]
  have hr : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht _
  have h := stableMeasure_map_affine (α := α) (β := 1) (s := stableScale α)
    (m := stableLocation α) (a := m) (.inl hr.ne')
  rw [Real.sign_of_pos hr, one_mul, ← Real.toNNReal_eq_nnNorm_of_nonneg hr.le] at h
  have hz : (-((t ^ α⁻¹ * u : ℝ) * I) : ℂ) = (t ^ α⁻¹ : ℝ) * -(u * I) := by
    push_cast
    ring
  have hpow : ((t ^ α⁻¹ : ℝ) * -(u * I) : ℂ) ^ (α : ℂ) = t * (-(u * I)) ^ (α : ℂ) := by
    rw [ofReal_mul_cpow hr.le, ← ofReal_cpow hr.le, Real.rpow_inv_rpow ht.le hα0.ne']
  rw [← h, charFun_map_affine, charFun_stableMeasure_stableScale_eq_exp_cpow hα, hz, hpow]

/-- For `1 < α ≤ 2`, the rate `b = -e^{-iπα/2}` of the characteristic function on `t ≥ 0` has
`Re b = -cos (π α / 2) > 0`. -/
private theorem re_neg_exp_pos (hα : α ∈ Ioc 1 2) :
    0 < (-cexp (-((π * α / 2 : ℝ) * I))).re := by
  simpa [exp_re] using neg_cos_pos hα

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
  have hIoi : ∫ t in Ioi (0 : ℝ), charFun μ t =
      cexp ((π / 2 - π / α : ℝ) * I) * Gamma (1 / α + 1) := by
    rw [← neg_exp_cpow hα, ← integral_exp_neg_mul_rpow_Ioi_of_re_pos (by linarith [hα.1])
      (re_neg_exp_pos hα)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [charFun_stableMeasure_stableScale hα ht.le]
    congr 1
    ring
  have hval : (cexp ((π / 2 - π / α : ℝ) * I) * Gamma (1 / α + 1)).re =
      Real.sin (π / α) * Real.Gamma (1 / α + 1) := by
    rw [show (1 / (α : ℂ) + 1) = ((1 / α + 1 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal,
      re_mul_ofReal, exp_ofReal_mul_I_re, Real.cos_pi_div_two_sub]
  rw [stablePDFReal_def, Measure.charFunDensity_def]
  simp only [ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  -- By evenness of its real part, the integral of the real part of the characteristic function
  -- is twice the real part of its integral over `t > 0`.
  have hre : ∫ t, (charFun μ t).re = (∫ t, charFun μ t).re := integral_re hint
  rw [← hre, integral_re_charFun_eq_two_mul_re_setIntegral_Ioi hint.integrableOn, hIoi, hval]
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

/-! ### The density at time `t` -/

/-- For `t ≥ 0`, the `S₁` location of the law of `m + t ^ (1 / α) X`, where `X` has law
`S₀(α, 1, s_α, m_α)`, is `m`, for every `α`. -/
theorem stableS1Location_rpow_inv_mul_stableScale {t : ℝ} (ht : 0 ≤ t) (α m : ℝ) :
    stableS1Location α 1 (Real.toNNReal (t ^ α⁻¹) * stableScale α)
      (m + t ^ α⁻¹ * stableLocation α) = m := by
  rcases eq_or_ne α 1 with rfl | hα
  · simp [stableScale_def, stableLocation_def]
  · rw [stableS1Location_of_ne_one hα, stableLocation_def, NNReal.coe_mul,
      Real.coe_toNNReal _ (Real.rpow_nonneg ht _)]
    ring

/-- For `t ≥ 0`, `stableDensity α t (y - m)` is the density at `y` of the law of
`m + t ^ (1 / α) X`, where `X` has law `S₀(α, 1, s_α, m_α)`. At `t = 0` and `α ≠ 0` this law is a
point mass or zero, and both sides are `0` by convention. -/
theorem stablePDFReal_rpow_inv_mul_stableScale {t : ℝ} (ht : 0 ≤ t) (α m y : ℝ) :
    stablePDFReal α 1 (Real.toNNReal (t ^ α⁻¹) * stableScale α) (m + t ^ α⁻¹ * stableLocation α) y =
      stableDensity α t (y - m) := by
  rcases (Real.rpow_nonneg ht α⁻¹).eq_or_lt with hr | hr
  · rw [stableDensity_def, neg_div, one_div, Real.rpow_neg ht, ← hr]
    simp
  have h := stablePDFReal_affine α 1 (stableScale α) (stableLocation α) m (t ^ α⁻¹) y
  rw [Real.sign_of_pos hr, one_mul, ← Real.toNNReal_eq_nnNorm_of_nonneg hr.le, abs_of_pos hr] at h
  rw [h, stableDensity_def, neg_div, one_div, Real.rpow_neg ht, div_eq_inv_mul (y - m)]

/-- The density `stableDensity α t` is continuous, for all `α` and `t`. -/
@[fun_prop]
theorem continuous_stableDensity (α t : ℝ) : Continuous (stableDensity α t) := by
  simp_rw [funext (stableDensity_def α t)]
  exact ((continuous_stablePDFReal _ _ _ _).comp (continuous_const_mul _)).const_mul _

/-- For `1 < α ≤ 2`, `p_t(0) = t^{-1/α} / (α Γ(1 - 1/α))`. -/
theorem stableDensity_zero_right (hα : α ∈ Ioc 1 2) (t : ℝ) :
    stableDensity α t 0 = t ^ (-1 / α) / (α * Real.Gamma (1 - 1 / α)) := by
  rw [stableDensity_def, mul_zero, ← stableDensity_one, stableDensity_one_zero hα, mul_one_div]

/-- For `1 < α ≤ 2` and `t > 0`, `p_t(0) > 0`. -/
theorem stableDensity_zero_pos (hα : α ∈ Ioc 1 2) {t : ℝ} (ht : 0 < t) :
    0 < stableDensity α t 0 := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hG : 0 < Real.Gamma (1 - 1 / α) :=
    Real.Gamma_pos_of_pos (sub_pos.2 ((div_lt_one hα0).2 hα.1))
  rw [stableDensity_zero_right hα]
  positivity

/-! ### The density of a spectrally positive law of any scale and location -/

/-- **The density of a spectrally positive stable law.** For `1 < α ≤ 2`, the density of
`S₀(α, 1, s, m)` is `y ↦ p_t(y - m₁)` with `t = (s / s_α) ^ α`, where the `S₁` location `m₁` is its
mean. For `s = 0`, and for the invalid shapes `α > 2`, both sides are `0` by convention. -/
theorem stablePDFReal_one_skew (hα : 1 < α) (s : ℝ≥0) (m y : ℝ) :
    stablePDFReal α 1 s m y =
      stableDensity α ((s / stableScale α : ℝ) ^ α) (y - stableS1Location α 1 s m) := by
  rcases lt_or_ge 2 α with hα2 | hα2
  · simp [stableDensity_def, stablePDFReal_of_invalid (.inr (.inl hα2))]
  have hσ := (stableScale_pos ⟨hα, hα2⟩).ne'
  have hr : (0 : ℝ) ≤ s / stableScale α := by positivity
  rw [← stablePDFReal_rpow_inv_mul_stableScale (Real.rpow_nonneg hr α),
    Real.rpow_rpow_inv hr (by linarith), ← NNReal.coe_div, Real.toNNReal_coe,
    div_mul_cancel₀ _ hσ, stableS1Location_of_ne_one hα.ne', stableLocation_def, one_mul,
    ← mul_assoc, ← NNReal.coe_mul, div_mul_cancel₀ _ hσ, sub_add_cancel]

/-- The spectrally positive stable law `S₀(α, 1, s_α, m_α)` has stable index `α`. -/
theorem isStableLawWithIndex_stableMeasure_stableScale {α : ℝ} (hα : α ∈ Ioc 1 2) :
    IsStableLawWithIndex α (stableMeasure α 1 (stableScale α) (stableLocation α)) := by
  have hα0 : α ∈ Ioc (0 : ℝ) 2 := ⟨by linarith [hα.1], hα.2⟩
  exact isStableLawWithIndex_stableMeasure hα0 (by simp)
    (stableScale_pos hα) (stableLocation α)
end TauCeti.Probability
