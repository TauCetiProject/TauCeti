/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LogConcave
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# The sharp Poincaré–Wirtinger inequality for log-concave measures on an interval

Let `ν` be a finite measure on `ℝ` with a log-concave density, carried by an interval `[a, b]`.
This file proves, for every `C¹` function `v`,

`∫ (v - ⨍ v ∂ν)² ∂ν ≤ ((b - a) / π)² ∫ (v')² ∂ν`.

The constant is the one of Lebesgue measure on `[a, b]`, where `v(t) = cos (π (t - a) / (b - a))`
gives equality. Marginals of the uniform measure of a convex body are log-concave, so this is the
one-dimensional part of the Payne–Weinberger inequality on convex domains.

## Proof

For a density `p = exp ψ` with `ψ` smooth and `ψ'' ≤ 0`, and `∫ p u = 0`, let `U(t) = ∫ₐᵗ p u`,
which vanishes at both ends. For `k < π / (b - a)` the function
`c(t) = -k tan (k (t - (a + b) / 2))` is smooth on `[a, b]` and solves `c' = -k² - c²`. With
`g = c + ψ' / 2`,

`(2 U u - g U² / p)' - p u² + p u'² / k²`
`= p (u - g U / p)² + (p / k²) (u' + k² U / p)² + (ψ'² / 4 - ψ'' / 2) U² / p ≥ 0`,

and integration over `[a, b]` gives `k² ∫ p u² ≤ ∫ p u'²`. A general concave `ψ` is replaced by
its iterated averages over short intervals, whose second derivative is a second difference of `ψ`.

## Main result

* `MeasureTheory.Measure.HasLogConcaveDensity.integral_sub_average_sq_le`: the inequality.

## References

* L. E. Payne and H. F. Weinberger, *An optimal Poincaré inequality for convex domains*,
  Arch. Rational Mech. Anal. 5 (1960), 286–292.
* M. Bebendorf, *A note on the Poincaré inequality for convex domains*, Z. Anal. Anwendungen 22
  (2003), 751–756.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

namespace TauCeti

/-! ### Smooth weights -/

/-- The function `c(t) = -k tan (k (t - (a + b) / 2))` solves the Riccati equation `c' = -k² - c²`
on `[a, b]` if `k (b - a) < π`. -/
private theorem hasDerivAt_neg_mul_tan {a b k : ℝ} (hk : 0 < k) (hkab : k * (b - a) < Real.pi)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (fun t ↦ -(k * Real.tan (k * (t - (a + b) / 2))))
      (-k ^ 2 - (-(k * Real.tan (k * (t - (a + b) / 2)))) ^ 2) t := by
  have hcos : Real.cos (k * (t - (a + b) / 2)) ≠ 0 := by
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;> nlinarith [ht.1, ht.2]
  have h1 : HasDerivAt (fun t ↦ k * (t - (a + b) / 2)) k t := by
    simpa using ((hasDerivAt_id t).sub_const ((a + b) / 2)).const_mul k
  refine (((Real.hasDerivAt_tan hcos).comp t h1).const_mul k).neg.congr_deriv ?_
  rw [← Real.inv_one_add_tan_sq hcos]
  field_simp
  ring

/-- The pointwise inequality behind the weighted estimate, with `P = exp ψ`, `Q = exp (-ψ)`,
`p = ψ'` and `q = ψ''`: a sum of squares is nonnegative. -/
private theorem mul_sq_sub_le_of_mul_eq_one {k P Q p q c U u u' : ℝ} (hk : 0 < k) (hP : 0 < P)
    (hPQ : P * Q = 1) (hq : q ≤ 0) :
    P * u ^ 2 - (k ^ 2)⁻¹ * (P * u' ^ 2) ≤ 2 * (P * u * u + U * u') -
      ((-k ^ 2 - c ^ 2 + q / 2) * (U ^ 2 * Q) +
        (c + p / 2) * (2 * U * (P * u) * Q + U ^ 2 * (Q * -p))) := by
  have hQ : 0 < Q := pos_of_mul_pos_right (hPQ ▸ one_pos) hP.le
  have h1 : 0 ≤ P * (u - (c + p / 2) * U * Q) ^ 2 := by positivity
  have h2 : 0 ≤ (k ^ 2)⁻¹ * (P * (u' + k ^ 2 * U * Q) ^ 2) := by positivity
  have h3 : 0 ≤ (p ^ 2 / 4 - q / 2) * (U ^ 2 * Q) :=
    mul_nonneg (by nlinarith [sq_nonneg p]) (by positivity)
  have h1' : P * (u - (c + p / 2) * U * Q) ^ 2 =
      P * u ^ 2 - 2 * (c + p / 2) * U * u * (P * Q) +
        (c + p / 2) ^ 2 * U ^ 2 * Q * (P * Q) := by ring
  have h2' : (k ^ 2)⁻¹ * (P * (u' + k ^ 2 * U * Q) ^ 2) =
      (k ^ 2)⁻¹ * (P * u' ^ 2) + 2 * U * u' * (P * Q) + k ^ 2 * U ^ 2 * Q * (P * Q) := by
    field_simp
    ring
  have h4 : (c + p / 2) * (2 * U * (P * u) * Q + U ^ 2 * (Q * -p)) =
      (c + p / 2) * (2 * U * u * (P * Q) - U ^ 2 * Q * p) := by ring
  rw [h1', hPQ] at h1
  rw [h2', hPQ] at h2
  rw [h4, hPQ]
  linarith

/-- The inequality for a smooth log-concave weight `exp ψ` and a function of weighted mean zero,
with a constant `k` below the sharp one. -/
private theorem mul_integral_exp_mul_sq_le_of_integral_eq_zero {a b k : ℝ} (hab : a ≤ b)
    (hk : 0 < k) (hkab : k * (b - a) < Real.pi) {ψ ψ' ψ'' u u' : ℝ → ℝ}
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hψ' : ∀ t, HasDerivAt ψ' (ψ'' t) t)
    (hψ'' : ∀ t ∈ Icc a b, ψ'' t ≤ 0) (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : Continuous u')
    (h0 : ∫ t in a..b, Real.exp (ψ t) * u t = 0) :
    k ^ 2 * ∫ t in a..b, Real.exp (ψ t) * u t ^ 2 ≤ ∫ t in a..b, Real.exp (ψ t) * u' t ^ 2 := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t ↦ (hψ t).continuousAt
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t ↦ (hu t).continuousAt
  set U : ℝ → ℝ := fun t ↦ ∫ s in a..t, Real.exp (ψ s) * u s with hU
  have hUd (t : ℝ) : HasDerivAt U (Real.exp (ψ t) * u t) t :=
    ((Real.continuous_exp.comp hψc).mul huc).integral_hasStrictDerivAt a t |>.hasDerivAt
  set c : ℝ → ℝ := fun t ↦ -(k * Real.tan (k * (t - (a + b) / 2)))
  have hcd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt c (-k ^ 2 - c t ^ 2) t :=
    hasDerivAt_neg_mul_tan hk hkab ht
  set G : ℝ → ℝ := fun t ↦
    2 * (U t * u t) - (c t + ψ' t / 2) * (U t ^ 2 * Real.exp (-ψ t)) with hG
  have hGd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt G
      (2 * (Real.exp (ψ t) * u t * u t + U t * u' t) -
        ((-k ^ 2 - c t ^ 2 + ψ'' t / 2) * (U t ^ 2 * Real.exp (-ψ t)) +
          (c t + ψ' t / 2) * (2 * U t * (Real.exp (ψ t) * u t) * Real.exp (-ψ t) +
            U t ^ 2 * (Real.exp (-ψ t) * -ψ' t)))) t := by
    refine (((hUd t).mul (hu t)).const_mul 2).sub
      (((hcd t ht).add ((hψ' t).div_const 2)).mul
        (((hUd t).pow 2).mul (hψ t).neg.exp)) |>.congr_deriv ?_
    simp
  have hint := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := G)
    (φ := fun t ↦ Real.exp (ψ t) * u t ^ 2 - (k ^ 2)⁻¹ * (Real.exp (ψ t) * u' t ^ 2)) hab
    (fun t ht ↦ (hGd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hGd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
    (Continuous.integrableOn_Icc (by fun_prop)) (fun t ht ↦ ?_)
  · have hGa : G a = 0 := by simp [hG, hU]
    have hGb : G b = 0 := by simp [hG, hU, h0]
    rw [hGa, hGb, sub_zero, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, sub_nonpos] at hint
    rwa [← le_inv_mul_iff₀ (by positivity)]
  · exact mul_sq_sub_le_of_mul_eq_one hk (Real.exp_pos _)
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]) (hψ'' t (Ioo_subset_Icc_self ht))

/-- The inequality for a smooth log-concave weight, in a form homogeneous in the weight. -/
private theorem mul_variance_exp_le {a b k : ℝ} (hab : a ≤ b)
    (hk : 0 < k) (hkab : k * (b - a) < Real.pi) {ψ ψ' ψ'' v v' : ℝ → ℝ}
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hψ' : ∀ t, HasDerivAt ψ' (ψ'' t) t)
    (hψ'' : ∀ t ∈ Icc a b, ψ'' t ≤ 0) (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : Continuous v') :
    k ^ 2 * ((∫ t in a..b, Real.exp (ψ t)) * (∫ t in a..b, Real.exp (ψ t) * v t ^ 2) -
        (∫ t in a..b, Real.exp (ψ t) * v t) ^ 2) ≤
      (∫ t in a..b, Real.exp (ψ t)) * ∫ t in a..b, Real.exp (ψ t) * v' t ^ 2 := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t ↦ (hψ t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t ↦ (hv t).continuousAt
  -- Weighted integrals are integrals with respect to the measure with density `exp ψ`.
  set ν := (volume.restrict (Ioc a b)).withDensity fun t ↦ ENNReal.ofReal (Real.exp (ψ t))
  have hint (w : ℝ → ℝ) : ∫ t, w t ∂ν = ∫ t in a..b, Real.exp (ψ t) * w t := by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le hab]
    simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal
    (Continuous.integrableOn_Ioc (by fun_prop)).hasFiniteIntegral
  have hsupp : ∀ᵐ t ∂ν, t ∈ Icc a b := (withDensity_absolutelyContinuous _ _).ae_le <|
    (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun _ ht ↦ Ioc_subset_Icc_self ht)
  have hv2 : MemLp v 2 ν := (memLp_two_iff_integrable_sq hvc.aestronglyMeasurable).2 <|
    integrable_of_continuousOn_of_measure_compl_eq_zero isCompact_Icc (mem_ae_iff.1 hsupp)
      (hvc.pow 2).continuousOn
  have h := mul_integral_exp_mul_sq_le_of_integral_eq_zero hab hk hkab hψ hψ' hψ''
    (fun t ↦ (hv t).sub_const (⨍ s, v s ∂ν)) hv' (by rw [← hint, integral_sub_average])
  have hvar := hv2.measureReal_univ_mul_integral_norm_sub_average_sq
  have hM : ν.real univ = ∫ t in a..b, Real.exp (ψ t) := by simpa using hint fun _ ↦ 1
  simp only [Real.norm_eq_abs, sq_abs, hint, hM] at hvar
  rw [← hvar, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (hM ▸ measureReal_nonneg)

/-! ### Continuous concave exponents -/

/-- The average of a derivative over `[t, t + h]` is a difference quotient. -/
private theorem integral_comp_add_mul_eq_div {g Γ : ℝ → ℝ} (hg : Continuous g)
    (hΓ : ∀ t, HasDerivAt Γ (g t) t) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..1, g (t + h * s) = (Γ (t + h) - Γ t) / h := by
  have h1 := intervalIntegral.integral_unitInterval_deriv_eq_sub (f := Γ) (f' := g) (z₀ := t)
    (z₁ := h) (by fun_prop) fun s _ ↦ hΓ _
  simp only [smul_eq_mul, mul_comm _ h] at h1
  rw [eq_div_iff hh, mul_comm, h1]

/-- The iterated average of a continuous function over intervals of length `h`. -/
private noncomputable def doubleAverage (ψ : ℝ → ℝ) (h t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ψ (t + h * r + h * s)

private theorem continuous_doubleAverage {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Continuous fun q : ℝ × ℝ ↦ doubleAverage ψ q.1 q.2 := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (q : (ℝ × ℝ) × ℝ) s ↦ ψ (q.1.2 + q.1.1 * q.2 + q.1.1 * s)) ?_ 0 1
  fun_prop

private theorem doubleAverage_zero (ψ : ℝ → ℝ) (t : ℝ) : doubleAverage ψ 0 t = ψ t := by
  simp [doubleAverage]

/-- The second difference quotient of a differentiable function is differentiable, and its
derivative is the second difference quotient of the derivative. -/
private theorem hasDerivAt_secondDifferenceQuotient {F F' : ℝ → ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t) (h t : ℝ) :
    HasDerivAt (fun t ↦ (F (t + h + h) - F (t + h) - (F (t + h) - F t)) / h / h)
      ((F' (t + h + h) - F' (t + h) - (F' (t + h) - F' t)) / h / h) t := by
  have h1 : HasDerivAt (fun t ↦ F (t + h)) (F' (t + h)) t := (hF (t + h)).comp_add_const t h
  have h2 : HasDerivAt (fun t ↦ F (t + h + h)) (F' (t + h + h)) t :=
    ((hF (t + h + h)).comp_add_const (t + h) h).comp_add_const t h
  exact (((h2.sub h1).sub (h1.sub (hF t))).div_const h).div_const h

/-- The iterated average is twice differentiable, and its second derivative is a second
difference quotient. -/
private theorem exists_hasDerivAt_doubleAverage {ψ : ℝ → ℝ} (hψ : Continuous ψ) {h : ℝ}
    (hh : h ≠ 0) : ∃ φ : ℝ → ℝ, (∀ t, HasDerivAt (doubleAverage ψ h) (φ t) t) ∧
      ∀ t, HasDerivAt φ ((ψ (t + h + h) - ψ (t + h) - (ψ (t + h) - ψ t)) / h / h) t := by
  set Φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ψ s
  have hΦ (t : ℝ) : HasDerivAt Φ (ψ t) t := (hψ.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun t ↦ (hΦ t).continuousAt
  set Θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Φ s
  have hΘ (t : ℝ) : HasDerivAt Θ (Φ t) t := (hΦc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have heq : doubleAverage ψ h =
      fun t ↦ (Θ (t + h + h) - Θ (t + h) - (Θ (t + h) - Θ t)) / h / h := by
    ext t
    have hin (r : ℝ) : ∫ s in (0 : ℝ)..1, ψ (t + h * r + h * s) =
        (fun x ↦ (Φ (x + h) - Φ x) / h) (t + h * r) :=
      integral_comp_add_mul_eq_div hψ hΦ hh _
    rw [doubleAverage, intervalIntegral.integral_congr fun r _ ↦ hin r,
      integral_comp_add_mul_eq_div (Γ := fun x ↦ (Θ (x + h) - Θ x) / h) (by fun_prop)
        (fun x ↦ (((hΘ (x + h)).comp_add_const x h).sub (hΘ x)).div_const h) hh]
    ring
  refine ⟨fun t ↦ (Φ (t + h + h) - Φ (t + h) - (Φ (t + h) - Φ t)) / h / h, ?_,
    hasDerivAt_secondDifferenceQuotient hΦ h⟩
  rw [heq]
  exact hasDerivAt_secondDifferenceQuotient hΘ h

/-- The inequality for a weight `exp ψ` with `ψ` continuous and concave on a neighbourhood of
`[a, b]` to the right. -/
private theorem mul_variance_exp_le_of_concaveOn {a b b' k : ℝ} (hab : a ≤ b) (hb : b < b')
    (hk : 0 < k) (hkab : k * (b - a) < Real.pi) {ψ v v' : ℝ → ℝ} (hψ : Continuous ψ)
    (hψc : ConcaveOn ℝ (Icc a b') ψ) (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : Continuous v') :
    k ^ 2 * ((∫ t in a..b, Real.exp (ψ t)) * (∫ t in a..b, Real.exp (ψ t) * v t ^ 2) -
        (∫ t in a..b, Real.exp (ψ t) * v t) ^ 2) ≤
      (∫ t in a..b, Real.exp (ψ t)) * ∫ t in a..b, Real.exp (ψ t) * v' t ^ 2 := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t ↦ (hv t).continuousAt
  have hF := continuous_doubleAverage hψ
  -- Weighted integrals depend continuously on the averaging length.
  have hcont {w : ℝ → ℝ} (hw : Continuous w) :
      Tendsto (fun h ↦ ∫ t in a..b, Real.exp (doubleAverage ψ h t) * w t) (𝓝[>] 0)
        (𝓝 (∫ t in a..b, Real.exp (ψ t) * w t)) := by
    have h := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun h t ↦ Real.exp (doubleAverage ψ h t) * w t) (μ := volume)
      ((Real.continuous_exp.comp hF).mul (hw.comp continuous_snd)) a b).tendsto 0
    simp only [doubleAverage_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hone := hcont (w := fun _ ↦ 1) continuous_const
  simp only [mul_one] at hone
  refine le_of_tendsto_of_tendsto
    (((hone.mul (hcont (hvc.pow 2))).sub ((hcont hvc).pow 2)).const_mul (k ^ 2))
    (hone.mul (hcont (hv'.pow 2))) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (b' - b) / 2 by linarith)] with h hh
  obtain ⟨φ, hφ, hφ'⟩ := exists_hasDerivAt_doubleAverage hψ hh.1.ne'
  refine mul_variance_exp_le hab hk hkab hφ hφ' (fun t ht ↦ ?_) hv hv'
  have hmid := hψc.2 (show t ∈ Icc a b' from ⟨ht.1, by linarith [ht.2, hh.1, hh.2]⟩)
    (show t + h + h ∈ Icc a b' from ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show 1 / 2 * t + 1 / 2 * (t + h + h) = t + h by ring] at hmid
  exact div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.1.le) hh.1.le

/-! ### Measures with a log-concave density -/

/-- The inequality on a compact interval inside the open interval where the density is positive
and finite. -/
private theorem LogConcave.mul_variance_withDensity_le {f : ℝ → ℝ≥0∞} (hf : LogConcave f)
    {α β a b k : ℝ} (hpos : ∀ t ∈ Ioo α β, f t ≠ 0 ∧ f t ≠ ∞) (ha : α < a) (hab : a ≤ b)
    (hb : b < β) (hk : 0 < k) (hkab : k * (b - a) < Real.pi) {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    k ^ 2 * ((∫ _ in Icc a b, (1 : ℝ) ∂volume.withDensity f) *
          (∫ t in Icc a b, v t ^ 2 ∂volume.withDensity f) -
        (∫ t in Icc a b, v t ∂volume.withDensity f) ^ 2) ≤
      (∫ _ in Icc a b, (1 : ℝ) ∂volume.withDensity f) *
        ∫ t in Icc a b, deriv v t ^ 2 ∂volume.withDensity f := by
  obtain ⟨b', hbb', hb'⟩ := exists_between hb
  have hsub : Icc a b' ⊆ Ioo α β := Icc_subset_Ioo ha hb'
  set ψ₀ : ℝ → ℝ := fun t ↦ Real.log (f t).toReal
  have hconc : ConcaveOn ℝ (Ioo α β) ψ₀ := hf.concaveOn_log_toReal (convex_Ioo α β)
    (fun t ht ↦ (hpos t ht).1) fun t ht ↦ (hpos t ht).2
  -- Extend the exponent continuously by constants beyond `[a, b']`.
  set ψ : ℝ → ℝ := IccExtend (hab.trans hbb'.le) ((Icc a b').domRestrict ψ₀)
  have hψ : Continuous ψ :=
    ((hconc.continuousOn isOpen_Ioo).mono hsub).domRestrict.Icc_extend'
  have hψeq : EqOn ψ₀ ψ (Icc a b') := fun t ht ↦
    (IccExtend_of_mem (hab.trans hbb'.le) ((Icc a b').domRestrict ψ₀) ht).symm
  have hint (w : ℝ → ℝ) : ∫ t in Icc a b, w t ∂volume.withDensity f =
      ∫ t in a..b, Real.exp (ψ t) * w t := by
    have hmem {t : ℝ} (ht : t ∈ Icc a b) : t ∈ Icc a b' := ⟨ht.1, ht.2.trans hbb'.le⟩
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hf.measurable
      ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun t ht ↦
        (hpos t (hsub (hmem ht))).2.lt_top)) _ measurableSet_Icc,
      intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have := hpos t (hsub (hmem ht))
    simp only [smul_eq_mul, ← hψeq (hmem ht), ψ₀,
      Real.exp_log (ENNReal.toReal_pos this.1 this.2)]
  simp only [hint, mul_one]
  exact mul_variance_exp_le_of_concaveOn hab hbb' hk hkab hψ
    ((hconc.subset hsub (convex_Icc a b')).congr hψeq)
    (fun t ↦ (hv.differentiable one_ne_zero t).hasDerivAt) (hv.continuous_deriv le_rfl)

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

/-- The inequality with a constant `k` below the sharp one. -/
private theorem mul_integral_mul_integral_sub_average_sq_le {f : ℝ → ℝ≥0∞} (hf : LogConcave f)
    [IsFiniteMeasure (volume.withDensity f)] (h0 : volume.withDensity f ≠ 0) {a b : ℝ}
    (hsupp : ∀ᵐ t ∂volume.withDensity f, t ∈ Icc a b) {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    {k : ℝ} (hk : 0 < k) (hkab : k * (b - a) < Real.pi) :
    k ^ 2 * ((∫ _, (1 : ℝ) ∂volume.withDensity f) * (∫ t, v t ^ 2 ∂volume.withDensity f) -
        (∫ t, v t ∂volume.withDensity f) ^ 2) ≤
      (∫ _, (1 : ℝ) ∂volume.withDensity f) * ∫ t, deriv v t ^ 2 ∂volume.withDensity f := by
  obtain ⟨α, β, haα, hαβ, hβb, hpos, hres⟩ := hf.exists_Ioo_forall_ne_zero_and_ne_top h0 hsupp
  set ν := volume.withDensity f
  -- Exhaust the open interval by compact intervals.
  have hlim {w : ℝ → ℝ} (hw : Continuous w) :
      Tendsto (fun s ↦ ∫ t in Icc (α + s) (β - s), w t ∂ν) (𝓝[>] 0) (𝓝 (∫ t, w t ∂ν)) := by
    have hint : Integrable w ν := integrable_of_continuousOn_of_measure_compl_eq_zero
      isCompact_Icc (mem_ae_iff.1 hsupp) hw.continuousOn
    have hα : Tendsto (fun s ↦ α + s) (𝓝[>] 0) (𝓝 α) :=
      (Continuous.tendsto' (by fun_prop) 0 α (by simp)).mono_left nhdsWithin_le_nhds
    have hβ : Tendsto (fun s ↦ β - s) (𝓝[>] 0) (𝓝 β) :=
      (Continuous.tendsto' (by fun_prop) 0 β (by simp)).mono_left nhdsWithin_le_nhds
    have hcover := aecover_Ioo_of_Icc (μ := ν) hα hβ
    rw [hres] at hcover
    exact hcover.integral_tendsto_of_countably_generated hint
  refine le_of_tendsto_of_tendsto
    ((((hlim continuous_const).mul (hlim (hv.continuous.pow 2))).sub
      ((hlim hv.continuous).pow 2)).const_mul (k ^ 2))
    ((hlim continuous_const).mul (hlim ((hv.continuous_deriv le_rfl).pow 2))) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (β - α) / 2 by linarith)] with s hs
  refine hf.mul_variance_withDensity_le hpos (by linarith [hs.1]) (by linarith [hs.2])
    (by linarith [hs.1]) hk (lt_of_le_of_lt ?_ hkab) hv
  gcongr <;> linarith [hs.1]

/-- **The sharp Poincaré–Wirtinger inequality for log-concave measures on an interval.** Let `ν`
be a measure on `ℝ` with a log-concave density, carried by `[a, b]`. The integral of the squared
deviation of a `C¹` function `v` from its mean is at most `((b - a) / π)²` times the integral of
`(v')²`. The content is for finite `ν`; for infinite `ν` both integrals have the default value
`0`. -/
theorem HasLogConcaveDensity.integral_sub_average_sq_le {ν : Measure ℝ}
    (hν : ν.HasLogConcaveDensity volume) {a b : ℝ} (hsupp : ∀ᵐ t ∂ν, t ∈ Icc a b)
    {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) :
    ∫ t, (v t - ⨍ s, v s ∂ν) ^ 2 ∂ν ≤ ((b - a) / Real.pi) ^ 2 * ∫ t, deriv v t ^ 2 ∂ν := by
  rcases eq_or_ne ν 0 with rfl | h0
  · simp
  obtain ⟨f, -, hf, rfl⟩ := hasLogConcaveDensity_iff.1 hν
  by_cases hfin : IsFiniteMeasure (volume.withDensity f)
  swap
  · rw [hf.integral_withDensity_eq_zero_of_not_isFiniteMeasure hsupp hfin,
      hf.integral_withDensity_eq_zero_of_not_isFiniteMeasure hsupp hfin, mul_zero]
  obtain ⟨α, β, haα, hαβ, hβb, -⟩ := hf.exists_Ioo_forall_ne_zero_and_ne_top h0 hsupp
  set ν := volume.withDensity f
  have hab : 0 < b - a := by linarith
  have hv2 : MemLp v 2 ν := (memLp_two_iff_integrable_sq hv.continuous.aestronglyMeasurable).2 <|
    integrable_of_continuousOn_of_measure_compl_eq_zero isCompact_Icc (mem_ae_iff.1 hsupp)
      (hv.continuous.pow 2).continuousOn
  have hM : 0 < ∫ _, (1 : ℝ) ∂ν := by
    have : NeZero ν := ⟨h0⟩
    simp
  have hk0 : 0 < Real.pi / (b - a) := div_pos Real.pi_pos hab
  -- Let the constant tend to `π / (b - a)`.
  have hsharp : (Real.pi / (b - a)) ^ 2 *
      ((∫ _, (1 : ℝ) ∂ν) * ∫ t, (v t - ⨍ s, v s ∂ν) ^ 2 ∂ν) ≤
        (∫ _, (1 : ℝ) ∂ν) * ∫ t, deriv v t ^ 2 ∂ν := by
    refine le_of_tendsto (((continuous_pow 2).mul continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds : Tendsto (fun k : ℝ ↦ k ^ 2 * _) (𝓝[<] (Real.pi / (b - a))) _) ?_
    filter_upwards [Ioo_mem_nhdsLT hk0] with k hk
    have hvar := hv2.measureReal_univ_mul_integral_norm_sub_average_sq
    simp only [Real.norm_eq_abs, sq_abs, show ν.real univ = ∫ _, (1 : ℝ) ∂ν by simp] at hvar
    rw [hvar]
    exact mul_integral_mul_integral_sub_average_sq_le hf h0 hsupp hv hk.1
      ((lt_div_iff₀ hab).1 hk.2)
  rw [mul_left_comm, mul_le_mul_iff_right₀ hM, ← le_inv_mul_iff₀ (pow_pos hk0 2), ← inv_pow,
    inv_div] at hsharp
  exact hsharp

end MeasureTheory.Measure
