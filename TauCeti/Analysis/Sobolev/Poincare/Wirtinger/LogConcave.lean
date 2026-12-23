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
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Order.OpenInterval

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
    (hQ : 0 < Q) (hPQ : P * Q = 1) (hq : q ≤ 0) :
    P * u ^ 2 - (k ^ 2)⁻¹ * (P * u' ^ 2) ≤ 2 * (P * u * u + U * u') -
      ((-k ^ 2 - c ^ 2 + q / 2) * (U ^ 2 * Q) +
        (c + p / 2) * (2 * U * (P * u) * Q + U ^ 2 * (Q * -p))) := by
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
  · exact mul_sq_sub_le_of_mul_eq_one hk (Real.exp_pos _) (Real.exp_pos _)
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]) (hψ'' t (Ioo_subset_Icc_self ht))

/-- The inequality for a smooth log-concave weight, in a form homogeneous in the weight. -/
private theorem mul_variance_exp_le {a b k : ℝ} (hab : a ≤ b)
    (hk : 0 < k) (hkab : k * (b - a) < Real.pi) {ψ ψ' ψ'' v v' : ℝ → ℝ}
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hψ' : ∀ t, HasDerivAt ψ' (ψ'' t) t)
    (hψ'' : ∀ t ∈ Icc a b, ψ'' t ≤ 0) (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : Continuous v') :
    k ^ 2 * ((∫ t in a..b, Real.exp (ψ t)) * (∫ t in a..b, Real.exp (ψ t) * v t ^ 2) -
        (∫ t in a..b, Real.exp (ψ t) * v t) ^ 2) ≤
      (∫ t in a..b, Real.exp (ψ t)) * ∫ t in a..b, Real.exp (ψ t) * v' t ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t ↦ (hψ t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t ↦ (hv t).continuousAt
  set M := ∫ t in a..b, Real.exp (ψ t) with hM
  set A := ∫ t in a..b, Real.exp (ψ t) * v t with hA
  have hMpos : 0 < M := intervalIntegral.intervalIntegral_pos_of_pos
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t ↦ Real.exp_pos _) hab'
  have h0 : ∫ t in a..b, Real.exp (ψ t) * (v t - A / M) = 0 := by
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const,
      ← hM, ← hA, mul_div_cancel₀ _ hMpos.ne', sub_self]
  have h := mul_integral_exp_mul_sq_le_of_integral_eq_zero hab hk hkab hψ hψ' hψ''
    (fun t ↦ (hv t).sub_const (A / M)) hv' h0
  have hsq : ∫ t in a..b, Real.exp (ψ t) * (v t - A / M) ^ 2 =
      (∫ t in a..b, Real.exp (ψ t) * v t ^ 2) - A ^ 2 / M := by
    have hexp (t : ℝ) : Real.exp (ψ t) * (v t - A / M) ^ 2 =
        Real.exp (ψ t) * v t ^ 2 - A / M * (Real.exp (ψ t) * v t) -
          A / M * (Real.exp (ψ t) * (v t - A / M)) := by ring
    simp only [hexp]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h0, ← hA]
    ring
  rw [hsq] at h
  calc k ^ 2 * (M * (∫ t in a..b, Real.exp (ψ t) * v t ^ 2) - A ^ 2)
      = M * (k ^ 2 * ((∫ t in a..b, Real.exp (ψ t) * v t ^ 2) - A ^ 2 / M)) := by
        field_simp
    _ ≤ _ := by gcongr

/-! ### Continuous concave exponents -/

/-- The average of a derivative over `[t, t + h]` is a difference quotient. -/
private theorem integral_comp_add_mul_eq_div {g Γ : ℝ → ℝ} (hg : Continuous g)
    (hΓ : ∀ t, HasDerivAt Γ (g t) t) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..1, g (t + h * s) = (Γ (t + h) - Γ t) / h := by
  have hd (s : ℝ) : HasDerivAt (fun s ↦ Γ (t + h * s) / h) (g (t + h * s)) s := by
    have h1 : HasDerivAt (fun s ↦ t + h * s) h s := by
      simpa using ((hasDerivAt_id s).const_mul h).const_add t
    exact (((hΓ _).comp s h1).div_const h).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [sub_div]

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
  refine ⟨fun t ↦ (Φ (t + h + h) - Φ (t + h) - (Φ (t + h) - Φ t)) / h / h, fun t ↦ ?_,
    fun t ↦ ?_⟩
  · rw [heq]
    exact ((((((hΘ (t + h + h)).comp_add_const (t + h) h).comp_add_const t h).sub
      ((hΘ (t + h)).comp_add_const t h)).sub
        (((hΘ (t + h)).comp_add_const t h).sub (hΘ t))).div_const h).div_const h
  · exact ((((((hΦ (t + h + h)).comp_add_const (t + h) h).comp_add_const t h).sub
      ((hΦ (t + h)).comp_add_const t h)).sub
        (((hΦ (t + h)).comp_add_const t h).sub (hΦ t))).div_const h).div_const h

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

/-- A nonzero measure with a log-concave density `f`, carried by `[a, b]`, is carried by the
interior of the support of `f`, which is an open interval inside `[a, b]`. -/
private theorem LogConcave.exists_Ioo_eq_interior_support {f : ℝ → ℝ≥0∞} (hf : LogConcave f)
    (h0 : volume.withDensity f ≠ 0) {a b : ℝ} (hsupp : ∀ᵐ t ∂volume.withDensity f, t ∈ Icc a b) :
    ∃ α β, a ≤ α ∧ α < β ∧ β ≤ b ∧ interior (Function.support f) = Ioo α β ∧
      (volume.withDensity f).restrict (Ioo α β) = volume.withDensity f := by
  set I := interior (Function.support f)
  have hconv : Convex ℝ I := hf.convex_support.interior
  have hnull : ∀ᵐ t ∂volume.withDensity f, t ∈ I := by
    rw [ae_withDensity_iff hf.measurable]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (hf.convex_support.addHaar_frontier volume)] with t ht hft
    by_contra htI
    exact ht ⟨subset_closure hft, htI⟩
  have hne : I.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact h0 (ae_eq_bot.1 (by simpa [hemp] using hnull))
  have hsub : I ⊆ Icc a b := by
    have hz : volume (I ∩ (Icc a b)ᶜ) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [(ae_withDensity_iff hf.measurable).1 hsupp] with t ht h
      exact h.2 (ht (interior_subset h.1))
    have := (isOpen_interior.inter isClosed_Icc.isOpen_compl).measure_eq_zero_iff volume |>.1 hz
    exact fun t ht ↦ by_contra fun h ↦ (this ▸ (⟨ht, h⟩ : t ∈ I ∩ (Icc a b)ᶜ) : t ∈ (∅ : Set ℝ))
  have hIoo : I = Ioo (sInf I) (sSup I) :=
    hconv.isPreconnected.eq_Ioo_csInf_csSup_of_isOpen isOpen_interior hne
      (bddBelow_Icc.mono hsub) (bddAbove_Icc.mono hsub)
  have hlt : sInf I < sSup I := by
    rw [hIoo] at hne
    exact nonempty_Ioo.1 hne
  refine ⟨sInf I, sSup I, le_csInf hne fun t ht ↦ (hsub ht).1, hlt,
    csSup_le hne fun t ht ↦ (hsub ht).2, hIoo, ?_⟩
  rw [← hIoo]
  exact Measure.restrict_eq_self_of_ae_mem hnull

/-- A concave function on a bounded open interval is bounded above. -/
private theorem exists_forall_le_of_concaveOn_Ioo {α β : ℝ} (hαβ : α < β) {ψ : ℝ → ℝ}
    (hψ : ConcaveOn ℝ (Ioo α β) ψ) : ∃ C, ∀ t ∈ Ioo α β, ψ t ≤ C := by
  obtain ⟨p, hp⟩ := exists_between hαβ
  obtain ⟨q, hq⟩ := exists_between hp.1
  obtain ⟨r, hr⟩ := exists_between hp.2
  set A := (ψ p - ψ q) / (p - q)
  set B := (ψ r - ψ p) / (r - p)
  refine ⟨ψ p + (|A| + |B|) * (β - α), fun t ht ↦ ?_⟩
  have hA := abs_nonneg A
  have hB := abs_nonneg B
  -- The graph lies below the secants through `q, p` and through `p, r`, continued beyond `p`.
  rcases lt_trichotomy t p with h | rfl | h
  · have hs := hψ.slope_anti_adjacent ht ⟨hp.1.trans hr.1, hr.2⟩ h hr.1
    rw [le_div_iff₀ (sub_pos.2 h)] at hs
    nlinarith [neg_abs_le B, ht.1, ht.2, hp.1, hp.2]
  · nlinarith
  · have hs := hψ.slope_anti_adjacent ⟨hq.1, hq.2.trans hp.2⟩ ht hq.2 h
    rw [div_le_iff₀ (sub_pos.2 h)] at hs
    nlinarith [le_abs_self A, ht.1, ht.2, hp.1, hp.2]

/-- An infinite measure with a log-concave density, carried by `[a, b]`, is `∞` times Lebesgue
measure on an interval, so that the integral of every function has the default value `0`. -/
private theorem LogConcave.integral_withDensity_eq_zero {f : ℝ → ℝ≥0∞} (hf : LogConcave f)
    {a b : ℝ} (hsupp : ∀ᵐ t ∂volume.withDensity f, t ∈ Icc a b)
    (hinf : ¬IsFiniteMeasure (volume.withDensity f)) (w : ℝ → ℝ) :
    ∫ t, w t ∂volume.withDensity f = 0 := by
  have h0 : volume.withDensity f ≠ 0 := fun h ↦ hinf (h ▸ inferInstance)
  obtain ⟨α, β, -, hαβ, -, hI, hres⟩ := hf.exists_Ioo_eq_interior_support h0 hsupp
  rw [restrict_withDensity measurableSet_Ioo] at hres
  by_cases htop : ∃ x, f x = ∞
  · obtain ⟨x, hx⟩ := htop
    have hconst : (volume.restrict (Ioo α β)).withDensity f =
        (volume.restrict (Ioo α β)).withDensity fun _ ↦ ∞ :=
      withDensity_congr_ae <| (ae_restrict_iff' measurableSet_Ioo).2 <| .of_forall fun t ht ↦
        hf.eq_top_of_mem_interior_support hx (hI ▸ ht)
    rw [← hres, hconst, withDensity_const, integral_smul_measure, ENNReal.toReal_top, zero_smul]
  · push Not at htop
    have hpos (t : ℝ) (ht : t ∈ Ioo α β) : f t ≠ 0 := interior_subset (hI ▸ ht)
    obtain ⟨C, hC⟩ := exists_forall_le_of_concaveOn_Ioo hαβ
      (hf.concaveOn_log_toReal (convex_Ioo α β) hpos fun t _ ↦ htop t)
    refine absurd (hres ▸ isFiniteMeasure_withDensity (ne_top_of_le_ne_top ?_
      (setLIntegral_mono measurable_const fun t ht ↦
        show f t ≤ ENNReal.ofReal (Real.exp C) from ?_))) hinf
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Ioo_lt_top.ne
    · rw [← ENNReal.ofReal_toReal (htop t)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.log_le_iff_le_exp (ENNReal.toReal_pos (hpos t ht) (htop t))]
      exact hC t ht

/-- A nonzero finite measure with a log-concave density `f`, carried by `[a, b]`, is carried by
an open interval inside `[a, b]` on which `f` is positive and finite. -/
private theorem LogConcave.exists_Ioo_of_withDensity {f : ℝ → ℝ≥0∞} (hf : LogConcave f)
    [IsFiniteMeasure (volume.withDensity f)] (h0 : volume.withDensity f ≠ 0) {a b : ℝ}
    (hsupp : ∀ᵐ t ∂volume.withDensity f, t ∈ Icc a b) :
    ∃ α β, a ≤ α ∧ α < β ∧ β ≤ b ∧ (∀ t ∈ Ioo α β, f t ≠ 0 ∧ f t ≠ ∞) ∧
      (volume.withDensity f).restrict (Ioo α β) = volume.withDensity f := by
  obtain ⟨α, β, haα, hαβ, hβb, hI, hres⟩ := hf.exists_Ioo_eq_interior_support h0 hsupp
  refine ⟨α, β, haα, hαβ, hβb, fun t ht ↦ ⟨interior_subset (hI ▸ ht), fun htop ↦ ?_⟩, hres⟩
  have : volume.withDensity f (Ioo α β) = ∞ := by
    rw [withDensity_apply _ measurableSet_Ioo, setLIntegral_congr_fun measurableSet_Ioo
        fun y hy ↦ hf.eq_top_of_mem_interior_support htop (hI ▸ hy), setLIntegral_const,
      ENNReal.top_mul (isOpen_Ioo.measure_pos volume (nonempty_Ioo.2 hαβ)).ne']
  exact measure_ne_top _ _ this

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

/-- The integral of the squared deviation from the mean, with cleared denominators. -/
private theorem integral_mul_integral_sub_average_sq {ν : Measure ℝ} [IsFiniteMeasure ν]
    {v : ℝ → ℝ} (hv : MemLp v 2 ν) :
    (∫ _, (1 : ℝ) ∂ν) * ∫ t, (v t - ⨍ s, v s ∂ν) ^ 2 ∂ν =
      (∫ _, (1 : ℝ) ∂ν) * (∫ t, v t ^ 2 ∂ν) - (∫ t, v t ∂ν) ^ 2 := by
  have hv1 : Integrable v ν := hv.integrable one_le_two
  have hM : (∫ _, (1 : ℝ) ∂ν) * ⨍ s, v s ∂ν = ∫ t, v t ∂ν := by
    simpa using measure_smul_average ν v
  set m := ⨍ s, v s ∂ν
  have hexp (t : ℝ) : (v t - m) ^ 2 = v t ^ 2 - (2 * m * v t - m ^ 2 * 1) := by ring
  have h2 : Integrable (fun t ↦ 2 * m * v t) ν := hv1.const_mul _
  have h3 : Integrable (fun _ ↦ m ^ 2 * (1 : ℝ)) ν := integrable_const _
  have h23 : Integrable (fun t ↦ 2 * m * v t - m ^ 2 * 1) ν := h2.sub h3
  simp only [hexp]
  rw [integral_sub hv.integrable_sq h23, integral_sub h2 h3, integral_const_mul,
    integral_const_mul, ← hM]
  ring

/-- The inequality with a constant `k` below the sharp one. -/
private theorem mul_integral_mul_integral_sub_average_sq_le {f : ℝ → ℝ≥0∞} (hf : LogConcave f)
    [IsFiniteMeasure (volume.withDensity f)] (h0 : volume.withDensity f ≠ 0) {a b : ℝ}
    (hsupp : ∀ᵐ t ∂volume.withDensity f, t ∈ Icc a b) {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    {k : ℝ} (hk : 0 < k) (hkab : k * (b - a) < Real.pi) :
    k ^ 2 * ((∫ _, (1 : ℝ) ∂volume.withDensity f) * (∫ t, v t ^ 2 ∂volume.withDensity f) -
        (∫ t, v t ∂volume.withDensity f) ^ 2) ≤
      (∫ _, (1 : ℝ) ∂volume.withDensity f) * ∫ t, deriv v t ^ 2 ∂volume.withDensity f := by
  obtain ⟨α, β, haα, hαβ, hβb, hpos, hres⟩ := hf.exists_Ioo_of_withDensity h0 hsupp
  set ν := volume.withDensity f
  -- Exhaust the open interval by compact intervals.
  have hlim {w : ℝ → ℝ} (hw : Continuous w) :
      Tendsto (fun s ↦ ∫ t in Icc (α + s) (β - s), w t ∂ν) (𝓝[>] 0) (𝓝 (∫ t, w t ∂ν)) := by
    have hint : Integrable w ν := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw.continuousOn (s := Icc a b))
      exact .of_bound hw.aestronglyMeasurable C (hsupp.mono fun t ht ↦ hC t ht)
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
  · rw [hf.integral_withDensity_eq_zero hsupp hfin, hf.integral_withDensity_eq_zero hsupp hfin,
      mul_zero]
  obtain ⟨α, β, haα, hαβ, hβb, -⟩ := hf.exists_Ioo_of_withDensity h0 hsupp
  set ν := volume.withDensity f
  have hab : 0 < b - a := by linarith
  have hv2 : MemLp v 2 ν := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hv.continuous.continuousOn (s := Icc a b))
    exact .of_bound hv.continuous.aestronglyMeasurable C (hsupp.mono fun t ht ↦ hC t ht)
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
    rw [integral_mul_integral_sub_average_sq hv2]
    exact mul_integral_mul_integral_sub_average_sq_le hf h0 hsupp hv hk.1
      ((lt_div_iff₀ hab).1 hk.2)
  rw [mul_left_comm, mul_le_mul_iff_right₀ hM, ← le_inv_mul_iff₀ (pow_pos hk0 2), ← inv_pow,
    inv_div] at hsharp
  exact hsharp

end MeasureTheory.Measure
