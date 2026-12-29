/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Dawson.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Expansion
import TauCeti.Analysis.SpecialFunctions.Gaussian.Mellin
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import TauCeti.Analysis.SpecialFunctions.Gaussian.SaddlePoint
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Diagonal.Regularized
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.OfReal
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.RayIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The incomplete Gamma functions near the transition point

For large `a` the regularized function `P(a + 1, x)` passes from `0` to `1` in a window of width
`O(√a)` about `x = a`. In the variable `y` with `x = a + √(2a) y` the transition is that of the
complementary error function, with a correction of order `a^{-1/2}`; the companion function
`x^{1−a} γ*(1 − a, −x)`, whose argument lies on the cut, has a transition of the same width
governed by Dawson's integral. Both expansions hold uniformly for `y` in bounded sets, with
remainder `O(a⁻¹)`.

## Main results

* `TauCeti.isBigO_regularizedGamma_transition_sub` and `Complex.regularizedGamma_transition_isBigO`:
  **DLMF 8.11.10**,
  `P(a + 1, x) = ½ erfc(−y) − ⅓ √(2/(πa)) (1 + y²) e^{−y²} + O(a⁻¹)`, for the real function and for
  its complex extension;
* `Complex.tricomiIncompleteGamma_transition_isBigO`: **DLMF 8.11.11**,
  `x^{1−a} γ*(1 − a, −x) = −cos(πa) + (sin(πa)/π) (2√π F(y) + ⅔ √(2π/a) (1 − y²)) e^{y²} + O(a⁻¹)`,
  where `F` is Dawson's integral `TauCeti.dawson`.

## Implementation notes

The derivative in `x` of each function is elementary, `x^a e^{−x} / Γ(a + 1)` and
`x^{−a} e^x / Γ(1 − a)`, so the increment from `x = a` is an integral over the bounded interval
between `0` and `y`, to which the estimate of
`TauCeti.Analysis.SpecialFunctions.Gaussian.SaddlePoint` applies. The value at `x = a` is the
diagonal expansion of `P(a + 1, a)` in the first case. In the second it is read off from
`Γ(1 − a, a e^{πi})`, written as an integral along the ray `arg t = −2π/3`, on which the integrand
decays like a Gaussian.

## References

* *NIST Digital Library of Mathematical Functions*, [§8.11(iv)](https://dlmf.nist.gov/8.11.iv),
  Eqs. 8.11.10–8.11.11.
* F. G. Tricomi, *Asymptotische Eigenschaften der unvollständigen Gammafunktion*, Math. Z. **53**
  (1950), 136–148.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-! ### The increment from the transition point -/

/-- The integral `∫₀^y e^{c a (t − log(1 + t))} ds` with `t = s √(2/a)`: for `c = −1` and `c = 1`
it is the scaled integral of `t^a e^{−t}` and of `t^{−a} e^t` from `a` to `a + √(2a) y`. -/
private def phaseIntegral (c a y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, Real.exp (c * a * (√(2 / a) * s - Real.log (1 + √(2 / a) * s)))

private theorem sqrt_two_mul_eq {a : ℝ} (ha : 0 < a) : √(2 * a) = a * √(2 / a) := by
  rw [(by field_simp : 2 * a = a ^ 2 * (2 / a)), Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

private theorem sqrt_two_mul_mul_phaseIntegral (c : ℝ) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    √(2 * a) * phaseIntegral c a y =
      ∫ t in a..(a + √(2 * a) * y), Real.exp (c * (t - a - a * Real.log (t / a))) := by
  have h := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := y)
    (f := fun t => Real.exp (c * (t - a - a * Real.log (t / a)))) (c := √(2 * a)) (d := a)
  rw [mul_zero, add_zero] at h
  rw [← h, phaseIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h1 : (a + a * √(2 / a) * s) / a = 1 + √(2 / a) * s := by field_simp
  simp only [sqrt_two_mul_eq ha, h1]
  ring_nf

/-- The two-term approximation of `phaseIntegral`, in closed form. -/
private theorem integral_exp_mul_sq_mul_one_sub {c : ℝ} (hc : c ≠ 0) (a y : ℝ) :
    ∫ s in (0 : ℝ)..y, Real.exp (c * s ^ 2) * (1 - c * (2 * √2 / 3) * s ^ 3 / √a) =
      (∫ s in (0 : ℝ)..y, Real.exp (c * s ^ 2)) -
        √2 / (3 * c * √a) * ((c * y ^ 2 - 1) * Real.exp (c * y ^ 2) + 1) := by
  have hd (s : ℝ) : HasDerivAt
      (fun s => √2 / (3 * c * √a) * ((c * s ^ 2 - 1) * Real.exp (c * s ^ 2)))
      (Real.exp (c * s ^ 2) * (c * (2 * √2 / 3) * s ^ 3 / √a)) s := by
    have h1 : HasDerivAt (fun s : ℝ => c * s ^ 2) (c * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul c
    refine (((h1.sub_const 1).mul h1.exp).const_mul (√2 / (3 * c * √a))).congr_deriv ?_
    rcases eq_or_ne (√a) 0 with h0 | h0
    · simp [h0]
    · field_simp
      ring
  have hint : ∫ s in (0 : ℝ)..y, Real.exp (c * s ^ 2) * (c * (2 * √2 / 3) * s ^ 3 / √a) =
      √2 / (3 * c * √a) * ((c * y ^ 2 - 1) * Real.exp (c * y ^ 2) + 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
    ring
  simp_rw [mul_sub, mul_one]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), hint]

/-- `phaseIntegral c a y` is its two-term approximation up to `O(a⁻¹)`, uniformly for bounded
`y`. -/
private theorem isBigO_phaseIntegral_sub {c : ℝ} (hc : c ≠ 0) (Y : ℝ) :
    (fun q : ℝ × ℝ => phaseIntegral c q.1 q.2 -
        ((∫ s in (0 : ℝ)..q.2, Real.exp (c * s ^ 2)) -
          √2 / (3 * c * √q.1) * ((c * q.2 ^ 2 - 1) * Real.exp (c * q.2 ^ 2) + 1)))
      =O[atTop ×ˢ 𝓟 (Icc (-Y) Y)] fun q => q.1⁻¹ := by
  refine IsBigO.of_bound
    (8 * (|c| + c ^ 2) * (Y ^ 4 + Y ^ 6) * Real.exp (|c| * Y ^ 2 + |c| * Y ^ 2 / 2) * Y) ?_
  rw [eventually_prod_principal_iff]
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (32 * Y ^ 2)] with a ha haY y hy
  have hs {s : ℝ} (hs : s ∈ uIcc 0 y) : |s| ≤ Y := by
    have h := abs_sub_left_of_mem_uIcc hs
    rw [sub_zero, sub_zero] at h
    exact h.trans (abs_le.2 hy)
  have hsq {s : ℝ} (h : |s| ≤ Y) : s ^ 2 ≤ Y ^ 2 := by
    rw [← sq_abs]
    gcongr
  have hcont : ContinuousOn
      (fun s : ℝ => Real.exp (c * a * (√(2 / a) * s - Real.log (1 + √(2 / a) * s))))
      (uIcc 0 y) := by
    refine ContinuousOn.rexp (continuousOn_const.mul ((by fun_prop : Continuous fun s : ℝ =>
      √(2 / a) * s).continuousOn.sub (ContinuousOn.log (by fun_prop) fun s hs' => ?_)))
    have h : (√(2 / a) * s) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ ha]
      linarith [hsq (hs hs')]
    linarith [(abs_le.1 (abs_le_of_sq_le_sq h (by norm_num))).1]
  rw [← integral_exp_mul_sq_mul_one_sub hc, phaseIntegral, ← intervalIntegral.integral_sub
    hcont.intervalIntegrable (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 8 * (|c| + c ^ 2) *
    (Y ^ 4 + Y ^ 6) * a⁻¹ * Real.exp (|c| * Y ^ 2 + |c| * Y ^ 2 / 2)) fun s hs' => ?_).trans ?_
  · have hsY := hs (uIoc_subset_uIcc hs')
    have h2 := hsq hsY
    refine (Real.abs_exp_mul_sub_log_one_add_sub_le c (by linarith)).trans ?_
    have h4 : s ^ 4 ≤ Y ^ 4 := by
      rw [← (show Even 4 by decide).pow_abs]
      gcongr
    have h6 : s ^ 6 ≤ Y ^ 6 := by
      rw [← (show Even 6 by decide).pow_abs]
      gcongr
    have hcs : c * s ^ 2 ≤ |c| * Y ^ 2 :=
      mul_le_mul (le_abs_self c) h2 (sq_nonneg s) (abs_nonneg c)
    gcongr
  · rw [sub_zero, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ a⁻¹)]
    calc _ ≤ 8 * (|c| + c ^ 2) * (Y ^ 4 + Y ^ 6) * a⁻¹ *
          Real.exp (|c| * Y ^ 2 + |c| * Y ^ 2 / 2) * Y := by
          gcongr
          exact abs_le.2 hy
      _ = _ := by ring

/-- A continuous function of `y` alone is bounded for `y` in a bounded interval. -/
private theorem isBigO_one_comp_snd {g : ℝ → ℝ} (hg : Continuous g) (Y : ℝ) :
    (fun q : ℝ × ℝ => g q.2) =O[atTop ×ˢ 𝓟 (Icc (-Y) Y)] fun _ => (1 : ℝ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc (-Y) Y))
  refine IsBigO.of_bound C ?_
  rw [eventually_prod_principal_iff]
  exact Eventually.of_forall fun a y hy => by simpa using hC y hy

private theorem isBigO_phaseIntegral_one {c : ℝ} (hc : c ≠ 0) (Y : ℝ) :
    (fun q : ℝ × ℝ => phaseIntegral c q.1 q.2) =O[atTop ×ˢ 𝓟 (Icc (-Y) Y)] fun _ => (1 : ℝ) := by
  have hinv : (fun q : ℝ × ℝ => q.1⁻¹) =O[atTop ×ˢ 𝓟 (Icc (-Y) Y)] fun _ => (1 : ℝ) :=
    (tendsto_inv_atTop_zero.isBigO_one ℝ).comp_tendsto tendsto_fst
  have hsqrt : (fun q : ℝ × ℝ => √2 / (3 * c * √q.1)) =O[atTop ×ˢ 𝓟 (Icc (-Y) Y)]
      fun _ => (1 : ℝ) := by
    have h : Tendsto (fun a : ℝ => √2 / (3 * c) * (√a)⁻¹) atTop (𝓝 (√2 / (3 * c) * 0)) :=
      Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul _
    refine ((h.isBigO_one ℝ).comp_tendsto tendsto_fst).congr_left fun q => ?_
    simp only [Function.comp_apply]
    rw [← div_eq_mul_inv, div_div]
  have h1 := isBigO_one_comp_snd (g := fun y => ∫ s in (0 : ℝ)..y, Real.exp (c * s ^ 2))
    (intervalIntegral.continuous_primitive
      (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _) 0) Y
  have h2 := isBigO_one_comp_snd (g := fun y => (c * y ^ 2 - 1) * Real.exp (c * y ^ 2) + 1)
    (by fun_prop) Y
  exact (((isBigO_phaseIntegral_sub hc Y).trans hinv).add
    (h1.sub ((hsqrt.mul h2).congr_right fun _ => mul_one _))).congr_left fun q => by ring

/-! ### Stirling's formula with remainder `O(a⁻¹)` -/

private theorem isBigO_rpow_inv {p : ℝ} (hp : p ≤ -1) :
    (fun a : ℝ => a ^ p) =O[atTop] fun a => a⁻¹ :=
  (isBigO_rpow_rpow_atTop_of_le hp).congr_right Real.rpow_neg_one

/-- A polynomial in `a⁻¹` without constant term is `O(a⁻¹)`. -/
private theorem isBigO_inv_mul_poly (c₁ c₂ c₃ : ℝ) :
    (fun a : ℝ => a⁻¹ * (c₁ + c₂ * a⁻¹ + c₃ * a⁻¹ ^ 2)) =O[atTop] fun a => a⁻¹ := by
  have h := ((by fun_prop : Continuous fun t : ℝ => c₁ + c₂ * t + c₃ * t ^ 2).tendsto 0).comp
    tendsto_inv_atTop_zero
  exact ((isBigO_refl (fun a : ℝ => a⁻¹) atTop).mul (h.isBigO_one ℝ)).congr_right fun _ => mul_one _

private theorem isBigO_stirling_sub :
    (fun a : ℝ => a ^ (1 / 2 - a) * Real.exp a * Real.Gamma a - √(2 * π)) =O[atTop] fun a => a⁻¹ :=
  ((isBigO_mul_Gamma_sub_stirling.trans (isBigO_rpow_inv (by norm_num))).add
    ((isBigO_inv_mul_poly (1 / 12) (1 / 288) (-139 / 51840)).const_mul_left √(2 * π))).congr_left
    fun a => by
      simp only [div_eq_mul_inv, mul_inv, inv_pow]
      ring

private theorem isBigO_inv_stirling_sub :
    (fun a : ℝ => (a ^ (1 / 2 - a) * Real.exp a * Real.Gamma a)⁻¹ - (√(2 * π))⁻¹)
      =O[atTop] fun a => a⁻¹ :=
  ((isBigO_inv_mul_Gamma_sub_stirling.trans (isBigO_rpow_inv (by norm_num))).add
    ((isBigO_inv_mul_poly (-1 / 12) (1 / 288) (139 / 51840)).const_mul_left
      (√(2 * π))⁻¹)).congr_left fun a => by
      simp only [div_eq_mul_inv, mul_inv, inv_pow]
      ring

private theorem isBigO_regularizedGamma_add_one_diag_sub_inv :
    (fun a : ℝ => regularizedGamma (a + 1) a - (1 / 2 - 2 / 3 * (√(2 * π * a))⁻¹))
      =O[atTop] fun a => a⁻¹ := by
  have h2 : (fun a : ℝ => (√(2 * π * a))⁻¹) =O[atTop] fun _ => (1 : ℝ) :=
    ((Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop
      Real.two_pi_pos)).inv_tendsto_atTop).isBigO_one ℝ
  refine ((isBigO_regularizedGamma_add_one_diag_sub.trans
    (isBigO_rpow_inv (by norm_num))).add
    ((h2.mul (isBigO_inv_mul_poly (23 / 270) (-23 / 3024) (-259 / 77760))).congr_right
      fun _ => one_mul _)).congr_left fun a => ?_
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-! ### The transition of `P(a + 1, x)` -/

/-- The increment of `P(a + 1, ·)` from the transition point. -/
private theorem regularizedGamma_add_one_eq_add_phaseIntegral {a y : ℝ} (ha : 0 < a)
    (hx : 0 < a + √(2 * a) * y) :
    regularizedGamma (a + 1) (a + √(2 * a) * y) = regularizedGamma (a + 1) a +
      √2 * (a ^ (1 / 2 - a) * Real.exp a * Real.Gamma a)⁻¹ * phaseIntegral (-1) a y := by
  set x := a + √(2 * a) * y with hxdef
  have hpos {t : ℝ} (ht : t ∈ uIcc a x) : 0 < t := lt_of_lt_of_le (lt_min ha hx) ht.1
  have hFTC : ∫ t in a..x, t ^ (a + 1 - 1) * Real.exp (-t) / Real.Gamma (a + 1) =
      regularizedGamma (a + 1) x - regularizedGamma (a + 1) a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hasDerivAt_regularizedGamma (by linarith) (hpos ht)) ?_
    refine ContinuousOn.intervalIntegrable (((ContinuousOn.rpow_const continuousOn_id fun t ht =>
      Or.inl (hpos ht).ne').mul (by fun_prop)).div_const _)
  have hcongr : ∫ t in a..x, t ^ (a + 1 - 1) * Real.exp (-t) / Real.Gamma (a + 1) =
      a ^ a * Real.exp (-a) / Real.Gamma (a + 1) *
        ∫ t in a..x, Real.exp (-1 * (t - a - a * Real.log (t / a))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht0 := hpos ht
    simp only [add_sub_cancel_right, Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos ha,
      Real.log_div ht0.ne' ha.ne', div_mul_eq_mul_div, ← Real.exp_add]
    ring_nf
  rw [← sub_eq_iff_eq_add', ← hFTC, hcongr, hxdef, ← sqrt_two_mul_mul_phaseIntegral (-1) ha,
    Real.Gamma_add_one ha.ne', Real.exp_neg, Real.rpow_sub ha, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul zero_le_two]
  have hsq : √a * √a = a := Real.mul_self_sqrt ha.le
  field_simp
  linear_combination phaseIntegral (-1) a y * hsq

/-- Eventually, uniformly for `y` in a bounded interval, `a + √(2a) y` is positive. -/
private theorem eventually_transition_pos (Y : ℝ) :
    ∀ᶠ q : ℝ × ℝ in atTop ×ˢ 𝓟 (Icc (-Y) Y), 0 < q.1 ∧ 0 < q.1 + √(2 * q.1) * q.2 := by
  rw [eventually_prod_principal_iff]
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (2 * Y ^ 2)] with a ha haY y hy
  refine ⟨ha, ?_⟩
  have hy2 : y ^ 2 ≤ Y ^ 2 := by
    rw [← sq_abs]
    have := abs_le.2 hy
    gcongr
  have h : (√(2 * a) * y) ^ 2 < a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  linarith [(abs_lt.1 (abs_lt_of_sq_lt_sq h ha.le)).1]

/-- **DLMF 8.11.10.** With `x = a + √(2a) y`,
`P(a + 1, x) = ½ erfc(−y) − ⅓ √(2/(πa)) (1 + y²) e^{−y²} + O(a⁻¹)` as `a → +∞`, uniformly for
`y ∈ [−Y, Y]`. -/
theorem isBigO_regularizedGamma_transition_sub (Y : ℝ) :
    (fun q : ℝ × ℝ => regularizedGamma (q.1 + 1) (q.1 + √(2 * q.1) * q.2) -
        (1 / 2 * Real.erfc (-q.2) -
          1 / 3 * √(2 / (π * q.1)) * (1 + q.2 ^ 2) * Real.exp (-q.2 ^ 2)))
      =O[atTop ×ˢ 𝓟 (Icc (-Y) Y)] fun q => q.1⁻¹ := by
  have h1 := isBigO_regularizedGamma_add_one_diag_sub_inv.comp_tendsto
    (tendsto_fst (f := atTop) (g := 𝓟 (Icc (-Y) Y)))
  have h2 := ((isBigO_inv_stirling_sub.comp_tendsto
    (tendsto_fst (f := atTop) (g := 𝓟 (Icc (-Y) Y)))).mul
    (isBigO_phaseIntegral_one (neg_ne_zero.2 one_ne_zero) Y)).const_mul_left √2
  have h3 := (isBigO_phaseIntegral_sub (neg_ne_zero.2 one_ne_zero) Y).const_mul_left
    (√2 * (√(2 * π))⁻¹)
  refine ((h1.add (h2.congr_right fun _ => mul_one _)).add h3).congr' ?_ .rfl
  filter_upwards [eventually_transition_pos Y] with q ⟨ha, hx⟩
  have herf : Real.erfc (-q.2) = 1 + 2 / √π * ∫ s in (0 : ℝ)..q.2, Real.exp (-1 * s ^ 2) := by
    rw [Real.erfc_neg, Real.erfc_def, Real.erf_def]
    simp only [neg_one_mul]
    ring
  simp only [Function.comp_apply]
  rw [regularizedGamma_add_one_eq_add_phaseIntegral ha hx, herf, Real.sqrt_div zero_le_two,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul (by positivity : 0 ≤ 2 * π),
    Real.sqrt_mul zero_le_two]
  generalize (∫ s in (0 : ℝ)..q.2, Real.exp (-1 * s ^ 2)) = E
  rw [neg_one_mul (q.2 ^ 2)]
  have hs2 : √2 ≠ 0 := by positivity
  field_simp
  ring_nf
  simp only [Real.sq_sqrt zero_le_two]
  ring

/-- **DLMF 8.11.10** for the complex function: `TauCeti.isBigO_regularizedGamma_transition_sub`
for `Complex.regularizedGamma` on the positive axis. -/
theorem _root_.Complex.regularizedGamma_transition_isBigO (Y : ℝ) :
    (fun q : ℝ × ℝ => Complex.regularizedGamma (q.1 + 1) ((q.1 + √(2 * q.1) * q.2 : ℝ) : ℂ) -
        ((1 / 2 * Real.erfc (-q.2) -
          1 / 3 * √(2 / (π * q.1)) * (1 + q.2 ^ 2) * Real.exp (-q.2 ^ 2) : ℝ) : ℂ))
      =O[atTop ×ˢ 𝓟 (Icc (-Y) Y)] fun q => q.1⁻¹ := by
  refine (Complex.isBigO_ofReal_left.2 (isBigO_regularizedGamma_transition_sub Y)).congr' ?_ .rfl
  filter_upwards [eventually_transition_pos Y] with q ⟨ha, hx⟩
  rw [ofReal_sub, ← regularizedGamma_ofReal (by linarith) hx.le, ofReal_add q.1 1, ofReal_one]

/-! ### The value of `Γ(1 − a, a e^{πi})` -/

/-- The direction `e^{−2πi/3}` of the ray of integration. -/
private def rayDir : ℂ := cexp ((-(2 * π / 3) : ℝ) * I)

private theorem norm_rayDir : ‖rayDir‖ = 1 := norm_exp_ofReal_mul_I _

private theorem rayDir_re : rayDir.re = -1 / 2 := by
  rw [rayDir, exp_ofReal_mul_I_re, Real.cos_neg, (by ring : 2 * π / 3 = π - π / 3), Real.cos_pi_sub,
    Real.cos_pi_div_three]
  norm_num

private theorem rayDir_im_neg : rayDir.im < 0 := by
  rw [rayDir, exp_ofReal_mul_I_im, Real.sin_neg, neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

private theorem rayDir_pow_three : rayDir ^ 3 = 1 := by
  rw [rayDir, ← exp_natCast_mul, exp_eq_one_iff]
  exact ⟨-1, by push_cast; ring⟩

private theorem rayDir_im_sq : rayDir.im ^ 2 = 3 / 4 := by
  have h := sq_norm_sub_sq_re rayDir
  rw [norm_rayDir, rayDir_re] at h
  linarith

private theorem rayDir_sq_re : (rayDir ^ 2).re = -1 / 2 := by
  rw [sq, mul_re, ← sq, ← sq, rayDir_re, rayDir_im_sq]
  norm_num

/-- The scaled integral of `e^{a (t − log(1 + t))}` along the ray `arg t = −2π/3`. -/
private def rayIntegral (a : ℝ) : ℂ :=
  rayDir * ∫ s in Ioi (0 : ℝ),
    cexp (a * (((√a)⁻¹ * s : ℝ) * rayDir - log (1 + ((√a)⁻¹ * s : ℝ) * rayDir)))

/-- `Γ(1 − a, a e^{πi})` as an integral along the ray `arg t = −2π/3`. -/
private theorem upperIncompleteGammaLog_one_sub_log_add_pi_mul_I {a : ℝ} (ha : 0 < a) :
    upperIncompleteGammaLog (1 - a) (Real.log a + π * I) =
      cexp ((1 - a) * (Real.log a + π * I) + a) * ((√a)⁻¹ : ℝ) * rayIntegral a := by
  have hw : cexp (Real.log a + π * I) = -a := by
    rw [exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log ha, mul_neg_one]
  have hπ := Real.pi_pos
  rw [upperIncompleteGammaLog_eq_exp_mul_rayLaplace (θ := -(2 * π / 3)) (1 - a)
    (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    (by
      have h : ((Real.log a : ℂ) + π * I).im = π := by simp
      rw [h, abs_of_pos (by linarith)]
      linarith), hw, rayLaplace_def, exp_add, hw, sub_neg_eq_add, rayIntegral, smul_eq_mul,
    ← rayDir, mul_assoc (cexp _) (((√a)⁻¹ : ℝ) : ℂ), mul_left_comm (((√a)⁻¹ : ℝ) : ℂ)]
  congr 2
  have hs : 0 < (√a)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 ha)
  have h := integral_comp_mul_left_Ioi
    (fun r : ℝ => cexp (a * (r * rayDir - log (1 + r * rayDir)))) 0 hs
  rw [mul_zero] at h
  rw [h, real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hs.ne', ofReal_one, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have hne : (1 : ℂ) + r * rayDir ≠ 0 := by
    intro h0
    have := congrArg im h0
    simp only [add_im, one_im, im_ofReal_mul, zero_add, zero_im] at this
    exact (mul_neg_of_pos_of_neg hr rayDir_im_neg).ne this
  simp only [smul_eq_mul]
  rw [cpow_def_of_ne_zero hne, ← exp_add]
  ring_nf

/-- On the ray, `e^{a (t − log(1 + t))}` decays exponentially away from the saddle point. -/
private theorem norm_cexp_rayDir_le {a u : ℝ} (ha : 0 ≤ a) (hu : 1 / 8 ≤ u) :
    ‖cexp (a * (u * rayDir - log (1 + u * rayDir)))‖ ≤ Real.exp (-(a * u / 32)) := by
  have hsq : ‖1 + u * rayDir‖ ^ 2 = 1 - u + u ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, re_ofReal_mul, im_ofReal_mul, rayDir_re]
    linear_combination u ^ 2 * rayDir_im_sq
  have hpos : 0 < 1 - u + u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hlog : -(15 / 16 * u) ≤ 2 * Real.log ‖1 + u * rayDir‖ := by
    have h2 : 2 * Real.log ‖1 + u * rayDir‖ = Real.log (‖1 + u * rayDir‖ ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [h2, hsq, Real.le_log_iff_exp_le hpos, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hq := Real.quadratic_le_exp_of_nonneg (x := 15 / 16 * u) (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq hpos.le)
    nlinarith [mul_nonneg (sub_nonneg.2 hu) (by positivity : 0 ≤ u),
      pow_pos (by linarith : 0 < u) 3, pow_pos (by linarith : 0 < u) 4]
  rw [norm_exp, Real.exp_le_exp, re_ofReal_mul, sub_re, re_ofReal_mul, log_re, rayDir_re]
  nlinarith

/-- The weight that dominates the error of the Gaussian approximation on the ray. -/
private def rayWeight (s : ℝ) : ℝ :=
  (s ^ 2 + s ^ 4 + s ^ 6) * (Real.exp (-(s ^ 2 / 8)) + Real.exp (-(s / 32)))

private theorem integrableOn_rayWeight : IntegrableOn rayWeight (Ioi 0) := by
  have h1 (k : ℕ) : IntegrableOn (fun s : ℝ => s ^ k * Real.exp (-(s ^ 2 / 8))) (Ioi 0) := by
    refine (integrableOn_Ioi_pow_mul_exp_neg_mul_sq_iff k (b := 1 / 8)).2 (by norm_num)
      |>.congr_fun (fun s _ => ?_) measurableSet_Ioi
    ring_nf
  have h2 (k : ℕ) : IntegrableOn (fun s : ℝ => s ^ k * Real.exp (-(s / 32))) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := k) (p := 1) (b := 1 / 32)
      (by linarith [k.cast_nonneg (α := ℝ)]) one_pos (by norm_num)).congr_fun
      (fun s _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, Real.rpow_one]
    ring_nf
  refine ((((h1 2).add (h1 4)).add (h1 6)).add (((h2 2).add (h2 4)).add (h2 6))).congr_fun
    (fun s _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, rayWeight]
  ring

private theorem neg_neg_rayDir_sq_mul_re (s : ℝ) :
    (-(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2).re = -(s ^ 2 / 4) := by
  have h : -(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2 = ((s ^ 2 / 2 : ℝ) : ℂ) * rayDir ^ 2 := by
    push_cast
    ring
  rw [h, re_ofReal_mul, rayDir_sq_re]
  ring

/-- The estimate of `norm_cexp_rayDir_sub_le` near the saddle point. -/
private theorem norm_cexp_rayDir_sub_le_of_le {a s u : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hu : u = (√a)⁻¹ * s) (hu8 : u ≤ 1 / 8) :
    ‖cexp (a * (u * rayDir - log (1 + u * rayDir))) -
        cexp (-(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2) * (1 - (√a)⁻¹ / 3 * (s : ℂ) ^ 3)‖ ≤
      a⁻¹ * (s ^ 4 + s ^ 6) * Real.exp (-(s ^ 2 / 8)) := by
  have hu0 : 0 < u := hu ▸ by positivity
  have hu2 : u ^ 2 = s ^ 2 * a⁻¹ := by
    rw [hu, mul_pow, inv_pow, Real.sq_sqrt ha.le, mul_comm]
  have hau : a * u ^ 2 = s ^ 2 := by rw [hu2]; field_simp
  have hau3 : a * u ^ 3 = (√a)⁻¹ * s ^ 3 := by
    rw [pow_succ, ← mul_assoc, hau, hu]
    ring
  have hnorm : ‖(u : ℂ) * rayDir‖ = u := by
    rw [norm_mul, norm_rayDir, mul_one, Complex.norm_of_nonneg hu0.le]
  have h := norm_cexp_mul_sub_log_one_add_sub_le (a : ℂ) (t := (u : ℂ) * rayDir)
    (by rw [hnorm]; linarith)
  have e2 : (a : ℂ) * (u * rayDir) ^ 2 / 2 = -(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2 := by
    have h : (a : ℂ) * u ^ 2 = s ^ 2 := by exact_mod_cast hau
    linear_combination rayDir ^ 2 / 2 * h
  have e3 : (a : ℂ) * (u * rayDir) ^ 3 / 3 = (√a)⁻¹ / 3 * (s : ℂ) ^ 3 := by
    have h : (a : ℂ) * u ^ 3 = (√a)⁻¹ * s ^ 3 := by exact_mod_cast hau3
    rw [mul_pow, rayDir_pow_three]
    linear_combination 1 / 3 * h
  have hpoly : a * u ^ 4 + a ^ 2 * u ^ 6 = a⁻¹ * (s ^ 4 + s ^ 6) := by
    linear_combination u ^ 2 * hau + s ^ 2 * hu2 + u ^ 2 * (a * u ^ 2 + s ^ 2) * hau + s ^ 4 * hu2
  rw [e2, e3, neg_neg_rayDir_sq_mul_re, hnorm, Complex.norm_of_nonneg ha.le, hpoly] at h
  refine h.trans ?_
  gcongr
  have e : a * u ^ 3 = s ^ 2 * u := by rw [← hau]; ring
  rw [e]
  nlinarith [sq_nonneg s]

/-- The estimate of `norm_cexp_rayDir_sub_le` away from the saddle point, where each term is
separately small. -/
private theorem norm_cexp_rayDir_sub_le_of_lt {a s u : ℝ} (ha : 1 ≤ a) (hs : 0 < s)
    (hu : u = (√a)⁻¹ * s) (hu8 : 1 / 8 < u) :
    ‖cexp (a * (u * rayDir - log (1 + u * rayDir))) -
        cexp (-(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2) * (1 - (√a)⁻¹ / 3 * (s : ℂ) ^ 3)‖ ≤
      64 * a⁻¹ * rayWeight s := by
  have ha0 : 0 < a := by linarith
  have hinv : 0 < (√a)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 ha0)
  have hsqrt : (√a)⁻¹ ^ 2 = a⁻¹ := by rw [inv_pow, Real.sq_sqrt ha0.le]
  have hu2 : u ^ 2 = a⁻¹ * s ^ 2 := by rw [hu, mul_pow, hsqrt]
  have h1 : 1 ≤ 64 * (a⁻¹ * s ^ 2) := by nlinarith
  have h1' : (√a)⁻¹ * s ^ 3 ≤ 8 * (a⁻¹ * s ^ 4) := by
    have e : a⁻¹ * s ^ 4 = (√a)⁻¹ * s ^ 3 * u := by rw [← hsqrt, hu]; ring
    rw [e]
    nlinarith [mul_pos hinv (pow_pos hs 3)]
  have hE : ‖cexp (a * (u * rayDir - log (1 + u * rayDir)))‖ ≤ Real.exp (-(s / 32)) := by
    refine (norm_cexp_rayDir_le ha0.le hu8.le).trans (Real.exp_le_exp.2 ?_)
    have e : a * u = √a * s := by rw [hu, ← mul_assoc, ← div_eq_mul_inv, Real.div_sqrt]
    rw [e]
    have : 1 ≤ √a := Real.one_le_sqrt.2 ha
    nlinarith
  have hG : ‖cexp (-(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2) * (1 - (√a)⁻¹ / 3 * (s : ℂ) ^ 3)‖ ≤
      Real.exp (-(s ^ 2 / 8)) * (1 + (√a)⁻¹ * s ^ 3) := by
    have hc : (((√a)⁻¹ : ℝ) : ℂ) / 3 * (s : ℂ) ^ 3 = (((√a)⁻¹ / 3 * s ^ 3 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [norm_mul, norm_exp, neg_neg_rayDir_sq_mul_re, hc]
    gcongr
    · nlinarith [sq_nonneg s]
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_one, Complex.norm_of_nonneg (by positivity)]
      have : 0 ≤ (√a)⁻¹ * s ^ 3 := by positivity
      linarith
  have hs4 : 0 ≤ a⁻¹ * s ^ 4 := by positivity
  have hs6 : 0 ≤ a⁻¹ * s ^ 6 := by positivity
  calc _ ≤ Real.exp (-(s / 32)) * 1 + Real.exp (-(s ^ 2 / 8)) * (1 + (√a)⁻¹ * s ^ 3) := by
        rw [mul_one]
        exact (norm_sub_le _ _).trans (add_le_add hE hG)
    _ ≤ Real.exp (-(s / 32)) * (64 * a⁻¹ * (s ^ 2 + s ^ 4 + s ^ 6)) +
          Real.exp (-(s ^ 2 / 8)) * (64 * a⁻¹ * (s ^ 2 + s ^ 4 + s ^ 6)) := by
        gcongr <;> nlinarith
    _ = _ := by rw [rayWeight]; ring

/-- The two-term half-line Gaussian estimate on the ray, for `t = e^{−2πi/3} s/√a`. -/
private theorem norm_cexp_rayDir_sub_le {a s : ℝ} (ha : 1 ≤ a) (hs : 0 < s) :
    ‖cexp (a * (((√a)⁻¹ * s : ℝ) * rayDir - log (1 + ((√a)⁻¹ * s : ℝ) * rayDir))) -
        cexp (-(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2) * (1 - (√a)⁻¹ / 3 * (s : ℂ) ^ 3)‖ ≤
      64 * a⁻¹ * rayWeight s := by
  rcases le_or_gt ((√a)⁻¹ * s) (1 / 8) with hsmall | hlarge
  · refine (norm_cexp_rayDir_sub_le_of_le (by linarith) hs rfl hsmall).trans ?_
    calc a⁻¹ * (s ^ 4 + s ^ 6) * Real.exp (-(s ^ 2 / 8))
        ≤ a⁻¹ * (s ^ 2 + s ^ 4 + s ^ 6) *
            (Real.exp (-(s ^ 2 / 8)) + Real.exp (-(s / 32))) := by
          gcongr
          · nlinarith [sq_nonneg s]
          · exact le_add_of_nonneg_right (Real.exp_pos _).le
      _ ≤ 64 * (a⁻¹ * (s ^ 2 + s ^ 4 + s ^ 6) *
          (Real.exp (-(s ^ 2 / 8)) + Real.exp (-(s / 32)))) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = _ := by rw [rayWeight]; ring
  · exact norm_cexp_rayDir_sub_le_of_lt ha hs rfl hlarge

private theorem neg_rayDir_sq_div_two_re : (-(rayDir ^ 2) / 2).re = 1 / 4 := by
  rw [div_ofNat_re, neg_re, rayDir_sq_re]
  norm_num

private theorem integral_cexp_rayDir :
    rayDir * ∫ s in Ioi (0 : ℝ), cexp (-(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2) = -(I * √(π / 2)) := by
  have h3 := rayDir_pow_three
  have hne : rayDir ≠ 0 := exp_ne_zero _
  have hsq : ((√(2 * π) : ℝ) : ℂ) ^ 2 = 2 * π := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hhalf : (√(2 * π) : ℝ) = 2 * √(π / 2) := by
    rw [(by ring : 2 * π = 2 ^ 2 * (π / 2)), Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
  -- `π / b` is the square of `u = -i e^{−4πi/3} √(2π)`, which lies in the right half-plane
  have hu : (π : ℂ) / (-(rayDir ^ 2) / 2) = (-(I * rayDir ^ 2 * (√(2 * π) : ℝ))) ^ 2 := by
    rw [neg_sq, mul_pow, mul_pow, I_sq, hsq]
    field_simp
    linear_combination (rayDir ^ 3 + 1) * h3
  have hure : 0 < (-(I * rayDir ^ 2 * (√(2 * π) : ℝ))).re := by
    have h : -(I * rayDir ^ 2 * (√(2 * π) : ℝ)) = ((√(2 * π) : ℝ) : ℂ) * (-(I * rayDir ^ 2)) := by
      ring
    have h2 : (-(I * rayDir ^ 2)).re = -rayDir.im := by
      rw [neg_re, I_mul_re, neg_neg, sq, mul_im, rayDir_re]
      ring
    rw [h, re_ofReal_mul, h2]
    exact mul_pos (Real.sqrt_pos.2 Real.two_pi_pos) (neg_pos.2 rayDir_im_neg)
  rw [integral_gaussian_complex_Ioi (by rw [neg_rayDir_sq_div_two_re]; norm_num), hu, one_div,
    sq_cpow_two_inv hure, hhalf]
  push_cast
  linear_combination -(I * √(π / 2)) * h3

private theorem integral_pow_three_mul_cexp_rayDir :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ 3 * cexp (-(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2) = 2 / rayDir := by
  have h3 := rayDir_pow_three
  have hne : rayDir ≠ 0 := exp_ne_zero _
  have h := integral_cpow_mul_cexp_neg_mul_sq_Ioi (b := -(rayDir ^ 2) / 2) (s := (3 : ℕ) + 1)
    (by rw [neg_rayDir_sq_div_two_re]; norm_num) (by norm_num)
  simp only [add_sub_cancel_right, cpow_natCast] at h
  have hexp : -((((3 : ℕ) : ℂ) + 1) / 2) = -((2 : ℕ) : ℂ) := by norm_num
  have hG : ((((3 : ℕ) : ℂ) + 1) / 2) = 1 + 1 := by norm_num
  rw [h, hexp, hG, cpow_neg, cpow_natCast, Gamma_add_one _ one_ne_zero, Gamma_one]
  field_simp
  linear_combination -h3

private theorem integrableOn_cexp_rayDir_mul (a : ℝ) :
    IntegrableOn (fun s : ℝ => cexp (-(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2)) (Ioi 0) ∧
      IntegrableOn (fun s : ℝ => ((√a)⁻¹ / 3 : ℂ) *
        ((s : ℂ) ^ 3 * cexp (-(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2))) (Ioi 0) := by
  refine ⟨(integrable_cexp_neg_mul_sq
    (by rw [neg_rayDir_sq_div_two_re]; norm_num)).integrableOn, Integrable.const_mul ?_ _⟩
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_pow_three_mul_cexp_rayDir]
  exact div_ne_zero two_ne_zero (exp_ne_zero _)

private theorem cexp_rayDir_mul_eq (a : ℝ) (s : ℝ) :
    cexp (-(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2) * (1 - (√a)⁻¹ / 3 * (s : ℂ) ^ 3) =
      cexp (-(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2) - ((√a)⁻¹ / 3 : ℂ) *
        ((s : ℂ) ^ 3 * cexp (-(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2)) := by
  ring

/-- `rayIntegral a = −i √(π/2) − (2/3) a^{−1/2} + O(a⁻¹)`. -/
private theorem isBigO_rayIntegral_sub :
    (fun a : ℝ => rayIntegral a - (-(I * √(π / 2)) - 2 / 3 * (√a)⁻¹)) =O[atTop] fun a => a⁻¹ := by
  refine IsBigO.of_bound (64 * ∫ s in Ioi (0 : ℝ), rayWeight s) ?_
  filter_upwards [eventually_ge_atTop 1] with a ha
  obtain ⟨hi1, hi2⟩ := integrableOn_cexp_rayDir_mul a
  set M : ℝ → ℂ := fun s =>
    cexp (-(-(rayDir ^ 2) / 2) * (s : ℂ) ^ 2) * (1 - (√a)⁻¹ / 3 * (s : ℂ) ^ 3) with hM
  set E : ℝ → ℂ := fun s =>
    cexp (a * (((√a)⁻¹ * s : ℝ) * rayDir - log (1 + ((√a)⁻¹ * s : ℝ) * rayDir)))
  have hMi : IntegrableOn M (Ioi 0) := by
    simp only [hM, cexp_rayDir_mul_eq]
    exact hi1.sub hi2
  have hMv : rayDir * ∫ s in Ioi (0 : ℝ), M s = -(I * √(π / 2)) - 2 / 3 * (√a)⁻¹ := by
    simp only [hM, cexp_rayDir_mul_eq]
    rw [integral_sub hi1 hi2, integral_const_mul, integral_pow_three_mul_cexp_rayDir, mul_sub,
      integral_cexp_rayDir]
    have hne : rayDir ≠ 0 := exp_ne_zero _
    field_simp
  have hbound : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ‖E s - M s‖ ≤ 64 * a⁻¹ * rayWeight s :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs => norm_cexp_rayDir_sub_le ha hs
  have hdi : IntegrableOn (fun s => E s - M s) (Ioi 0) := by
    refine (integrableOn_rayWeight.const_mul (64 * a⁻¹)).mono' ?_ hbound
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hEi : IntegrableOn E (Ioi 0) :=
    (hdi.add hMi).congr_fun (fun s _ => sub_add_cancel (E s) (M s)) measurableSet_Ioi
  rw [rayIntegral, ← hMv, ← mul_sub, ← integral_sub hEi hMi, norm_mul, norm_rayDir, one_mul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ a⁻¹)]
  refine (norm_integral_le_of_norm_le (integrableOn_rayWeight.const_mul (64 * a⁻¹)) hbound).trans ?_
  rw [integral_const_mul]
  linarith

private theorem isBigO_rayIntegral_one : rayIntegral =O[atTop] fun _ => (1 : ℝ) := by
  have h : Tendsto (fun a : ℝ => -(I * √(π / 2)) - 2 / 3 * (((√a)⁻¹ : ℝ) : ℂ)) atTop
      (𝓝 (-(I * √(π / 2)) - 2 / 3 * ((0 : ℝ) : ℂ))) :=
    tendsto_const_nhds.sub (((continuous_ofReal.tendsto 0).comp
      Real.tendsto_sqrt_atTop.inv_tendsto_atTop).const_mul _)
  exact ((isBigO_rayIntegral_sub.trans (tendsto_inv_atTop_zero.isBigO_one ℝ)).add
    (h.isBigO_one ℝ)).congr_left fun a => sub_add_cancel _ _

/-! ### The transition of `x^{1−a} γ*(1 − a, −x)` -/

/-- The increment of `Γ(1 − a, x e^{πi})` from the transition point. -/
private theorem upperIncompleteGammaLog_transition_eq {a y : ℝ} (ha : 0 < a)
    (hx : 0 < a + √(2 * a) * y) :
    upperIncompleteGammaLog (1 - a) (Real.log (a + √(2 * a) * y) + π * I) =
      upperIncompleteGammaLog (1 - a) (Real.log a + π * I) +
        cexp (-(π * I * a)) *
          (Real.exp (a - a * Real.log a) * (√(2 * a) * phaseIntegral 1 a y) : ℝ) := by
  rw [sqrt_two_mul_mul_phaseIntegral 1 ha]
  set x := a + √(2 * a) * y
  have hpos {t : ℝ} (ht : t ∈ uIcc a x) : 0 < t := lt_of_lt_of_le (lt_min ha hx) ht.1
  have hd (t : ℝ) (ht : t ∈ uIcc a x) :
      HasDerivAt (fun t : ℝ => upperIncompleteGammaLog (1 - a) (Real.log t + π * I))
        (cexp (-(π * I * a)) * (Real.exp (t - a * Real.log t) : ℝ)) t := by
    have ht0 := hpos ht
    have hcexp : cexp (Real.log t) = t := by rw [← ofReal_exp, Real.exp_log ht0]
    have hw : cexp (Real.log t + π * I) = -t := by
      rw [exp_add, exp_pi_mul_I, hcexp, mul_neg_one]
    refine ((hasDerivAt_upperIncompleteGammaLog (1 - a) (Real.log t + π * I)).comp t
      ((Real.hasDerivAt_log ht0.ne').ofReal_comp.add_const (π * I))).congr_deriv ?_
    have he : (1 - a) * (Real.log t + π * I) - -(t : ℂ) =
        -(π * I * a) + ((t - a * Real.log t : ℝ) : ℂ) + Real.log t + π * I := by
      push_cast
      ring
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
    rw [hw, he, exp_add _ (π * I), exp_pi_mul_I, exp_add _ (Real.log t : ℂ), hcexp, exp_add,
      ofReal_inv, ofReal_exp]
    field_simp
  have hcont : ContinuousOn
      (fun t : ℝ => cexp (-(π * I * a)) * ((Real.exp (t - a * Real.log t) : ℝ) : ℂ))
      (uIcc a x) := by
    refine continuousOn_const.mul (continuous_ofReal.comp_continuousOn ?_)
    exact (continuousOn_id.sub (continuousOn_const.mul
      (continuousOn_id.log fun t ht => (hpos ht).ne'))).rexp
  rw [← sub_eq_iff_eq_add', ← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    hcont.intervalIntegrable, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul]
  congr 2
  refine intervalIntegral.integral_congr fun t ht => ?_
  simp only [Real.log_div (hpos ht).ne' ha.ne', ← Real.exp_add]
  ring_nf

private theorem inv_Gamma_one_sub {a : ℝ} (ha : 0 < a) :
    (Complex.Gamma (1 - a))⁻¹ = (Real.Gamma a : ℂ) * (Real.sin (π * a) / π : ℝ) := by
  have h := Complex.inv_Gamma_mul_inv_Gamma_one_sub (a : ℂ)
  have hG : Complex.Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using ha)
  rw [inv_mul_eq_iff_eq_mul₀ hG] at h
  rw [h, ← Gamma_ofReal]
  push_cast
  rfl

/-- `x^{1−a} γ*(1 − a, −x)` in terms of the two integrals. -/
private theorem cpow_mul_tricomiIncompleteGamma_transition_eq {a y : ℝ} (ha : 0 < a)
    (hx : 0 < a + √(2 * a) * y) :
    ((a + √(2 * a) * y : ℝ) : ℂ) ^ (1 - (a : ℂ)) *
        tricomiIncompleteGamma (1 - a) (-((a + √(2 * a) * y : ℝ) : ℂ)) =
      (Real.sin (π * a) / π : ℝ) * ((a ^ (1 / 2 - a) * Real.exp a * Real.Gamma a : ℝ) *
        (√2 * phaseIntegral 1 a y - rayIntegral a)) - cexp (π * I * a) := by
  have hV := upperIncompleteGammaLog_transition_eq ha hx
  set x := a + √(2 * a) * y
  have hcexp {t : ℝ} (ht : 0 < t) : cexp (Real.log t) = t := by
    rw [← ofReal_exp, Real.exp_log ht]
  have hD := upperIncompleteGammaLog_div_Gamma (1 - a) (Real.log x + π * I)
  have hpow : cexp ((1 - a) * (Real.log x + π * I)) = -((x : ℂ) ^ (1 - (a : ℂ)) *
      cexp (-(π * I * a))) := by
    have he : (1 - a) * (Real.log x + π * I) =
        Real.log x * (1 - (a : ℂ)) + -(π * I * a) + π * I := by ring
    rw [he, exp_add _ (π * I), exp_pi_mul_I, exp_add, cpow_def_of_ne_zero (ofReal_ne_zero.2 hx.ne'),
      ← ofReal_log hx.le]
    ring
  have hbase : cexp ((1 - a) * (Real.log a + π * I) + a) =
      -(a * (Real.exp (a - a * Real.log a) : ℝ) * cexp (-(π * I * a))) := by
    have he : (1 - a) * (Real.log a + π * I) + a =
        Real.log a + ((a - a * Real.log a : ℝ) : ℂ) + -(π * I * a) + π * I := by
      push_cast
      ring
    rw [he, exp_add _ (π * I), exp_pi_mul_I, exp_add, exp_add, hcexp ha, ofReal_exp]
    ring
  have hS : a ^ (1 / 2 - a) * Real.exp a = √a * Real.exp (a - a * Real.log a) := by
    rw [Real.rpow_sub ha, ← Real.sqrt_eq_rpow, Real.exp_sub, Real.rpow_def_of_pos ha,
      mul_comm (Real.log a)]
    ring
  have ha2 : (a : ℂ) * ((√a)⁻¹ : ℝ) = (√a : ℝ) := by
    rw [← ofReal_mul, ← div_eq_mul_inv, Real.div_sqrt]
  have hee : cexp (-(π * I * a)) * cexp (π * I * a) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  rw [div_eq_mul_inv, inv_Gamma_one_sub ha, hV, upperIncompleteGammaLog_one_sub_log_add_pi_mul_I ha,
    hbase, hpow, exp_add, exp_pi_mul_I, hcexp hx, Real.sqrt_mul zero_le_two] at hD
  rw [hS]
  push_cast at hD ha2 ⊢
  rw [mul_neg_one] at hD
  generalize cexp (π * I * a) = e at hee ⊢
  generalize cexp (-(π * I * a)) = e' at hee hD
  generalize cexp (a - a * (Real.log a : ℂ)) = K at hD ⊢
  linear_combination -e * hD +
    (-((x : ℂ) ^ (1 - (a : ℂ)) * tricomiIncompleteGamma (1 - a) (-x)) +
      Real.Gamma a * (sin (π * a) / π) * K * √a *
        (√2 * phaseIntegral 1 a y - rayIntegral a)) * hee -
    Real.Gamma a * (sin (π * a) / π) * K * rayIntegral a * e * e' * ha2

/-- **DLMF 8.11.11.** With `x = a + √(2a) y` and Dawson's integral `F`,
`x^{1−a} γ*(1 − a, −x) = −cos(πa) + (sin(πa)/π) (2√π F(y) + ⅔ √(2π/a) (1 − y²)) e^{y²} + O(a⁻¹)` as
`a → +∞`, uniformly for `y ∈ [−Y, Y]`. -/
theorem _root_.Complex.tricomiIncompleteGamma_transition_isBigO (Y : ℝ) :
    (fun q : ℝ × ℝ =>
      ((q.1 + √(2 * q.1) * q.2 : ℝ) : ℂ) ^ (1 - (q.1 : ℂ)) *
          tricomiIncompleteGamma (1 - q.1) (-((q.1 + √(2 * q.1) * q.2 : ℝ) : ℂ)) +
        (Real.cos (π * q.1) : ℂ) -
        ((Real.sin (π * q.1) / π : ℝ) : ℂ) *
          (2 * (√π : ℂ) * dawson (q.2 : ℂ) + ((2 / 3 * √(2 * π / q.1) * (1 - q.2 ^ 2) : ℝ) : ℂ)) *
          (Real.exp (q.2 ^ 2) : ℂ))
      =O[atTop ×ˢ 𝓟 (Icc (-Y) Y)] fun q => q.1⁻¹ := by
  have hfst := tendsto_fst (f := atTop (α := ℝ)) (g := 𝓟 (Icc (-Y) Y))
  have hI := (isBigO_phaseIntegral_one one_ne_zero Y).const_mul_left √2
  have hR0 := isBigO_rayIntegral_one.comp_tendsto hfst
  have h1 := (Complex.isBigO_ofReal_left.2 (isBigO_stirling_sub.comp_tendsto hfst)).mul
    ((Complex.isBigO_ofReal_left.2 hI).sub hR0)
  have h2 := (Complex.isBigO_ofReal_left.2 (isBigO_phaseIntegral_sub one_ne_zero Y)).const_mul_left
    ((√(2 * π) * √2 : ℝ) : ℂ)
  have h3 := (isBigO_rayIntegral_sub.comp_tendsto hfst).const_mul_left ((√(2 * π) : ℝ) : ℂ)
  have hsin : (fun q : ℝ × ℝ => ((Real.sin (π * q.1) / π : ℝ) : ℂ))
      =O[atTop ×ˢ 𝓟 (Icc (-Y) Y)] fun _ => (1 : ℝ) := by
    refine IsBigO.of_bound (1 / π) (Eventually.of_forall fun q => ?_)
    rw [norm_real, norm_div, norm_one, mul_one, Real.norm_of_nonneg Real.pi_pos.le]
    gcongr
    exact Real.abs_sin_le_one _
  refine (hsin.mul (((h1.congr_right fun _ => mul_one _).add h2).sub h3)).congr' ?_
    (Eventually.of_forall fun _ => one_mul _)
  filter_upwards [eventually_transition_pos Y] with q ⟨ha, hx⟩
  have hsa : (√q.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ha).ne'
  have hsπ : (√π : ℂ) ^ 2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hs2 : (√2 : ℂ) ^ 2 = 2 := by rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  have hexp : cexp (π * I * q.1) = Real.cos (π * q.1) + Real.sin (π * q.1) * I := by
    rw [ofReal_cos, ofReal_sin, ← exp_mul_I]
    push_cast
    ring_nf
  have hee : (Real.exp (-q.2 ^ 2) : ℂ) * Real.exp (q.2 ^ 2) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [Function.comp_apply]
  rw [cpow_mul_tricomiIncompleteGamma_transition_eq ha hx, hexp, dawson_ofReal,
    Real.sqrt_mul zero_le_two π, Real.sqrt_div Real.pi_pos.le, Real.sqrt_div (by positivity),
    Real.sqrt_mul zero_le_two π]
  simp only [one_mul, mul_one]
  generalize (∫ s in (0 : ℝ)..q.2, Real.exp (s ^ 2)) = D
  generalize phaseIntegral 1 q.1 q.2 = P
  generalize rayIntegral q.1 = R
  push_cast at hee ⊢
  rw [← hsπ] at hπ ⊢
  field_simp
  generalize sin ((√π : ℂ) ^ 2 * q.1) = u
  linear_combination
    (√π * u * √2 * (1 + q.2 ^ 2 * cexp (q.2 ^ 2) - cexp (q.2 ^ 2)) - 3 * √π * u * √q.1 * D) * hs2 +
      6 * √π * u * √q.1 * D * hee

end TauCeti

end
