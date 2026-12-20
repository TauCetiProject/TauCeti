/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecialFunctions.Gamma.Fourier
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The vertical-line Beta integrals

For `Re w > 0`, `Re z > 0` and `Re (a + b) > 1`, Cauchy's Beta integral (DLMF 5.12.8) is

```text
(2π)⁻¹ ∫_ℝ (w + it)^{−a} (z − it)^{−b} dt = Γ(a + b − 1) (w + z)^{1−a−b} / (Γ(a) Γ(b)),
```

and for `0 < c < 1` and `Re (a + b) > 0` its case `w = c`, `z = 1 − c` (DLMF 5.12.9) is

```text
(2π)⁻¹ ∫_ℝ (c + iy)^{−a} (1 − c − iy)^{−1−b} dy = Γ(a + b) / (Γ(a) Γ(1 + b)).
```

All powers are principal, with bases of positive real part, and both integrals converge
absolutely. DLMF gives the respective right sides as `(w + z)^{1−a−b} / ((a + b − 1) B(a, b))`
and `1 / (b B(a, b))`. In the stated ranges, our formulation of
5.12.8 uses `Γ(a)⁻¹` and `Γ(b)⁻¹` and vanishes at poles of `Γ(a)` or `Γ(b)`. Formula 5.12.9 uses
`Γ(a)⁻¹` and `Γ(1 + b)⁻¹` and vanishes at poles of `Γ(a)` or `Γ(1 + b)`.

For `Re a > 0` and `Re b > 1` the first formula is the multiplication formula
`∫ 𝓕f · g = ∫ f · 𝓕g` for the kernel `f(x) = x^{a−1} e^{−wx}` on `(0, ∞)` and an inverse power `g`,
whose transforms are known. It extends to `Re (a + b) > 1` by the relation
`(a + b − 1) I(a, b) = b (w + z) I(a, b + 1)`, obtained by integrating the derivative of
`(w + it)^{1−a} (z − it)^{−b}`, and its mirror image in `a`.

## Main results

* `Complex.integrable_vertical_beta`: absolute convergence for `Re w, Re z ≠ 0`
  and `Re (a + b) > 1`.
* `Complex.integral_vertical_beta`: DLMF 5.12.8, with its convergence.
* `Complex.integral_vertical_beta_one_sub`: DLMF 5.12.9, with its convergence.

The formal statements, and the case `Re a > 0`, `Re b > 1`, are adapted from
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Gamma/BetaFunction/Vertical.lean`, where the remaining parameters are reached by analytic
continuation.

## References

* NIST *Digital Library of Mathematical Functions*, 5.12.8 and 5.12.9,
  <https://dlmf.nist.gov/5.12>.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real FourierTransform

namespace Complex

variable (a : ℂ) {b w z : ℂ}

/-! ### Convergence -/

/-- The integrand `(w + it)^{−a} (z − it)^{−b}` of Cauchy's Beta integral is integrable on `ℝ` for
`Re w ≠ 0`, `Re z ≠ 0` and `Re (a + b) > 1`. -/
theorem integrable_vertical_beta (hw : w.re ≠ 0) (hz : z.re ≠ 0) (hab : 1 < (a + b).re) :
    Integrable fun t : ℝ => (w + I * t) ^ (-a) * (z - I * t) ^ (-b) := by
  obtain ⟨C, hC⟩ := exists_norm_add_I_mul_cpow_mul_sub_I_mul_cpow_le hw hz a b
  have h := (TauCeti.integrable_sub_I_mul_cpow_neg (s := ((a + b).re : ℝ))
    (by simpa using hab) hz).norm.const_mul C
  refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun t => ?_)
  refine (hC t).trans_eq ?_
  rw [← ofReal_neg, norm_cpow_real]

/-! ### The evaluation -/

variable {a}

/-- The case `Re a > 0`, `Re b > 1` of Cauchy's Beta integral, from `∫ 𝓕f · g = ∫ f · 𝓕g`. -/
private theorem integral_vertical_beta_of_re (hw : 0 < w.re) (hz : 0 < z.re) (ha : 0 < a.re)
    (hb : 1 < b.re) :
    1 / (2 * π) * ∫ t : ℝ, (w + I * t) ^ (-a) * (z - I * t) ^ (-b) =
      Gamma (a + b - 1) * (w + z) ^ (1 - a - b) * (Gamma a)⁻¹ * (Gamma b)⁻¹ := by
  set f : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun x : ℝ => (x : ℂ) ^ (a - 1) * exp (-(w * x))
  set h : ℝ → ℂ := fun ω => (z + 2 * π * I * ω) ^ (-b)
  have hf : Integrable f :=
    (integrableOn_cpow_mul_exp_neg_mul_Ioi ha hw).integrable_indicator measurableSet_Ioi
  have hg : Integrable fun ω => h (-ω) :=
    (TauCeti.integrable_add_two_pi_I_mul_cpow_neg hb hz.ne').comp_neg
  have key : ∫ ω, 𝓕 f ω • h (-ω) = ∫ x, f x • 𝓕 (fun ω => h (-ω)) x := by
    simpa using hf.integral_bilin_fourier_eq hg (.lsmul ℂ ℂ)
  -- the left side is the vertical integral at `t = 2πω`
  set G : ℝ → ℂ := fun t => Gamma a * ((w + I * t) ^ (-a) * (z - I * t) ^ (-b))
  have hl (ω : ℝ) : 𝓕 f ω • h (-ω) = G (2 * π * ω) := by
    rw [TauCeti.fourier_indicator_Ioi_cpow_mul_exp_neg_mul ha hw, smul_eq_mul, mul_assoc]
    simp only [h, G]
    push_cast
    ring_nf
  -- the right side is a Gamma integral
  have hr (x : ℝ) : f x • 𝓕 (fun ω => h (-ω)) x = (Ioi (0 : ℝ)).indicator
      (fun x : ℝ => (Gamma b)⁻¹ * ((x : ℂ) ^ (a + b - 1 - 1) * exp (-((w + z) * x)))) x := by
    rw [← Real.fourierInv_eq_fourier_comp_neg, TauCeti.fourierInv_add_two_pi_I_mul_cpow_neg hb hz]
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hx)
      simp only [f, indicator_of_mem hx, smul_eq_mul]
      have hexp : a + b - 1 - 1 = (a - 1) + (b - 1) := by ring
      have hlin : -((w + z) * x) = -(w * x) + -(z * x) := by ring
      rw [hexp, cpow_add _ _ hx0, hlin, exp_add]
      ring
    · simp [f, indicator_of_notMem hx]
  simp only [hl, hr] at key
  rw [Measure.integral_comp_mul_left, integral_indicator measurableSet_Ioi] at key
  simp only [G, integral_const_mul] at key
  rw [integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos
      (by simp only [add_re, sub_re, one_re]; linarith) (by simpa using add_pos hw hz),
    abs_of_pos (by positivity), real_smul] at key
  have hΓ := Gamma_ne_zero_of_re_pos ha
  have hexp : 1 - a - b = -(a + b - 1) := by ring
  rw [hexp, ← mul_right_inj' hΓ]
  push_cast at key
  field_simp at key ⊢
  linear_combination key

/-- `(w + it)^{1−a} (z − it)^{−b}` tends to `0` as `|t| → ∞` when `Re (a + b) > 1`. -/
private theorem tendsto_vertical_beta (hw : 0 < w.re) (hz : 0 < z.re) (hab : 1 < (a + b).re)
    {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (fun t : ℝ => (w + I * t) ^ (1 - a) * (z - I * t) ^ (-b)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_norm_add_I_mul_cpow_mul_sub_I_mul_cpow_le hw.ne' hz.ne' (a - 1) b
  have hn : Tendsto (fun t : ℝ => ‖z - I * t‖) l atTop := by
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right l (-‖z‖) hl)
    have h := norm_sub_norm_le (I * t) z
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, norm_sub_rev] at h
    linarith
  have h0 := ((tendsto_rpow_neg_atTop (y := (a - 1 + b).re)
    (by simp only [add_re, sub_re, one_re] at hab ⊢; linarith)).comp hn).const_mul C
  rw [mul_zero] at h0
  refine squeeze_zero_norm (fun t => ?_) h0
  rw [← neg_sub a 1]
  exact hC t

/-- Raising `b`: `(a + b − 1) I(a, b) = b (w + z) I(a, b + 1)` for the integral `I(a, b)` of
`(w + it)^{−a} (z − it)^{−b}`, when `Re (a + b) > 1`. -/
private theorem sub_one_mul_integral_vertical_beta (hw : 0 < w.re) (hz : 0 < z.re)
    (hab : 1 < (a + b).re) :
    (a + b - 1) * ∫ t : ℝ, (w + I * t) ^ (-a) * (z - I * t) ^ (-b) =
      b * (w + z) * ∫ t : ℝ, (w + I * t) ^ (-a) * (z - I * t) ^ (-(b + 1)) := by
  have hi := integrable_vertical_beta a hw.ne' hz.ne' hab
  have hi' := integrable_vertical_beta a (b := b + 1) hw.ne' hz.ne'
    (by simp only [add_re, one_re] at hab ⊢; linarith)
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => (w + I * t) ^ (1 - a) * (z - I * t) ^ (-b))
      (I * ((1 - a - b) * ((w + I * t) ^ (-a) * (z - I * t) ^ (-b)) +
        b * (w + z) * ((w + I * t) ^ (-a) * (z - I * t) ^ (-(b + 1))))) t := by
    have hw' : w + I * t ∈ slitPlane := Or.inl (by simpa using hw)
    have hz' : z - I * t ∈ slitPlane := Or.inl (by simpa using hz)
    have h₁ := (((hasDerivAt_id' (t : ℂ)).const_mul I).const_add w).cpow_const (c := 1 - a) hw'
    have h₂ := (((hasDerivAt_id' (t : ℂ)).const_mul I).const_sub z).cpow_const (c := -b) hz'
    have hb : (z - I * t) ^ (-b) = (z - I * t) ^ (-(b + 1)) * (z - I * t) := by
      have hexp : -b = -(b + 1) + 1 := by ring
      rw [hexp, cpow_add _ _ (slitPlane_ne_zero hz'), cpow_one]
    have ha : (w + I * t) ^ (1 - a) = (w + I * t) ^ (-a) * (w + I * t) := by
      have hexp : (1 : ℂ) - a = -a + 1 := by ring
      rw [hexp, cpow_add _ _ (slitPlane_ne_zero hw'), cpow_one]
    have ha' : (1 : ℂ) - a - 1 = -a := by ring
    have hb' : -b - 1 = -(b + 1) := by ring
    refine (h₁.mul h₂).comp_ofReal.congr_deriv ?_
    rw [ha', hb', ha, hb]
    ring
  have h := integral_of_hasDerivAt_of_tendsto hd
    (((hi.const_mul _).add (hi'.const_mul _)).const_mul I)
    (tendsto_vertical_beta hw hz hab tendsto_abs_atBot_atTop)
    (tendsto_vertical_beta hw hz hab tendsto_abs_atTop_atTop)
  rw [integral_const_mul, integral_add (hi.const_mul _) (hi'.const_mul _), integral_const_mul,
    integral_const_mul, sub_zero, mul_eq_zero] at h
  linear_combination -h.resolve_left I_ne_zero

/-- Cauchy's Beta integral for `Re a > 0`: raise `b` until `Re b > 1`. -/
private theorem integral_vertical_beta_of_re_pos (hw : 0 < w.re) (hz : 0 < z.re) (ha : 0 < a.re)
    (hab : 1 < (a + b).re) :
    1 / (2 * π) * ∫ t : ℝ, (w + I * t) ^ (-a) * (z - I * t) ^ (-b) =
      Gamma (a + b - 1) * (w + z) ^ (1 - a - b) * (Gamma a)⁻¹ * (Gamma b)⁻¹ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 - b.re)
  induction n generalizing b with
  | zero => exact integral_vertical_beta_of_re hw hz ha (by simpa using hn)
  | succ n ih =>
    have hab' : a + b - 1 ≠ 0 := fun h => by
      have h' := congrArg re h
      rw [sub_re, one_re, zero_re] at h'
      linarith
    have hwz : w + z ≠ 0 := fun h => by simpa [(add_pos hw hz).ne'] using congrArg re h
    have h := ih (b := b + 1) (by simp only [add_re, one_re] at hab ⊢; linarith)
      (by push_cast at hn; simp only [add_re, one_re]; linarith)
    have hΓ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one b
    have hrel := sub_one_mul_integral_vertical_beta hw hz hab
    have hΓarg : a + (b + 1) - 1 = a + b - 1 + 1 := by ring
    have hexp : 1 - a - (b + 1) = 1 - a - b - 1 := by ring
    rw [hΓarg, Gamma_add_one _ hab', hexp, cpow_sub _ _ hwz, cpow_one] at h
    apply mul_left_cancel₀ hab'
    rw [hΓ]
    linear_combination (norm := (field_simp; ring)) (1 / (2 * π)) * hrel + b * (w + z) * h

variable (a)

/-- **Cauchy's Beta integral along a vertical line** (DLMF 5.12.8): for `Re w > 0`, `Re z > 0` and
`Re (a + b) > 1`, the function `(w + it)^{−a} (z − it)^{−b}` is integrable on `ℝ` and
`(2π)⁻¹ ∫_ℝ (w + it)^{−a} (z − it)^{−b} dt = Γ(a + b − 1) (w + z)^{1−a−b} Γ(a)⁻¹ Γ(b)⁻¹`. When `a`
or `b` is a pole of `Γ` the integral is `0`, in agreement with Mathlib's value `Γ = 0` there. -/
theorem integral_vertical_beta (hw : 0 < w.re) (hz : 0 < z.re) (hab : 1 < (a + b).re) :
    Integrable (fun t : ℝ => (w + I * t) ^ (-a) * (z - I * t) ^ (-b)) ∧
    1 / (2 * π) * ∫ t : ℝ, (w + I * t) ^ (-a) * (z - I * t) ^ (-b) =
      Gamma (a + b - 1) * (w + z) ^ (1 - a - b) * (Gamma a)⁻¹ * (Gamma b)⁻¹ := by
  refine ⟨integrable_vertical_beta a hw.ne' hz.ne' hab, ?_⟩
  rcases lt_or_ge 0 a.re with ha | ha
  · exact integral_vertical_beta_of_re_pos hw hz ha hab
  -- otherwise `Re b > 1`, and `t ↦ -t` exchanges `(a, w)` and `(b, z)`
  have h := integral_vertical_beta_of_re_pos (a := b) (b := a) hz hw
    (by rw [add_re] at hab; linarith) (by rwa [add_comm])
  rw [← integral_neg_eq_self] at h
  simp only [ofReal_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h
  have hfun : (fun t : ℝ => (w + I * t) ^ (-a) * (z - I * t) ^ (-b)) =
      fun t : ℝ => (z - I * t) ^ (-b) * (w + I * t) ^ (-a) := funext fun t => mul_comm _ _
  have hexp : 1 - a - b = 1 - b - a := by ring
  rw [hfun, add_comm a b, add_comm w z, hexp, h]
  ring

/-- **The vertical-line Beta integral** (DLMF 5.12.9): for `0 < c < 1` and `Re (a + b) > 0`, the
function `(c + iy)^{−a} (1 − c − iy)^{−1−b}` is integrable on `ℝ` and
`(2π)⁻¹ ∫_ℝ (c + iy)^{−a} (1 − c − iy)^{−1−b} dy = Γ(a + b) Γ(a)⁻¹ Γ(1 + b)⁻¹`. -/
theorem integral_vertical_beta_one_sub {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hab : 0 < (a + b).re) :
    Integrable (fun y : ℝ => (c + I * y) ^ (-a) * (1 - c - I * y) ^ (-1 - b)) ∧
    1 / (2 * π) * ∫ y : ℝ, (c + I * y) ^ (-a) * (1 - c - I * y) ^ (-1 - b) =
      Gamma (a + b) * (Gamma a)⁻¹ * (Gamma (1 + b))⁻¹ := by
  have h := integral_vertical_beta a (w := c) (z := 1 - c) (b := 1 + b) (by simpa using hc₀)
    (by simpa using hc₁) (by simp only [add_re, one_re] at hab ⊢; linarith)
  have hexp : -(1 + b) = -1 - b := by ring
  have hsum : a + (1 + b) - 1 = a + b := by ring
  have hbase : (c : ℂ) + (1 - c) = 1 := by ring
  simpa only [hexp, hsum, hbase, one_cpow, mul_one] using h

end Complex
