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
absolutely. DLMF prints the right sides with `1 / B(a, b)`. With the reciprocals `Γ(a)⁻¹`, `Γ(b)⁻¹`
the formulas hold for all complex `a`, `b` in the stated ranges, including the poles of `Γ(a)` and
`Γ(b)`, where the integrals vanish.

For `Re a > 0` and `Re b > 1` the first formula is the multiplication formula
`∫ 𝓕f · g = ∫ f · 𝓕g` for the kernel `f(x) = x^{a−1} e^{−wx}` on `(0, ∞)` and an inverse power `g`,
whose transforms are known. It extends to `Re (a + b) > 1` by the relation
`(a + b − 1) I(a, b) = b (w + z) I(a, b + 1)`, obtained by integrating the derivative of
`(w + it)^{1−a} (z − it)^{−b}`, and its mirror image in `a`.

## Main results

* `Complex.integrable_vertical_beta`: absolute convergence for `Re (a + b) > 1`.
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

variable {a b w z : ℂ}

/-! ### Convergence -/

private theorem add_I_mul_ne_zero (hw : 0 < w.re) (t : ℝ) : w + I * t ≠ 0 := fun h => by
  simpa [hw.ne'] using congrArg re h

private theorem sub_I_mul_ne_zero (hz : 0 < z.re) (t : ℝ) : z - I * t ≠ 0 := fun h => by
  simpa [hz.ne'] using congrArg re h

/-- `‖w + it‖ ≤ K ‖z − it‖` with `K = 1 + ‖w + z‖ / Re z`, since `(w + it) + (z − it) = w + z`. -/
private theorem norm_add_I_mul_le (w : ℂ) (hz : 0 < z.re) (t : ℝ) :
    ‖w + I * t‖ ≤ (1 + ‖w + z‖ / z.re) * ‖z - I * t‖ := by
  have h₁ : ‖w + I * t‖ ≤ ‖w + z‖ + ‖z - I * t‖ := by
    have h := norm_sub_le (w + z) (z - I * t)
    rwa [show w + z - (z - I * t) = w + I * t by ring] at h
  have h₂ : z.re ≤ ‖z - I * t‖ := by simpa using re_le_norm (z - I * t)
  have h₃ : ‖w + z‖ ≤ ‖w + z‖ / z.re * ‖z - I * t‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hz]
    gcongr
  linarith

/-- `‖w + it‖^σ` is at most a constant multiple of `‖z − it‖^σ`, for every real `σ`. -/
private theorem exists_norm_add_I_mul_rpow_le (hw : 0 < w.re) (hz : 0 < z.re) (σ : ℝ) :
    ∃ C, ∀ t : ℝ, ‖w + I * t‖ ^ σ ≤ C * ‖z - I * t‖ ^ σ := by
  rcases le_total 0 σ with hσ | hσ
  · refine ⟨(1 + ‖w + z‖ / z.re) ^ σ, fun t => ?_⟩
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_add_I_mul_le w hz t) hσ
  · refine ⟨(1 + ‖z + w‖ / w.re)⁻¹ ^ σ, fun t => ?_⟩
    have hK : 0 < 1 + ‖z + w‖ / w.re := by positivity
    have h := norm_add_I_mul_le z hw (-t)
    rw [ofReal_neg, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos
      (mul_pos (inv_pos.2 hK) (norm_pos_iff.2 (sub_I_mul_ne_zero hz t)))
      ((inv_mul_le_iff₀ hK).2 h) hσ

/-- The integrand is bounded by a multiple of `‖z − it‖^{−Re (a + b)}`. -/
private theorem exists_norm_vertical_beta_le (hw : 0 < w.re) (hz : 0 < z.re) (a b : ℂ) :
    ∃ C, ∀ t : ℝ, ‖(w + I * t) ^ (-a) * (z - I * t) ^ (-b)‖ ≤
      C * ‖z - I * t‖ ^ (-(a + b).re) := by
  obtain ⟨C, hC⟩ := exists_norm_add_I_mul_rpow_le hw hz (-a).re
  refine ⟨C * Real.exp (π * |(-a).im|) * Real.exp (π * |(-b).im|), fun t => ?_⟩
  have hx : 0 < ‖z - I * t‖ := norm_pos_iff.2 (sub_I_mul_ne_zero hz t)
  have h₁ := (norm_cpow_le_mul_exp (w + I * t) (-a)).trans
    (mul_le_mul_of_nonneg_right (hC t) (Real.exp_nonneg _))
  have h₂ := norm_cpow_le_mul_exp (z - I * t) (-b)
  rw [norm_mul, ← neg_re, neg_add, add_re, Real.rpow_add hx]
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans_eq ?_
  ring

/-- For `Re s > 1` and `Re z ≠ 0`, `t ↦ (z − it)^{−s}` is integrable on `ℝ`. -/
private theorem integrable_sub_I_mul_cpow_neg {s : ℂ} (hs : 1 < s.re) (hz : z.re ≠ 0) :
    Integrable fun t : ℝ => (z - I * t) ^ (-s) := by
  have h := (TauCeti.integrable_add_two_pi_I_mul_cpow_neg hs hz).comp_mul_left'
    (R := -(2 * π)⁻¹) (by simp [Real.pi_ne_zero])
  refine h.congr (.of_forall fun t => ?_)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  dsimp only
  congr 1
  push_cast
  field_simp
  ring

/-- The integrand `(w + it)^{−a} (z − it)^{−b}` of Cauchy's Beta integral is integrable on `ℝ` for
`Re w > 0`, `Re z > 0` and `Re (a + b) > 1`. -/
theorem integrable_vertical_beta (hw : 0 < w.re) (hz : 0 < z.re) (hab : 1 < (a + b).re) :
    Integrable fun t : ℝ => (w + I * t) ^ (-a) * (z - I * t) ^ (-b) := by
  obtain ⟨C, hC⟩ := exists_norm_vertical_beta_le hw hz a b
  have h := (integrable_sub_I_mul_cpow_neg (s := ((a + b).re : ℝ)) (by simpa using hab)
    hz.ne').norm.const_mul C
  refine h.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun t => ?_)
  refine (hC t).trans_eq ?_
  rw [← ofReal_neg, norm_cpow_real]

/-! ### The evaluation -/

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
      rw [show a + b - 1 - 1 = (a - 1) + (b - 1) by ring, cpow_add _ _ hx0,
        show -((w + z) * x) = -(w * x) + -(z * x) by ring, exp_add]
      ring
    · simp [f, indicator_of_notMem hx]
  simp only [hl, hr] at key
  rw [Measure.integral_comp_mul_left, integral_indicator measurableSet_Ioi] at key
  simp only [G, integral_const_mul] at key
  rw [integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos
      (by simp only [add_re, sub_re, one_re]; linarith) (by simpa using add_pos hw hz),
    abs_of_pos (by positivity), real_smul] at key
  have hΓ := Gamma_ne_zero_of_re_pos ha
  rw [show 1 - a - b = -(a + b - 1) by ring, ← mul_right_inj' hΓ]
  push_cast at key
  field_simp at key ⊢
  linear_combination key

/-- `(w + it)^{1−a} (z − it)^{−b}` tends to `0` as `|t| → ∞` when `Re (a + b) > 1`. -/
private theorem tendsto_vertical_beta (hw : 0 < w.re) (hz : 0 < z.re) (hab : 1 < (a + b).re)
    {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (fun t : ℝ => (w + I * t) ^ (1 - a) * (z - I * t) ^ (-b)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_norm_vertical_beta_le hw hz (a - 1) b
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
  have hi := integrable_vertical_beta hw hz hab
  have hi' := integrable_vertical_beta (a := a) (b := b + 1) hw hz
    (by simp only [add_re, one_re] at hab ⊢; linarith)
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => (w + I * t) ^ (1 - a) * (z - I * t) ^ (-b))
      (I * ((1 - a - b) * ((w + I * t) ^ (-a) * (z - I * t) ^ (-b)) +
        b * (w + z) * ((w + I * t) ^ (-a) * (z - I * t) ^ (-(b + 1))))) t := by
    have hw' : w + I * t ∈ slitPlane := Or.inl (by simpa using hw)
    have hz' : z - I * t ∈ slitPlane := Or.inl (by simpa using hz)
    have h₁ := (((hasDerivAt_id' (t : ℂ)).const_mul I).const_add w).cpow_const (c := 1 - a) hw'
    have h₂ := (((hasDerivAt_id' (t : ℂ)).const_mul I).const_sub z).cpow_const (c := -b) hz'
    have hb : (z - I * t) ^ (-b) = (z - I * t) ^ (-(b + 1)) * (z - I * t) := by
      conv_lhs => rw [show -b = -(b + 1) + 1 by ring]
      rw [cpow_add _ _ (slitPlane_ne_zero hz'), cpow_one]
    refine (h₁.mul h₂).comp_ofReal.congr_deriv ?_
    rw [show (1 : ℂ) - a - 1 = -a by ring, show -b - 1 = -(b + 1) by ring,
      show (1 : ℂ) - a = -a + 1 by ring, cpow_add _ _ (slitPlane_ne_zero hw'), cpow_one,
      hb]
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
    rw [← mul_right_inj' hab', mul_left_comm, sub_one_mul_integral_vertical_beta hw hz hab,
      mul_left_comm, h, show a + (b + 1) - 1 = a + b - 1 + 1 by ring, Gamma_add_one _ hab', hΓ,
      show 1 - a - (b + 1) = 1 - a - b - 1 by ring, cpow_sub _ _ hwz, cpow_one]
    field_simp

/-- **Cauchy's Beta integral along a vertical line** (DLMF 5.12.8): for `Re w > 0`, `Re z > 0` and
`Re (a + b) > 1`, the function `(w + it)^{−a} (z − it)^{−b}` is integrable on `ℝ` and
`(2π)⁻¹ ∫_ℝ (w + it)^{−a} (z − it)^{−b} dt = Γ(a + b − 1) (w + z)^{1−a−b} Γ(a)⁻¹ Γ(b)⁻¹`. When `a`
or `b` is a pole of `Γ` the integral is `0`, in agreement with Mathlib's value `Γ = 0` there. -/
theorem integral_vertical_beta (hw : 0 < w.re) (hz : 0 < z.re) (hab : 1 < (a + b).re) :
    Integrable (fun t : ℝ => (w + I * t) ^ (-a) * (z - I * t) ^ (-b)) ∧
    1 / (2 * π) * ∫ t : ℝ, (w + I * t) ^ (-a) * (z - I * t) ^ (-b) =
      Gamma (a + b - 1) * (w + z) ^ (1 - a - b) * (Gamma a)⁻¹ * (Gamma b)⁻¹ := by
  refine ⟨integrable_vertical_beta hw hz hab, ?_⟩
  rcases lt_or_ge 0 a.re with ha | ha
  · exact integral_vertical_beta_of_re_pos hw hz ha hab
  -- otherwise `Re b > 1`, and `t ↦ -t` exchanges `(a, w)` and `(b, z)`
  have h := integral_vertical_beta_of_re_pos (a := b) (b := a) hz hw
    (by rw [add_re] at hab; linarith) (by rwa [add_comm])
  rw [← integral_neg_eq_self] at h
  simp only [ofReal_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h
  rw [add_comm a b, add_comm w z, sub_right_comm, mul_right_comm, ← h]
  simp only [mul_comm]

/-- **The vertical-line Beta integral** (DLMF 5.12.9): for `0 < c < 1` and `Re (a + b) > 0`, the
function `(c + iy)^{−a} (1 − c − iy)^{−1−b}` is integrable on `ℝ` and
`(2π)⁻¹ ∫_ℝ (c + iy)^{−a} (1 − c − iy)^{−1−b} dy = Γ(a + b) Γ(a)⁻¹ Γ(1 + b)⁻¹`. -/
theorem integral_vertical_beta_one_sub {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hab : 0 < (a + b).re) :
    Integrable (fun y : ℝ => (c + I * y) ^ (-a) * (1 - c - I * y) ^ (-1 - b)) ∧
    1 / (2 * π) * ∫ y : ℝ, (c + I * y) ^ (-a) * (1 - c - I * y) ^ (-1 - b) =
      Gamma (a + b) * (Gamma a)⁻¹ * (Gamma (1 + b))⁻¹ := by
  have h := integral_vertical_beta (w := c) (z := 1 - c) (a := a) (b := 1 + b) (by simpa using hc₀)
    (by simpa using hc₁) (by simp only [add_re, one_re] at hab ⊢; linarith)
  rwa [add_sub_cancel, one_cpow, mul_one, show a + (1 + b) - 1 = a + b by ring, neg_add'] at h

end Complex
