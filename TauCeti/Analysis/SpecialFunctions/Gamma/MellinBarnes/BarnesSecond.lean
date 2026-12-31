/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Barnes's second lemma

On a vertical line `Re s = σ` with `-Re a, -Re b, -Re c < σ < Re d, Re e`, which separates the
poles of `Γ(a + s) Γ(b + s) Γ(c + s)` from those of `Γ(d - s) Γ(e - s)`, **Barnes's second lemma**
is

`(1 / 2π) ∫ Γ(a + s) Γ(b + s) Γ(c + s) Γ(d - s) Γ(e - s) / Γ(a + b + c + d + e + s) dy =
  Γ(a + d) Γ(a + e) Γ(b + d) Γ(b + e) Γ(c + d) Γ(c + e) /
    (Γ(a + b + d + e) Γ(a + c + d + e) Γ(b + c + d + e))`,   `s = σ + i y`.

The proof applies Barnes's first lemma three times: once to write
`Γ(a + s) Γ(c + s) / Γ(a + b + c + d + e + s)` as a vertical integral, then to each of the two
integrals of the resulting double integral, after exchanging their order.

The integrand is integrable on every vertical line that meets no pole, whatever the parameter of
the Gamma function in the denominator.

## Main results

* `Complex.integrable_Gamma_mul_Gamma_mul_Gamma_mul_Gamma_mul_Gamma_div_Gamma`: integrability of
  `Γ(a + s) Γ(b + s) Γ(c + s) Γ(d - s) Γ(e - s) / Γ(f + s)` on vertical lines that meet no pole.
* `Complex.integral_Gamma_mul_Gamma_mul_Gamma_mul_Gamma_mul_Gamma_div_Gamma`: **Barnes's second
  lemma** on a separating vertical line.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, Lemma 3.6, (3.3.57), p. 105.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 2.4.3.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
  `DLMF/Gamma/Integrals/BarnesSummations.lean` (`barnes_second_lemma`), which has the same line
  form with another proof, through Euler's integral for `₂F₁` and Gauss's sum.
-/

public section

open Real MeasureTheory Filter
open Complex hiding exp log

namespace Complex

/-- The integrand of Barnes's second lemma, with an arbitrary parameter `f` in the denominator, is
integrable on every vertical line `Re s = σ` that meets no pole of
`Γ(a + s) Γ(b + s) Γ(c + s) Γ(d - s) Γ(e - s)`. -/
theorem integrable_Gamma_mul_Gamma_mul_Gamma_mul_Gamma_mul_Gamma_div_Gamma {a b c d e : ℂ}
    {σ : ℝ} (ha : ∀ n : ℕ, a.re + σ ≠ -n) (hb : ∀ n : ℕ, b.re + σ ≠ -n)
    (hc : ∀ n : ℕ, c.re + σ ≠ -n) (hd : ∀ n : ℕ, d.re - σ ≠ -n) (he : ∀ n : ℕ, e.re - σ ≠ -n)
    (f : ℂ) :
    Integrable fun y : ℝ ↦
      Gamma (a + (σ + y * I)) * Gamma (b + (σ + y * I)) * Gamma (c + (σ + y * I)) *
        Gamma (d - (σ + y * I)) * Gamma (e - (σ + y * I)) / Gamma (f + (σ + y * I)) := by
  simp only [← add_assoc, sub_add_eq_sub_sub, div_eq_mul_inv]
  replace ha : ∀ n : ℕ, (a + σ).re ≠ -n := by simpa using ha
  replace hb : ∀ n : ℕ, (b + σ).re ≠ -n := by simpa using hb
  replace hc : ∀ n : ℕ, (c + σ).re ≠ -n := by simpa using hc
  replace hd : ∀ n : ℕ, (d - σ).re ≠ -n := by simpa using hd
  replace he : ∀ n : ℕ, (e - σ).re ≠ -n := by simpa using he
  obtain ⟨A, hA, hAy⟩ := TauCeti.exists_norm_Gamma_add_I_le ha
  obtain ⟨B, hB, hBy⟩ := TauCeti.exists_norm_Gamma_add_I_le hb
  obtain ⟨C, hC, hCy⟩ := TauCeti.exists_norm_Gamma_add_I_le hc
  obtain ⟨D, hD, hDy⟩ := TauCeti.exists_norm_Gamma_sub_I_le hd
  obtain ⟨E, hE, hEy⟩ := TauCeti.exists_norm_Gamma_sub_I_le he
  obtain ⟨F, -, hFy⟩ := exists_norm_inv_Gamma_add_vertical_strip_rpow_le (f + σ) 0 0
  have hcont : Continuous fun y : ℝ ↦ (Gamma (f + σ + y * I))⁻¹ :=
    differentiable_one_div_Gamma.continuous.comp (by fun_prop)
  -- The five exponential decays `e^{-π|y|/2}` outweigh the growth `e^{π|y|/2}` of `1 / Γ`.
  refine ((TauCeti.integrable_one_add_abs_rpow_mul_exp_neg_mul_abs
    (((a + σ).re - 1 / 2) + ((b + σ).re - 1 / 2) + ((c + σ).re - 1 / 2) + ((d - σ).re - 1 / 2) +
      ((e - σ).re - 1 / 2) + (1 / 2 - (f + σ).re)) two_pi_pos).const_mul
        (A * B * C * D * E * F)).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · exact ((((((continuous_Gamma_add_mul_I ha).mul (continuous_Gamma_add_mul_I hb)).mul
      (continuous_Gamma_add_mul_I hc)).mul (continuous_Gamma_sub_mul_I hd)).mul
        (continuous_Gamma_sub_mul_I he)).mul hcont).aestronglyMeasurable
  · have hFy' : ‖(Gamma (f + σ + y * I))⁻¹‖ ≤
        F * (1 + |y|) ^ (1 / 2 - (f + σ).re) * Real.exp ((π / 2) * |y|) := by
      simpa using hFy (y * I) (by simp)
    have hy : 0 < 1 + |y| := by positivity
    have hexp : Real.exp (-(2 * π * |y|)) = Real.exp (-(π / 2) * |y|) *
        Real.exp (-(π / 2) * |y|) * Real.exp (-(π / 2) * |y|) * Real.exp (-(π / 2) * |y|) *
          Real.exp (-(π / 2) * |y|) * Real.exp ((π / 2) * |y|) := by
      simp only [← Real.exp_add]
      congr 1
      ring
    simp only [norm_mul]
    grw [hAy y, hBy y, hCy y, hDy y, hEy y, hFy']
    simp only [Real.rpow_add hy, hexp]
    exact le_of_eq (by ring)

/-- Joint integrability on `ℝ × ℝ` of the kernel whose two iterated integrals are compared in the
proof of Barnes's second lemma. -/
private theorem integrable_barnesSecondKernel {a b c d e p : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (he : 0 < e.re)
    (hp : 0 < p.re) :
    Integrable (Function.uncurry fun y t : ℝ ↦
      Gamma (b + y * I) * Gamma (d - y * I) * Gamma (e - y * I) *
        (Gamma (r + y * I + t * I) * Gamma (p + t * I) * Gamma (a - t * I) *
          Gamma (c - t * I))) := by
  have hadd {w : ℂ} (hw : 0 < w.re) : Continuous fun y : ℝ ↦ Gamma (w + y * I) :=
    continuous_Gamma_add_mul_I (Real.ne_neg_natCast_of_pos hw)
  have hsub {w : ℂ} (hw : 0 < w.re) : Continuous fun y : ℝ ↦ Gamma (w - y * I) :=
    continuous_Gamma_sub_mul_I (Real.ne_neg_natCast_of_pos hw)
  have hpair {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
      Integrable fun y : ℝ ↦ Gamma (u + y * I) * Gamma (v - y * I) :=
    integrable_Gamma_add_mul_Gamma_sub (Real.ne_neg_natCast_of_pos hu)
      (Real.ne_neg_natCast_of_pos hv)
  -- The three remaining factors are bounded, which leaves a product of functions of `y` and `t`.
  refine (((hpair hb hd).norm.mul_prod (hpair hp ha).norm).const_mul
    (Real.Gamma e.re * Real.Gamma r * Real.Gamma c.re)).mono' ?_ (Eventually.of_forall ?_)
  · have hsum : Continuous fun z : ℝ × ℝ ↦ Gamma (r + z.1 * I + z.2 * I) :=
      ((hadd (w := r) (by simpa using hr)).comp
        (continuous_fst.add continuous_snd)).congr fun z ↦ by simp [add_mul, add_assoc]
    exact ((((hadd hb).mul (hsub hd)).mul (hsub he)).comp continuous_fst |>.mul
      (((hsum.mul ((hadd hp).comp continuous_snd)).mul ((hsub ha).comp continuous_snd)).mul
        ((hsub hc).comp continuous_snd))).aestronglyMeasurable
  · rintro ⟨y, t⟩
    have he' : ‖Gamma (e - y * I)‖ ≤ Real.Gamma e.re := by
      simpa using norm_Gamma_le_Gamma_re (s := e - y * I) (by simpa using he)
    have hr' : ‖Gamma (r + y * I + t * I)‖ ≤ Real.Gamma r := by
      simpa using norm_Gamma_le_Gamma_re (s := r + y * I + t * I) (by simpa using hr)
    have hc' : ‖Gamma (c - t * I)‖ ≤ Real.Gamma c.re := by
      simpa using norm_Gamma_le_Gamma_re (s := c - t * I) (by simpa using hc)
    simp only [Function.uncurry_apply_pair, norm_mul]
    grw [he', hr', hc']
    exact le_of_eq (by ring)

/-- Barnes's first lemma for one of the two iterated integrals of the kernel: the factor
`Γ(b + d + e + w)` cancels the denominator, and `p` stands for the factors that do not depend on
the variable of integration. -/
private theorem integral_barnesSecondKernel {b d e w : ℂ} (hb : 0 < b.re) (hd : 0 < d.re)
    (he : 0 < e.re) (hw : 0 < w.re) (p : ℂ) :
    (2 * π : ℂ)⁻¹ * ∫ y : ℝ, Gamma (b + y * I) * Gamma (w + y * I) * Gamma (d - y * I) *
        Gamma (e - y * I) * (Gamma (b + d + e + w) * p) =
      Gamma (b + d) * Gamma (b + e) * (Gamma (d + w) * Gamma (e + w) * p) := by
  have hΓ : Gamma (b + d + e + w) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [integral_mul_const, ← mul_assoc, integral_Gamma_mul_Gamma_mul_Gamma_mul_Gamma hb hw hd he,
    show b + w + d + e = b + d + e + w by ring, add_comm w d, add_comm w e]
  field_simp

/-- Barnes's second lemma on the imaginary axis. -/
private theorem barnesSecond_imaginary_axis {a b c d e : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 < c.re) (hd : 0 < d.re) (he : 0 < e.re) :
    (2 * π : ℂ)⁻¹ * ∫ y : ℝ, Gamma (a + y * I) * Gamma (b + y * I) * Gamma (c + y * I) *
        Gamma (d - y * I) * Gamma (e - y * I) / Gamma (a + b + c + d + e + y * I) =
      Gamma (a + d) * Gamma (a + e) * Gamma (b + d) * Gamma (b + e) * Gamma (c + d) *
        Gamma (c + e) /
          (Gamma (a + b + d + e) * Gamma (a + c + d + e) * Gamma (b + c + d + e)) := by
  obtain ⟨r, hr, hrac⟩ := exists_between (lt_min ha hc)
  obtain ⟨hra, hrc⟩ := lt_min_iff.1 hrac
  -- `K y t` is the kernel; its `t`-integral is the integrand of the second lemma up to a constant.
  let K : ℝ → ℝ → ℂ := fun y t ↦
    Gamma (b + y * I) * Gamma (d - y * I) * Gamma (e - y * I) *
      (Gamma (y * I + (r + t * I)) * Gamma (b + d + e + (r + t * I)) * Gamma (a - (r + t * I)) *
        Gamma (c - (r + t * I)))
  have hK : Integrable (Function.uncurry K) := by
    refine (integrable_barnesSecondKernel (a := a - r) (c := c - r) (p := b + d + e + r) hr
      (by simpa) hb (by simpa) hd he (by simp; linarith)).congr (Eventually.of_forall fun z ↦ ?_)
    simp only [Function.uncurry_def, K, ← add_assoc, sub_add_eq_sub_sub, add_comm (r : ℂ) (z.1 * I)]
  have h_t (y : ℝ) : (2 * π : ℂ)⁻¹ * ∫ t : ℝ, K y t =
      Gamma (a + b + d + e) * Gamma (b + c + d + e) *
        (Gamma (a + y * I) * Gamma (b + y * I) * Gamma (c + y * I) * Gamma (d - y * I) *
          Gamma (e - y * I) / Gamma (a + b + c + d + e + y * I)) := by
    rw [integral_const_mul, mul_left_comm,
      integral_Gamma_add_mul_Gamma_add_mul_Gamma_sub_mul_Gamma_sub (by simpa)
        (by simp; linarith) hra hrc,
      show y * I + (b + d + e) + a + c = a + b + c + d + e + y * I by ring,
      show b + d + e + a = a + b + d + e by ring, show b + d + e + c = b + c + d + e by ring,
      add_comm _ a, add_comm _ c]
    ring
  have h_y (t : ℝ) : (2 * π : ℂ)⁻¹ * ∫ y : ℝ, K y t =
      Gamma (b + d) * Gamma (b + e) *
        (Gamma (d + (r + t * I)) * Gamma (e + (r + t * I)) * Gamma (a - (r + t * I)) *
          Gamma (c - (r + t * I))) := by
    have h := integral_barnesSecondKernel (w := r + t * I) hb hd he (by simpa)
      (Gamma (a - (r + t * I)) * Gamma (c - (r + t * I)))
    refine (congrArg _ (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))).trans
      (h.trans (by ring))
    simp only [K, add_comm (y * I : ℂ) (r + t * I)]
    ring
  have hlast := integral_Gamma_add_mul_Gamma_add_mul_Gamma_sub_mul_Gamma_sub (a := d) (b := e)
    (c := a) (d := c) (σ := r) (by linarith) (by linarith) hra hrc
  have hswap : ∫ y : ℝ, (2 * π : ℂ)⁻¹ * ∫ t : ℝ, K y t =
      ∫ t : ℝ, (2 * π : ℂ)⁻¹ * ∫ y : ℝ, K y t := by
    simp only [integral_const_mul, integral_integral_swap hK]
  simp_rw [h_t, h_y, integral_const_mul] at hswap
  have h₁ : Gamma (a + b + d + e) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h₂ : Gamma (b + c + d + e) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h₃ : Gamma (a + c + d + e) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [show d + e + a + c = a + c + d + e by ring, eq_div_iff h₃, add_comm d a, add_comm d c,
    add_comm e a, add_comm e c] at hlast
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero h₁ h₃) h₂)]
  linear_combination (2 * π : ℂ)⁻¹ * Gamma (a + c + d + e) * hswap +
    Gamma (b + d) * Gamma (b + e) * hlast

/-- **Barnes's second lemma** on a vertical line `Re s = σ` separating the poles of
`Γ(a + s) Γ(b + s) Γ(c + s)` from those of `Γ(d - s) Γ(e - s)`: for
`max (-Re a, -Re b, -Re c) < σ < min (Re d, Re e)` and `s = σ + i y`,
`(1 / 2π) ∫ Γ(a + s) Γ(b + s) Γ(c + s) Γ(d - s) Γ(e - s) / Γ(a + b + c + d + e + s) dy =
  Γ(a + d) Γ(a + e) Γ(b + d) Γ(b + e) Γ(c + d) Γ(c + e) /
    (Γ(a + b + d + e) Γ(a + c + d + e) Γ(b + c + d + e))`. -/
theorem integral_Gamma_mul_Gamma_mul_Gamma_mul_Gamma_mul_Gamma_div_Gamma {a b c d e : ℂ} {σ : ℝ}
    (ha : -a.re < σ) (hb : -b.re < σ) (hc : -c.re < σ) (hd : σ < d.re) (he : σ < e.re) :
    (2 * π : ℂ)⁻¹ * ∫ y : ℝ,
        Gamma (a + (σ + y * I)) * Gamma (b + (σ + y * I)) * Gamma (c + (σ + y * I)) *
          Gamma (d - (σ + y * I)) * Gamma (e - (σ + y * I)) /
            Gamma (a + b + c + d + e + (σ + y * I)) =
      Gamma (a + d) * Gamma (a + e) * Gamma (b + d) * Gamma (b + e) * Gamma (c + d) *
        Gamma (c + e) /
          (Gamma (a + b + d + e) * Gamma (a + c + d + e) * Gamma (b + c + d + e)) := by
  have h := barnesSecond_imaginary_axis (a := a + σ) (b := b + σ) (c := c + σ) (d := d - σ)
    (e := e - σ) (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    (by simp; linarith)
  have hsum : a + σ + (b + σ) + (c + σ) + (d - σ) + (e - σ) = a + b + c + d + e + σ := by ring
  have hsum₂ (u v : ℂ) : u + σ + (v + σ) + (d - σ) + (e - σ) = u + v + d + e := by ring
  simp only [hsum, hsum₂, add_add_sub_cancel] at h
  simpa only [← add_assoc, sub_add_eq_sub_sub] using h

end Complex
