/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Bound
import Mathlib.Analysis.BoundedVariation
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Fourier.JordanTest
import TauCeti.Analysis.Fourier.RiemannLebesgue
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Kernel
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.LeadingForm
import TauCeti.Analysis.SpecialFunctions.Bessel.HankelTransform.Parseval
import TauCeti.Analysis.SpecialFunctions.Bessel.LommelIntegral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Pointwise inversion of the Hankel transform

For complex `ν` with `Re ν ≥ −1/2` and `r^{1/2} f` integrable on `(0, ∞)`, the Hankel transform
`H_ν f(k) = ∫₀^∞ f(r) J_ν(k r) r dr` is inverted at every `r₀ > 0` near which `f` has bounded
variation: the truncated integrals `∫₀ᴷ H_ν f(k) J_ν(k r₀) k dk` tend to the mean
`(f(r₀⁻) + f(r₀⁺)) / 2` of the one-sided limits as `K → ∞`. Neither continuity at `r₀` nor
integrability of `H_ν f` is assumed.

By the Parseval relation the truncated integral is `∫₀^∞ f(r) D_K(r) r dr` with the kernel
`D_K(r) = ∫₀ᴷ k J_ν(rk) J_ν(r₀k) dk`, which Lommel's integral gives in closed form. Replacing
`x^{1/2} J_ν(x)` by `(2/π)^{1/2} cos(x − νπ/2 − π/4)` in the closed form changes
`π (r r₀)^{1/2} D_K(r)` into `sin(K(r − r₀))/(r − r₀) − cos(K(r + r₀) − νπ)/(r + r₀)`. The error of
this replacement is bounded uniformly in `K` and `r` and tends to `0` for each `r ≠ r₀`, so it
contributes nothing in the limit by dominated convergence. The second term contributes nothing by
the Riemann–Lebesgue lemma, and the first is the Dirichlet kernel, for which Jordan's theorem gives
the mean of the one-sided limits.

## Main result

* `TauCeti.tendsto_integral_hankelTransform_mul_besselJ`: Hankel inversion at a point of bounded
  variation.

## References

* I. N. Sneddon, *The Use of Integral Transforms*, McGraw-Hill, 1972, §5-3, Theorem 1, p. 309.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, (5.14.11),
  p. 130, for real `ν > −1/2`.
* S. K. Upadhyay and J. S. Maurya, *The Bessel Wavelet Transform*, Springer Nature Singapore, 2025,
  Theorem 1.21, p. 24, for the symmetric kernel and real `ν ≥ −1/2`.
* B. Braams, `lean-SFIT`, files `SFIT/Hankel/DirichletKernel.lean`,
  `SFIT/Hankel/DirichletKernelLocal.lean` and `SFIT/Hankel/Inversion.lean`,
  <https://github.com/bjbraams/lean-SFIT>: an earlier formalization for real `ν`. The closed form of
  the kernel and its leading form are used as there; the treatment of the error is different.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped FourierTransform Real Topology

namespace TauCeti

/-! ### Two pairs of functions with the same leading behaviour -/

/-- The combination `x v(x) u(y) − y u(x) v(y)` of a pair of functions `(u, v)`. For
`u = x^{1/2} J_ν` and `v = x^{1/2} J_{ν+1}` it is Lommel's form of `(x² − y²)` times the truncated
inversion kernel. -/
private def lommelForm (u v : ℝ → ℂ) (x y : ℝ) : ℂ :=
  x * v x * u y - y * u x * v y

private theorem lommelForm_def (u v : ℝ → ℂ) (x y : ℝ) :
    lommelForm u v x y = x * v x * u y - y * u x * v y := rfl

private theorem lommelForm_self (u v : ℝ → ℂ) (x : ℝ) : lommelForm u v x x = 0 := by
  rw [lommelForm_def]
  ring

/-- The estimate for the difference of two corresponding products in the Lommel forms. -/
private theorem norm_mul_sub_mul_le_of_le {A D : ℝ} {a b a' b' : ℂ} {x y : ℝ} (hb : ‖b‖ ≤ A)
    (ha' : ‖a'‖ ≤ A) (ha : ‖a - a'‖ ≤ D / x) (hb' : ‖b - b'‖ ≤ D / y) :
    ‖a * b - a' * b'‖ ≤ A * D * (1 / x + 1 / y) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hb
  calc ‖a * b - a' * b'‖ = ‖(a - a') * b + a' * (b - b')‖ := by ring_nf
    _ ≤ D / x * A + A * (D / y) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
        · exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
        · exact mul_le_mul ha' hb' (norm_nonneg _) hA
    _ = A * D * (1 / x + 1 / y) := by ring

/-- If two bounded pairs differ by `O(1/t)`, their Lommel forms differ by a bounded multiple of
`(x + y)² / (x y)`. -/
private theorem norm_lommelForm_sub_le {u v p q : ℝ → ℂ} {A D : ℝ} (hv : ∀ t, 0 < t → ‖v t‖ ≤ A)
    (hp : ∀ t, 0 < t → ‖p t‖ ≤ A) (hup : ∀ t, 0 < t → ‖u t - p t‖ ≤ D / t)
    (hvq : ∀ t, 0 < t → ‖v t - q t‖ ≤ D / t) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ‖lommelForm u v x y - lommelForm p q x y‖ ≤ A * D * ((x + y) ^ 2 / (x * y)) := by
  have h₁ := norm_mul_sub_mul_le_of_le (hv x hx) (hp y hy) (hup y hy) (hvq x hx)
  have h₂ := norm_mul_sub_mul_le_of_le (hv y hy) (hp x hx) (hup x hx) (hvq y hy)
  calc ‖lommelForm u v x y - lommelForm p q x y‖
      = ‖(x : ℂ) * (u y * v x - p y * q x) - y * (u x * v y - p x * q y)‖ := by
        rw [lommelForm_def, lommelForm_def]
        ring_nf
    _ ≤ x * (A * D * (1 / y + 1 / x)) + y * (A * D * (1 / x + 1 / y)) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)] <;> gcongr
    _ = A * D * ((x + y) ^ 2 / (x * y)) := by
        field_simp
        ring

/-- The derivative in `x` of the difference of the Lommel forms of the two pairs. -/
private theorem hasDerivAt_lommelForm_sub {u v p q : ℝ → ℂ} {a : ℂ} {t : ℝ} (ht : t ≠ 0)
    (hu : HasDerivAt u (a / t * u t - v t) t) (hv : HasDerivAt v (u t - a / t * v t) t)
    (hp : HasDerivAt p (-q t) t) (hq : HasDerivAt q (p t) t) (y : ℝ) :
    HasDerivAt (fun t ↦ lommelForm u v t y - lommelForm p q t y)
      (t * (u t * u y - p t * p y) + y * (v t * v y - q t * q y) + v t * u y - a * (v t * u y) -
        a * (y / t) * (u t * v y) - q t * p y) t := by
  have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := (hasDerivAt_id' (t : ℂ)).comp_ofReal
  have h := (((hid.mul hv).mul_const (u y)).sub
    ((hu.const_mul (y : ℂ)).mul_const (v y))).sub
    (((hid.mul hq).mul_const (p y)).sub
    ((hp.const_mul (y : ℂ)).mul_const (q y)))
  refine h.congr_deriv ?_
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
  field_simp
  ring

/-! ### The kernel `x^{1/2} J_ν(x)` and its leading form -/

/-- The kernel `x^{1/2} J_ν(x)` of the Hankel transform in its symmetric form. -/
private def sqrtBessel (ν : ℂ) (x : ℝ) : ℂ := √x * besselJ ν x

private theorem sqrtBessel_def (ν : ℂ) (x : ℝ) : sqrtBessel ν x = √x * besselJ ν x := rfl

/-- The leading form `(2/π)^{1/2} cos(x − νπ/2 − π/4)` of `x^{1/2} J_ν(x)` at infinity. -/
private def leadingCos (ν : ℂ) (x : ℝ) : ℂ := √(2 / π) * cos (x - ν * π / 2 - π / 4)

private theorem leadingCos_def (ν : ℂ) (x : ℝ) :
    leadingCos ν x = √(2 / π) * cos (x - ν * π / 2 - π / 4) := rfl

private theorem leadingCos_add_one (ν : ℂ) (x : ℝ) :
    leadingCos (ν + 1) x = √(2 / π) * sin (x - ν * π / 2 - π / 4) := by
  rw [leadingCos_def, ← cos_sub_pi_div_two]
  ring_nf

private theorem hasDerivAt_leadingCos (ν : ℂ) (x : ℝ) :
    HasDerivAt (leadingCos ν) (-leadingCos (ν + 1) x) x ∧
      HasDerivAt (leadingCos (ν + 1)) (leadingCos ν x) x := by
  have h : HasDerivAt (fun z : ℂ ↦ z - ν * π / 2 - π / 4) 1 x :=
    ((hasDerivAt_id' (x : ℂ)).sub_const _).sub_const _
  rw [funext (leadingCos_add_one ν), funext (leadingCos_def ν)]
  exact ⟨by simpa using h.ccos.comp_ofReal.const_mul (√(2 / π) : ℂ),
    by simpa using h.csin.comp_ofReal.const_mul (√(2 / π) : ℂ)⟩

private theorem exists_norm_leadingCos_le (ν : ℂ) : ∃ B, ∀ x, ‖leadingCos ν x‖ ≤ B := by
  refine ⟨√(2 / π) * Real.cosh (ν * π / 2).im, fun x ↦ ?_⟩
  have him : ((x : ℂ) - ν * π / 2 - π / 4).im = -(ν * π / 2).im := by
    simp [← ofReal_ofNat, ← ofReal_div]
  have h := norm_cos_le_cosh_im (x - ν * π / 2 - π / 4)
  rw [him, Real.cosh_neg] at h
  rw [leadingCos_def, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr

private theorem hasDerivAt_sqrtBessel (ν : ℂ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (sqrtBessel ν) ((ν + 1 / 2) / x * sqrtBessel ν x - sqrtBessel (ν + 1) x) x ∧
      HasDerivAt (sqrtBessel (ν + 1))
        (sqrtBessel ν x - (ν + 1 / 2) / x * sqrtBessel (ν + 1) x) x := by
  refine ⟨by simpa [← sqrtBessel_def] using hasDerivAt_sqrt_mul_besselJ_const_mul ν 1 hx, ?_⟩
  have h := hasDerivAt_sqrt_mul_besselJ_const_mul' (ν + 1) 1 hx
  rw [show ν + 1 - 1 / 2 = ν + 1 / 2 by ring, add_sub_cancel_right] at h
  simpa only [← sqrtBessel_def, one_mul] using h

/-- Common bounds: the functions `x^{1/2} J_ν(x)` and `x^{1/2} J_{ν+1}(x)` and their leading forms
are bounded on `(0, ∞)` by one constant `A`, and each differs from its leading form by at most
`D / x`. -/
private theorem exists_norm_sqrtBessel_le {ν : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∃ A D : ℝ, (∀ t, 0 < t → ‖sqrtBessel ν t‖ ≤ A) ∧ (∀ t, 0 < t → ‖sqrtBessel (ν + 1) t‖ ≤ A) ∧
      (∀ t, 0 < t → ‖leadingCos ν t‖ ≤ A) ∧ (∀ t, 0 < t → ‖leadingCos (ν + 1) t‖ ≤ A) ∧
      (∀ t, 0 < t → ‖sqrtBessel ν t - leadingCos ν t‖ ≤ D / t) ∧
      ∀ t, 0 < t → ‖sqrtBessel (ν + 1) t - leadingCos (ν + 1) t‖ ≤ D / t := by
  have hν₁ : -1 / 2 ≤ (ν + 1).re := by rw [add_re, one_re]; linarith
  obtain ⟨A₀, hA₀⟩ := exists_sqrt_mul_norm_besselJ_le hν
  obtain ⟨A₁, hA₁⟩ := exists_sqrt_mul_norm_besselJ_le hν₁
  obtain ⟨B₀, hB₀⟩ := exists_norm_leadingCos_le ν
  obtain ⟨B₁, hB₁⟩ := exists_norm_leadingCos_le (ν + 1)
  obtain ⟨D₀, hD₀⟩ := exists_norm_sqrt_mul_besselJ_sub_cos_le (ν := ν) (by linarith)
  obtain ⟨D₁, hD₁⟩ := exists_norm_sqrt_mul_besselJ_sub_cos_le (ν := ν + 1) (by linarith)
  simp only [← sqrtBessel_def, ← leadingCos_def] at hD₀ hD₁
  have hs (μ : ℂ) (x : ℝ) : ‖sqrtBessel μ x‖ = √x * ‖besselJ μ x‖ := by
    rw [sqrtBessel_def, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
  simp only [← hs] at hA₀ hA₁
  refine ⟨max (max A₀ A₁) (max B₀ B₁), max D₀ D₁, fun t ht ↦ (hA₀ t ht).trans (by simp),
    fun t ht ↦ (hA₁ t ht).trans (by simp), fun t _ ↦ (hB₀ t).trans (by simp),
    fun t _ ↦ (hB₁ t).trans (by simp), fun t ht ↦ (hD₀ t ht).trans ?_,
    fun t ht ↦ (hD₁ t ht).trans ?_⟩ <;> gcongr
  exacts [le_max_left _ _, le_max_right _ _]

/-- Near the diagonal the Lommel forms of the kernel and of its leading form differ by
`O(|x − y|)`: the derivatives in `x` have the same leading terms, and both forms vanish at
`x = y`. -/
private theorem exists_norm_lommelForm_sub_le_of_mem_Icc {ν : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∃ M, 0 ≤ M ∧ ∀ x y : ℝ, x ∈ Icc (y / 2) (3 / 2 * y) →
      ‖lommelForm (sqrtBessel ν) (sqrtBessel (ν + 1)) x y -
        lommelForm (leadingCos ν) (leadingCos (ν + 1)) x y‖ ≤ M * |x - y| := by
  obtain ⟨A, D, hu, hv, hp, hq, hup, hvq⟩ := exists_norm_sqrtBessel_le hν
  have hA : 0 ≤ A := (norm_nonneg _).trans (hu 1 one_pos)
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hup 1 one_pos)
  set u := sqrtBessel ν
  set v := sqrtBessel (ν + 1)
  set p := leadingCos ν
  set q := leadingCos (ν + 1)
  set a := ν + 1 / 2
  refine ⟨6 * (A * D) + (2 + 3 * ‖a‖) * A ^ 2, by positivity, fun x y hx ↦ ?_⟩
  -- The interval is empty for `y < 0`.
  rcases (by linarith [hx.1.trans hx.2] : 0 ≤ y).eq_or_lt with rfl | hy
  · obtain rfl : x = 0 := by linarith [hx.1, hx.2]
    simp [lommelForm_self]
  have hpos {t : ℝ} (ht : t ∈ Icc (y / 2) (3 / 2 * y)) : 0 < t := by linarith [ht.1]
  have hbound (t : ℝ) (ht : t ∈ Icc (y / 2) (3 / 2 * y)) :
      ‖t * (u t * u y - p t * p y) + y * (v t * v y - q t * q y) + v t * u y - a * (v t * u y) -
        a * (y / t) * (u t * v y) - q t * p y‖ ≤ 6 * (A * D) + (2 + 3 * ‖a‖) * A ^ 2 := by
    have ht0 := hpos ht
    have hprod {b c : ℂ} (hb : ‖b‖ ≤ A) (hc : ‖c‖ ≤ A) : ‖b * c‖ ≤ A ^ 2 := by
      simpa only [sq] using norm_mul_le_of_le hb hc
    have hyt : y / t ≤ 2 := (div_le_iff₀ ht0).2 (by linarith [ht.1])
    have hty : t / y ≤ 3 / 2 := (div_le_iff₀ hy).2 ht.2
    have hdiff {s : ℝ} {b : ℂ} (hs : 0 ≤ s) (hb : ‖b‖ ≤ A * D * (1 / t + 1 / y)) :
        ‖(s : ℂ) * b‖ ≤ (s / t + s / y) * (A * D) := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs]
      exact (mul_le_mul_of_nonneg_left hb hs).trans_eq (by ring)
    have h₁ := hdiff ht0.le
      (norm_mul_sub_mul_le_of_le (hu y hy) (hp t ht0) (hup t ht0) (hup y hy))
    have h₂ := hdiff hy.le
      (norm_mul_sub_mul_le_of_le (hv y hy) (hq t ht0) (hvq t ht0) (hvq y hy))
    have h₃ := hprod (hv t ht0) (hu y hy)
    have h₄ : ‖a * (v t * u y)‖ ≤ ‖a‖ * A ^ 2 := norm_mul_le_of_le le_rfl h₃
    have h₅ : ‖a * (y / t) * (u t * v y)‖ ≤ ‖a‖ * 2 * A ^ 2 := by
      refine norm_mul_le_of_le (norm_mul_le_of_le le_rfl ?_) (hprod (hu t ht0) (hv y hy))
      rwa [← ofReal_div, norm_real, Real.norm_of_nonneg (by positivity)]
    have hAD : (t / t + t / y + (y / t + y / y)) * (A * D) ≤ 6 * (A * D) := by
      rw [div_self ht0.ne', div_self hy.ne']
      gcongr
      linarith
    refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le
      (norm_add_le_of_le h₁ h₂) h₃) h₄) h₅) (hprod (hq t ht0) (hp y hy))).trans ?_
    linarith
  have hyy : y ∈ Icc (y / 2) (3 / 2 * y) := ⟨by linarith, by linarith⟩
  simpa [lommelForm_self, Real.norm_eq_abs] using
    (convex_Icc (y / 2) (3 / 2 * y)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hasDerivAt_lommelForm_sub (hpos ht).ne' (hasDerivAt_sqrtBessel ν (hpos ht).ne').1
        (hasDerivAt_sqrtBessel ν (hpos ht).ne').2 (hasDerivAt_leadingCos ν t).1
        (hasDerivAt_leadingCos ν t).2 y).hasDerivWithinAt)
      hbound hyy hx

/-- The Lommel forms of the kernel and of its leading form differ by at most a constant times
`|x² − y²| / y` and at most a constant times `(x + y)² / (x y)`. -/
private theorem exists_norm_lommelForm_sqrtBessel_sub_le {ν : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∃ M, ∀ x y : ℝ, 0 < x → 0 < y →
      ‖lommelForm (sqrtBessel ν) (sqrtBessel (ν + 1)) x y -
        lommelForm (leadingCos ν) (leadingCos (ν + 1)) x y‖ ≤
      M * min (|x - y| * (x + y) / y) ((x + y) ^ 2 / (x * y)) := by
  obtain ⟨A, D, hu, hv, hp, hq, hup, hvq⟩ := exists_norm_sqrtBessel_le hν
  obtain ⟨M, hM, hnear⟩ := exists_norm_lommelForm_sub_le_of_mem_Icc hν
  have hA : 0 ≤ A := (norm_nonneg _).trans (hu 1 one_pos)
  have hD : 0 ≤ D := by simpa using (norm_nonneg _).trans (hup 1 one_pos)
  refine ⟨M + 4 * A ^ 2 + A * D, fun x y hx hy ↦ ?_⟩
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ((norm_lommelForm_sub_le hv hp hup hvq hx hy).trans ?_)
  swap
  · gcongr
    exact le_add_of_nonneg_left (by positivity)
  by_cases hxy : x ∈ Icc (y / 2) (3 / 2 * y)
  · calc _ ≤ M * |x - y| := hnear x y hxy
      _ = M * (|x - y| * y / y) := by field_simp
      _ ≤ _ := by gcongr <;> nlinarith [mul_nonneg hA hD]
  · have hfar : y / 2 ≤ |x - y| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hxy
      rcases hxy with h | h
      · exact le_abs.2 (.inr (by linarith))
      · exact le_abs.2 (.inl (by linarith))
    have hform {b c : ℝ → ℂ} (hb : ∀ t, 0 < t → ‖b t‖ ≤ A) (hc : ∀ t, 0 < t → ‖c t‖ ≤ A) :
        ‖lommelForm b c x y‖ ≤ x * A * A + y * A * A := by
      rw [lommelForm_def]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      · gcongr
        exacts [hc x hx, hb y hy]
      · gcongr
        exacts [hb x hx, hc y hy]
    calc _ ≤ (x * A * A + y * A * A) + (x * A * A + y * A * A) :=
          (norm_sub_le _ _).trans (add_le_add (hform hu hv) (hform hp hq))
      _ = 4 * A ^ 2 * (y / 2 * (x + y) / y) := by field_simp; ring
      _ ≤ _ := by gcongr; nlinarith [mul_nonneg hA hD]

/-- The Lommel form of the leading terms. -/
private theorem lommelForm_leadingCos (ν : ℂ) (x y : ℝ) :
    lommelForm (leadingCos ν) (leadingCos (ν + 1)) x y =
      (π : ℂ)⁻¹ * ((x + y) * sin (x - y) - (x - y) * cos (x + y - ν * π)) := by
  have hc : (√(2 / π) : ℂ) * √(2 / π) = 2 * (π : ℂ)⁻¹ := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  have hs : sin ((x : ℂ) - y) =
      sin (x - ν * π / 2 - π / 4) * cos (y - ν * π / 2 - π / 4) -
        cos (x - ν * π / 2 - π / 4) * sin (y - ν * π / 2 - π / 4) := by
    rw [← sin_sub]
    ring_nf
  have hc' : cos ((x : ℂ) + y - ν * π) =
      -(sin (x - ν * π / 2 - π / 4) * cos (y - ν * π / 2 - π / 4) +
        cos (x - ν * π / 2 - π / 4) * sin (y - ν * π / 2 - π / 4)) := by
    rw [← sin_add, ← cos_add_pi_div_two]
    ring_nf
  rw [lommelForm_def, leadingCos_add_one, leadingCos_add_one, leadingCos_def, leadingCos_def, hs,
    hc']
  linear_combination (x * sin (x - ν * π / 2 - π / 4) * cos (y - ν * π / 2 - π / 4) -
    y * cos (x - ν * π / 2 - π / 4) * sin (y - ν * π / 2 - π / 4)) * hc

/-! ### The truncated inversion kernel -/

/-- The truncated inversion kernel `∫₀ᴷ k J_ν(rk) J_ν(r₀k) dk`, for `K ≥ 0`. -/
private def truncatedKernel (ν : ℂ) (r₀ K r : ℝ) : ℂ :=
  ∫ k in Ioc 0 K, (k : ℂ) * besselJ ν (r * k) * besselJ ν (r₀ * k)

private theorem truncatedKernel_def (ν : ℂ) (r₀ K r : ℝ) : truncatedKernel ν r₀ K r =
    ∫ k in Ioc 0 K, (k : ℂ) * besselJ ν (r * k) * besselJ ν (r₀ * k) := rfl

/-- The difference between `(r r₀)^{1/2}` times the truncated inversion kernel and its leading form
`(sin(K(r − r₀))/(r − r₀) − cos(K(r + r₀) − νπ)/(r + r₀)) / π`. -/
private def kernelError (ν : ℂ) (r₀ K r : ℝ) : ℂ :=
  √r * √r₀ * truncatedKernel ν r₀ K r -
    (π : ℂ)⁻¹ * (sin (K * (r - r₀)) / (r - r₀) - cos (K * (r + r₀) - ν * π) / (r + r₀))

private theorem kernelError_def (ν : ℂ) (r₀ K r : ℝ) : kernelError ν r₀ K r =
    √r * √r₀ * truncatedKernel ν r₀ K r -
      (π : ℂ)⁻¹ * (sin (K * (r - r₀)) / (r - r₀) - cos (K * (r + r₀) - ν * π) / (r + r₀)) := rfl

/-- Lommel's integral: the error of the leading form is the difference of two Lommel forms, over
`K (r² − r₀²)`. -/
private theorem kernelError_eq {ν : ℂ} (hν : -1 < ν.re) {r₀ K r : ℝ} (hK : 0 < K)
    (hd : r - r₀ ≠ 0) (hs : r + r₀ ≠ 0) :
    kernelError ν r₀ K r =
      (lommelForm (sqrtBessel ν) (sqrtBessel (ν + 1)) (K * r) (K * r₀) -
        lommelForm (leadingCos ν) (leadingCos (ν + 1)) (K * r) (K * r₀)) /
        (K * ((r - r₀) * (r + r₀)) : ℝ) := by
  have h := sq_sub_sq_mul_integral_mul_besselJ_mul_besselJ (.inl hν) (r : ℂ) r₀ K
  rw [intervalIntegral.integral_of_le hK.le, ← truncatedKernel_def] at h
  have hKs : (√K : ℂ) * √K = K := by rw [← ofReal_mul, Real.mul_self_sqrt hK.le]
  have hform : lommelForm (sqrtBessel ν) (sqrtBessel (ν + 1)) (K * r) (K * r₀) =
      K * ((r : ℂ) ^ 2 - (r₀ : ℂ) ^ 2) * (√r * √r₀ * truncatedKernel ν r₀ K r) := by
    simp only [lommelForm_def, sqrtBessel_def, Real.sqrt_mul hK.le, ofReal_mul,
      mul_comm (K : ℂ)] at h ⊢
    linear_combination -(K : ℂ) * √r * √r₀ * h + K * √r * √r₀ *
      (r * besselJ (ν + 1) (r * K) * besselJ ν (r₀ * K) -
        r₀ * besselJ ν (r * K) * besselJ (ν + 1) (r₀ * K)) * hKs
  have hKc : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK.ne'
  have hd' : (r : ℂ) - r₀ ≠ 0 := by exact_mod_cast hd
  have hs' : (r : ℂ) + r₀ ≠ 0 := by exact_mod_cast hs
  rw [kernelError_def, hform, lommelForm_leadingCos]
  push_cast
  rw [← mul_sub, ← mul_add]
  field_simp
  ring

/-- The error of the leading form of the truncated kernel is bounded uniformly in `K` and `r`, and
is `O(1/K)` for each `r ≠ r₀`. -/
private theorem exists_norm_kernelError_le {ν : ℂ} (hν : -1 / 2 ≤ ν.re) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ M, ∀ K r : ℝ, 0 < K → 0 < r → r ≠ r₀ →
      ‖kernelError ν r₀ K r‖ ≤ M ∧
        ‖kernelError ν r₀ K r‖ ≤ M * ((r + r₀) / (r * |r - r₀|)) / K := by
  obtain ⟨M, hM⟩ := exists_norm_lommelForm_sqrtBessel_sub_le hν
  refine ⟨M / r₀, fun K r hK hr hrr ↦ ?_⟩
  have hd := sub_ne_zero.2 hrr
  have hnorm : ‖((K * ((r - r₀) * (r + r₀)) : ℝ) : ℂ)‖ = K * (|r - r₀| * (r + r₀)) := by
    rw [norm_real, norm_mul, norm_mul, Real.norm_eq_abs (r - r₀), Real.norm_of_nonneg hK.le,
      Real.norm_of_nonneg (by positivity)]
  have h := hM (K * r) (K * r₀) (mul_pos hK hr) (mul_pos hK hr₀)
  have hM₀ : 0 ≤ M := by
    have hmin : 0 < min (|K * r - K * r₀| * (K * r + K * r₀) / (K * r₀))
        ((K * r + K * r₀) ^ 2 / (K * r * (K * r₀))) := by
      rw [← mul_sub, abs_mul]
      exact lt_min (by positivity) (by positivity)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) hmin
  rw [mul_min_of_nonneg _ _ hM₀, le_min_iff] at h
  rw [kernelError_eq (by linarith) hK hd (by positivity), norm_div, hnorm,
    div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩
  · rw [← mul_sub, abs_mul, abs_of_pos hK]
    field_simp
  · field_simp

/-! ### The three contributions to the limit -/

/-- The contribution of the Dirichlet kernel `sin(K(r − r₀)) / (r − r₀)` to the inversion limit. -/
private theorem tendsto_integral_mul_sin_div {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hbv : ∃ δ > 0, BoundedVariationOn g (Icc (r₀ - δ) (r₀ + δ))) {gm gp : ℂ}
    (hm : Tendsto g (𝓝[<] r₀) (𝓝 gm)) (hp : Tendsto g (𝓝[>] r₀) (𝓝 gp)) :
    Tendsto (fun K : ℝ ↦ ∫ r in Ioi (0 : ℝ), g r * (sin (K * (r - r₀)) / (r - r₀))) atTop
      (𝓝 (π * ((gm + gp) / 2))) := by
  obtain ⟨δ, hδ, hbv⟩ := hbv
  -- A window around `r₀` inside `(0, ∞)`.
  obtain ⟨η, hη, hηδ, hηr⟩ : ∃ η > 0, η ≤ δ ∧ η < r₀ :=
    ⟨min δ (r₀ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  have heq : EqOn ((Ioi 0).indicator g) g (Ioi 0) := eqOn_indicator
  have hev : (Ioi 0).indicator g =ᶠ[𝓝 r₀] g := heq.eventuallyEq_of_mem (Ioi_mem_nhds hr₀)
  have hbv' : BoundedVariationOn ((Ioi 0).indicator g) (Icc (r₀ - η) (r₀ + η)) := by
    rw [BoundedVariationOn, eVariationOn.eq_of_eqOn (heq.mono fun r hr ↦ by
      rw [mem_Ioi]; linarith [hr.1])]
    exact hbv.mono (Icc_subset_Icc (by linarith) (by linarith))
  have h := (hg.integrable_indicator measurableSet_Ioi
    ).tendsto_integral_sin_mul_sub_div_smul_of_boundedVariationOn hη hbv'
  rw [leftLim_eq_of_tendsto (hm.congr' (hev.symm.filter_mono nhdsWithin_le_nhds)),
    rightLim_eq_of_tendsto (hp.congr' (hev.symm.filter_mono nhdsWithin_le_nhds)), real_smul] at h
  have hlim : ((π / 2 : ℝ) : ℂ) * (gm + gp) = π * ((gm + gp) / 2) := by
    push_cast
    ring
  rw [hlim] at h
  refine h.congr fun K ↦ ?_
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  simp only [indicator_apply, real_smul]
  split_ifs
  · push_cast
    rw [mul_comm]
  · rw [mul_zero]

/-- The contribution of the second leading term `cos(K(r + r₀) − c) / (r + r₀)` tends to `0`, and
its integrals converge absolutely. -/
private theorem tendsto_integral_mul_cos_div {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (c : ℂ) :
    (∀ K : ℝ, IntegrableOn (fun r : ℝ ↦ g r * (cos (K * (r + r₀) - c) / (r + r₀))) (Ioi 0)) ∧
      Tendsto (fun K : ℝ ↦ ∫ r in Ioi (0 : ℝ), g r * (cos (K * (r + r₀) - c) / (r + r₀))) atTop
        (𝓝 0) := by
  have hint : IntegrableOn (fun r : ℝ ↦ ((r : ℂ) + r₀)⁻¹ * g r) (Ioi 0) := by
    refine Integrable.bdd_mul (c := r₀⁻¹) hg
      (by fun_prop : Measurable fun r : ℝ ↦ ((r : ℂ) + r₀)⁻¹).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_)
    rw [← ofReal_add, norm_inv, norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    linarith
  refine ⟨fun K ↦ ?_, ?_⟩
  · have hcos (r : ℝ) : ‖cos (K * (r + r₀) - c)‖ ≤ Real.cosh c.im := by
      have him : ((K : ℂ) * (r + r₀) - c).im = -c.im := by simp [← ofReal_add, ← ofReal_mul]
      simpa only [him, Real.cosh_neg] using norm_cos_le_cosh_im (K * (r + r₀) - c)
    refine (Integrable.bdd_mul hint (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall hcos)).congr (.of_forall fun r ↦ ?_)
    dsimp only
    ring
  have hphase : IsBoundedUnder (· ≤ ·) atTop fun K : ℝ ↦ |((K : ℂ) * r₀ - c).im| :=
    isBoundedUnder_of ⟨|c.im|, fun K ↦ by simp [← ofReal_mul]⟩
  refine ((hint.integrable_indicator measurableSet_Ioi
    ).tendsto_integral_cos_mul_add_smul_atTop hphase).congr fun K ↦ ?_
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  dsimp only
  rw [show (K : ℂ) * r + (K * r₀ - c) = K * (r + r₀) - c by ring]
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul]
    ring
  · rw [indicator_of_notMem hr, indicator_of_notMem hr, smul_zero]

/-- The function `k ↦ J_ν(k r₀)` cut off at `K`, whose Hankel transform is the truncated kernel. -/
private def cutBessel (ν : ℂ) (r₀ K : ℝ) : ℝ → ℂ :=
  (Ioc 0 K).indicator fun k ↦ besselJ ν (k * r₀)

private theorem cutBessel_def (ν : ℂ) (r₀ K : ℝ) :
    cutBessel ν r₀ K = (Ioc 0 K).indicator fun k : ℝ ↦ besselJ ν (k * r₀) := rfl

private theorem integrableOn_sqrt_mul_cutBessel {ν : ℂ} (hν : -3 / 2 < ν.re) (r₀ K : ℝ) :
    IntegrableOn (fun k ↦ (√k : ℂ) * cutBessel ν r₀ K k) (Ioi 0) := by
  -- For `k > 0` the function is `k^(ν + 1/2)` times an entire function of `k`.
  have h : IntegrableOn (fun k : ℝ ↦ (√k : ℂ) * besselJ ν (k * r₀)) (Ioc 0 K) := by
    have hc : Continuous fun k : ℝ ↦ (r₀ : ℂ) ^ ν * besselJEntire ν (((k : ℂ) * r₀) ^ 2) :=
      continuous_const.mul ((differentiable_besselJEntire ν).continuous.comp (by fun_prop))
    refine ((intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := K) (r := ν + 1 / 2)
      (by norm_num; linarith)).mul_continuousOn hc.continuousOn).1.congr_fun
      (fun k hk ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [besselJ_eq_cpow_mul_besselJEntire, ofReal_sqrt_eq_cpow hk.1.le, ofReal_mul_cpow hk.1.le,
      cpow_add _ _ (ofReal_ne_zero.2 hk.1.ne')]
    ring
  refine ((h.integrable_indicator measurableSet_Ioc).integrableOn (s := Ioi 0)).congr
    (.of_forall fun k ↦ ?_)
  simp only [cutBessel_def, indicator_mul_right]

private theorem hankelTransform_cutBessel (ν : ℂ) (r₀ K : ℝ) :
    hankelTransform ν (cutBessel ν r₀ K) = truncatedKernel ν r₀ K := by
  funext r
  rw [hankelTransform_def, truncatedKernel_def,
    ← inter_eq_right.2 (Ioc_subset_Ioi_self : Ioc 0 K ⊆ Ioi 0),
    ← setIntegral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  simp only [cutBessel_def, indicator_apply]
  split_ifs
  · rw [mul_comm (r₀ : ℂ) k]
    ring
  · simp

/-- The truncated inversion integral is the integral of `f` against the truncated kernel, by the
Parseval relation. -/
private theorem integral_hankelTransform_mul_besselJ_eq {ν : ℂ} (hν : -1 / 2 ≤ ν.re) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0)) (r₀ K : ℝ) :
    ∫ k in Ioc 0 K, hankelTransform ν f k * besselJ ν (k * r₀) * k =
      ∫ r in Ioi (0 : ℝ), f r * truncatedKernel ν r₀ K r * r := by
  rw [← hankelTransform_cutBessel ν r₀ K,
    integral_mul_hankelTransform_eq_integral_hankelTransform_mul hν hf
      (integrableOn_sqrt_mul_cutBessel (by linarith) r₀ K),
    ← inter_eq_right.2 (Ioc_subset_Ioi_self : Ioc 0 K ⊆ Ioi 0),
    ← setIntegral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  simp only [cutBessel_def, indicator_apply]
  split_ifs <;> simp

/-- The contribution of the error of the leading form of the kernel tends to `0`, by dominated
convergence, and its integrals converge absolutely. -/
private theorem tendsto_integral_mul_kernelError {ν : ℂ} (hν : -1 / 2 ≤ ν.re) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Ioi 0)) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (∀ᶠ K in atTop, IntegrableOn (fun r ↦ g r * kernelError ν r₀ K r) (Ioi 0)) ∧
      Tendsto (fun K ↦ ∫ r in Ioi (0 : ℝ), g r * kernelError ν r₀ K r) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_norm_kernelError_le hν hr₀
  have hne : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), 0 < r ∧ r ≠ r₀ :=
    (ae_restrict_mem measurableSet_Ioi).and
      (ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton r₀)))
  have hmeas (K : ℝ) :
      AEStronglyMeasurable (kernelError ν r₀ K) (volume.restrict (Ioi 0)) := by
    have hT : ContinuousOn (truncatedKernel ν r₀ K) (Ioi 0) :=
      hankelTransform_cutBessel ν r₀ K ▸
        continuousOn_hankelTransform hν (integrableOn_sqrt_mul_cutBessel (by linarith) r₀ K)
    rw [funext (kernelError_def ν r₀ K)]
    exact ((Measurable.aestronglyMeasurable (by fun_prop)).mul
      (hT.aestronglyMeasurable measurableSet_Ioi)).sub
        (Measurable.aestronglyMeasurable (by fun_prop))
  have hbound {K : ℝ} (hK : 0 < K) :
      ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ‖kernelError ν r₀ K r‖ ≤ M := by
    filter_upwards [hne] with r hr
    exact (hM K r hK hr.1 hr.2).1
  refine ⟨(eventually_gt_atTop 0).mono fun K hK ↦ hg.mul_bdd (hmeas K) (hbound hK), ?_⟩
  rw [← integral_zero ℝ ℂ (μ := volume.restrict (Ioi 0))]
  refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ ‖g r‖ * M) ?_ ?_
    (hg.norm.mul_const M) ?_
  · exact .of_forall fun K ↦ hg.aestronglyMeasurable.mul (hmeas K)
  · filter_upwards [eventually_gt_atTop 0] with K hK
    filter_upwards [hbound hK] with r hr
    exact norm_mul_le_of_le le_rfl hr
  · filter_upwards [hne] with r hr
    rw [← mul_zero (g r)]
    refine Tendsto.const_mul _ (squeeze_zero_norm'
      (a := fun K ↦ M * ((r + r₀) / (r * |r - r₀|)) / K) ?_
      (tendsto_const_nhds.div_atTop tendsto_id))
    filter_upwards [eventually_gt_atTop 0] with K hK
    exact (hM K r hK hr.1 hr.2).2

/-- The truncated inversion integral for large `K`, split into the contributions of the error,
of the Dirichlet kernel and of the second leading term. -/
private theorem integral_hankelTransform_mul_besselJ_eq_add {ν : ℂ} (hν : -1 / 2 ≤ ν.re)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0)) {r₀ : ℝ}
    (hr₀ : 0 < r₀) : ∀ᶠ K : ℝ in atTop,
    ∫ k in (0 : ℝ)..K, hankelTransform ν f k * besselJ ν (k * r₀) * k =
      (√r₀ : ℂ)⁻¹ * ((∫ r in Ioi (0 : ℝ), √r * f r * kernelError ν r₀ K r) +
        (π : ℂ)⁻¹ * ((∫ r in Ioi (0 : ℝ), √r * f r * (sin (K * (r - r₀)) / (r - r₀))) -
          ∫ r in Ioi (0 : ℝ), √r * f r * (cos (K * (r + r₀) - ν * π) / (r + r₀)))) := by
  filter_upwards [eventually_ge_atTop 0, (tendsto_integral_mul_kernelError hν hf hr₀).1]
    with K hK herr
  have hsin : IntegrableOn (fun r : ℝ ↦ √r * f r * (sin (K * (r - r₀)) / (r - r₀))) (Ioi 0) :=
    hf.mul_bdd (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun r ↦ show _ ≤ |K| by
        rw [← ofReal_sub, ← ofReal_mul, ← ofReal_sin, ← ofReal_div, norm_real, Real.norm_eq_abs,
          abs_div]
        refine div_le_of_le_mul₀ (abs_nonneg _) (abs_nonneg _) ?_
        rw [← abs_mul]
        exact Real.abs_sin_le_abs)
  have hcos := (tendsto_integral_mul_cos_div hf hr₀ (ν * π)).1 K
  have hsub : IntegrableOn (fun r : ℝ ↦ √r * f r * (sin (K * (r - r₀)) / (r - r₀)) -
      √r * f r * (cos (K * (r + r₀) - ν * π) / (r + r₀))) (Ioi 0) := hsin.sub hcos
  rw [intervalIntegral.integral_of_le hK, integral_hankelTransform_mul_besselJ_eq hν hf,
    ← integral_sub hsin hcos, ← integral_const_mul, ← integral_add herr (hsub.const_mul _),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hrs : (√r : ℂ) * √r = r := by rw [← ofReal_mul, Real.mul_self_sqrt hr.le]
  have hs₀ : (√r₀ : ℂ)⁻¹ * √r₀ = 1 :=
    inv_mul_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_pos.2 hr₀).ne')
  rw [kernelError_def]
  linear_combination -(f r * truncatedKernel ν r₀ K r) * hrs -
    f r * truncatedKernel ν r₀ K r * √r * √r * hs₀

/-! ### The inversion theorem -/

/-- **Hankel inversion at a point of bounded variation.** Let `ν` be complex with `Re ν ≥ −1/2`,
let `r^{1/2} f` be integrable on `(0, ∞)`, let `r₀ > 0`, and let `f` have bounded variation on
`[r₀ − δ, r₀ + δ]` for some `δ > 0`, with left and right limits `fm` and `fp` at `r₀`. Then the
truncated inversion integrals `∫₀ᴷ H_ν f(k) J_ν(k r₀) k dk` tend to `(fm + fp) / 2` as `K → ∞`.
The value `f r₀` does not matter, and no integrability of `H_ν f` is assumed. -/
theorem tendsto_integral_hankelTransform_mul_besselJ {ν : ℂ} (hν : -1 / 2 ≤ ν.re) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ (√r : ℂ) * f r) (Ioi 0)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbv : ∃ δ > 0, BoundedVariationOn f (Icc (r₀ - δ) (r₀ + δ))) {fm fp : ℂ}
    (hm : Tendsto f (𝓝[<] r₀) (𝓝 fm)) (hp : Tendsto f (𝓝[>] r₀) (𝓝 fp)) :
    Tendsto (fun K : ℝ ↦ ∫ k in (0 : ℝ)..K, hankelTransform ν f k * besselJ ν (k * r₀) * k)
      atTop (𝓝 ((fm + fp) / 2)) := by
  obtain ⟨δ, hδ, hbv⟩ := hbv
  have hgbv : BoundedVariationOn (fun r ↦ (√r : ℂ) * f r) (Icc (r₀ - δ) (r₀ + δ)) := by
    have hs : BoundedVariationOn Real.sqrt (Icc (r₀ - δ) (r₀ + δ)) :=
      (Real.sqrt_monotone.monotoneOn _).boundedVariationOn fun x hx ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg x)]
        exact Real.sqrt_le_sqrt hx.2
    simpa only [real_smul] using BoundedVariationOn.fun_smul hs hbv
  have hsqrt : ContinuousAt (fun r : ℝ ↦ (√r : ℂ)) r₀ := by fun_prop
  have hsin := tendsto_integral_mul_sin_div hf hr₀ ⟨δ, hδ, hgbv⟩
    ((hsqrt.tendsto.mono_left nhdsWithin_le_nhds).mul hm)
    ((hsqrt.tendsto.mono_left nhdsWithin_le_nhds).mul hp)
  have hcos := (tendsto_integral_mul_cos_div hf hr₀ (ν * π)).2
  have herr := (tendsto_integral_mul_kernelError hν hf hr₀).2
  have hs₀ : (√r₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hr₀).ne'
  have hlim : (√r₀ : ℂ)⁻¹ * (0 + (π : ℂ)⁻¹ * (π * ((√r₀ * fm + √r₀ * fp) / 2) - 0)) =
      (fm + fp) / 2 := by
    field_simp
    ring
  rw [← hlim]
  refine ((herr.add ((hsin.sub hcos).const_mul _)).const_mul _).congr'
    ((integral_hankelTransform_mul_besselJ_eq_add hν hf hr₀).mono fun K hK ↦ hK.symm)

end TauCeti
