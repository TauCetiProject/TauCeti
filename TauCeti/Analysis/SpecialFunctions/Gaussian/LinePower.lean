/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Integral.ComplexRate
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Gaussians times principal powers along a line in the complex plane

Along a line `w = u + t v`, `t : ℝ`, that misses the origin, the product of a decaying Gaussian in
`t` and a principal power `w ^ p` is integrable. The case of interest is the vertical line
`w = c + i y`, where `e^{w²/2}` decays like `e^{−y²/2}`. For `c > 0` and `0 < Re s`,

`Γ(s) ∫_ℝ e^{−z w + w²/2} w^{−s} dy = √(2π) ∫₀^∞ t^{s−1} e^{−(z + t)²/2} dt`,

by Euler's integral for `Γ(s) w^{−s}` and Fubini's theorem. For every power `p` the integrals over
the line satisfy a three-term recurrence in `p`, by integration by parts. These are the integrals in
the contour representations of the parabolic cylinder functions.

## Main results

* `TauCeti.integrable_cexp_quadratic_mul_cpow`: a Gaussian times a principal power along a line
  that misses the origin is integrable.
* `TauCeti.integrable_cexp_neg_mul_add_sq_div_two_mul_cpow` and
  `TauCeti.integrable_cexp_mul_sub_sq_div_two_mul_cpow`: the kernels `e^{−z w + w²/2} w^p` on the
  vertical line `Re w = c` and `e^{z w − w²/2} w^p` on the horizontal line `Im w = c`, for `c ≠ 0`.
* `TauCeti.Gamma_mul_integral_cexp_neg_mul_add_sq_div_two_mul_cpow_neg`: the integral over the
  vertical line as a Laplace integral.
* `TauCeti.integral_cexp_neg_mul_add_sq_div_two_mul_cpow_add_one`: the recurrence in the power.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real

namespace TauCeti

/-! ### Integrability -/

/-- A principal power along a line that misses the origin grows more slowly than any Gaussian:
`‖(u + t v) ^ p‖ ≤ C e^{κ t²}` for every `κ > 0`. -/
theorem exists_norm_add_ofReal_mul_cpow_le {u v : ℂ} (huv : ∀ t : ℝ, u + t * v ≠ 0) (p : ℂ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, ‖(u + t * v) ^ p‖ ≤ C * Real.exp (κ * t ^ 2) := by
  rcases eq_or_ne v 0 with rfl | hv
  · refine ⟨‖u ^ p‖, norm_nonneg _, fun t => ?_⟩
    simpa using le_mul_of_one_le_right (norm_nonneg (u ^ p))
      (Real.one_le_exp (by positivity : 0 ≤ κ * t ^ 2))
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- The line stays at a positive distance from the origin.
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, ∀ t : ℝ, ‖u + t₀ * v‖ ≤ ‖u + t * v‖ := by
    refine Continuous.exists_forall_le (by fun_prop) ?_
    refine tendsto_atTop_mono (f := fun t : ℝ => ‖t‖ * ‖v‖ + -‖u‖) (fun t => ?_)
      (tendsto_atTop_add_const_right _ _
        ((tendsto_norm_cocompact_atTop (E := ℝ)).atTop_mul_const hv'))
    have h := norm_sub_le (u + t * v) u
    rw [add_sub_cancel_left, norm_mul, norm_real] at h
    linarith
  -- Compare the power of `‖w‖²` with an exponential.
  obtain ⟨M, hM, hbound⟩ := exists_rpow_mul_exp_neg_mul_le_of_le (p.re / 2)
    (c := κ / (2 * ‖v‖ ^ 2)) (by positivity) (sq_pos_of_pos (norm_pos_iff.2 (huv t₀)))
  refine ⟨M * Real.exp (κ * ‖u‖ ^ 2 / ‖v‖ ^ 2) * Real.exp (π * |p.im|), by positivity,
    fun t => (norm_cpow_le_mul_exp _ _).trans ?_⟩
  have hw := hbound (‖u + t * v‖ ^ 2) (pow_le_pow_left₀ (norm_nonneg _) (ht₀ t) 2)
  rw [← Real.rpow_natCast_mul (norm_nonneg _), Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero] at hw
  have hsq : ‖u + t * v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * t ^ 2 * ‖v‖ ^ 2 := by
    have h := norm_add_le u (t * v)
    rw [norm_mul, norm_real, Real.norm_eq_abs] at h
    calc ‖u + t * v‖ ^ 2 ≤ (‖u‖ + |t| * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ ≤ 2 * ‖u‖ ^ 2 + 2 * t ^ 2 * ‖v‖ ^ 2 := by
        nlinarith [sq_nonneg (‖u‖ - |t| * ‖v‖), sq_abs t]
  have hexp : κ / (2 * ‖v‖ ^ 2) * ‖u + t * v‖ ^ 2 ≤ κ * ‖u‖ ^ 2 / ‖v‖ ^ 2 + κ * t ^ 2 := by
    calc κ / (2 * ‖v‖ ^ 2) * ‖u + t * v‖ ^ 2
        ≤ κ / (2 * ‖v‖ ^ 2) * (2 * ‖u‖ ^ 2 + 2 * t ^ 2 * ‖v‖ ^ 2) := by gcongr
      _ = _ := by field_simp
  calc ‖u + t * v‖ ^ p.re * Real.exp (π * |p.im|)
      ≤ M * Real.exp (κ * ‖u‖ ^ 2 / ‖v‖ ^ 2 + κ * t ^ 2) * Real.exp (π * |p.im|) := by
        gcongr
        exact hw.trans (by gcongr)
    _ = _ := by rw [Real.exp_add]; ring

/-- A Gaussian times a principal power along a line that misses the origin is integrable:
`t ↦ e^{b t² + c t + d} (u + t v) ^ p` for `Re b < 0` and `u + t v ≠ 0` for all real `t`. -/
theorem integrable_cexp_quadratic_mul_cpow {b : ℂ} (hb : b.re < 0) (c d : ℂ) {u v : ℂ}
    (huv : ∀ t : ℝ, u + t * v ≠ 0) (p : ℂ) :
    Integrable fun t : ℝ => cexp (b * t ^ 2 + c * t + d) * (u + t * v) ^ p := by
  obtain ⟨C, -, hC⟩ := exists_norm_add_ofReal_mul_cpow_le huv p (κ := -b.re / 2) (by linarith)
  have hint := (integrable_cexp_quadratic' (b := b - (b.re / 2 : ℝ))
    (by rw [sub_re, ofReal_re]; linarith) c d).norm.const_mul C
  refine hint.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun t => ?_)
  have hsplit : cexp ((b - (b.re / 2 : ℝ)) * t ^ 2 + c * t + d) =
      cexp (b * t ^ 2 + c * t + d) * (Real.exp (-b.re / 2 * t ^ 2) : ℝ) := by
    rw [ofReal_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [norm_mul, hsplit, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)).trans_eq (by ring)

/-- For `c ≠ 0`, the kernel `e^{−z w + w²/2} w^p` is integrable along the vertical line
`w = c + i y`, for all complex `z` and `p`. -/
theorem integrable_cexp_neg_mul_add_sq_div_two_mul_cpow {c : ℝ} (hc : c ≠ 0) (z p : ℂ) :
    Integrable fun y : ℝ =>
      cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) * (c + y * I) ^ p := by
  refine (integrable_cexp_quadratic_mul_cpow (b := -1 / 2) (by norm_num) (I * (c - z))
    (c ^ 2 / 2 - z * c) (u := c) (v := I) (fun t h => hc (by simpa using congrArg re h)) p).congr
    (.of_forall fun y => ?_)
  dsimp only
  congr 2
  linear_combination (-(y : ℂ) ^ 2 / 2) * I_sq

/-- For `c ≠ 0`, the kernel `e^{z w − w²/2} w^p` is integrable along the horizontal line
`w = s + i c`, for all complex `z` and `p`. -/
theorem integrable_cexp_mul_sub_sq_div_two_mul_cpow {c : ℝ} (hc : c ≠ 0) (z p : ℂ) :
    Integrable fun s : ℝ =>
      cexp (z * (s + c * I) - (s + c * I) ^ 2 / 2) * (s + c * I) ^ p := by
  refine (integrable_cexp_quadratic_mul_cpow (b := -1 / 2) (by norm_num) (z - c * I)
    (z * c * I - (c * I) ^ 2 / 2) (u := c * I) (v := 1)
    (fun t h => hc (by simpa using congrArg im h)) p).congr (.of_forall fun s => ?_)
  dsimp only
  rw [mul_one, add_comm (c * I : ℂ)]
  congr 2
  ring

/-! ### The vertical line -/

/-- The Gaussian integral `∫_ℝ e^{−z w + w²/2} dy = √(2π) e^{−z²/2}` over the vertical line
`w = c + i y`, for every real `c` and complex `z`. -/
theorem integral_cexp_neg_mul_add_sq_div_two (c : ℝ) (z : ℂ) :
    ∫ y : ℝ, cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) =
      Real.sqrt (2 * π) * cexp (-z ^ 2 / 2) := by
  have h := integral_cexp_quadratic (b := -1 / 2) (by norm_num) (I * (c - z)) (c ^ 2 / 2 - z * c)
  have hroot : (π / -(-1 / 2) : ℂ) ^ (1 / 2 : ℂ) = Real.sqrt (2 * π) := by
    rw [ofReal_sqrt_eq_cpow (by positivity)]
    push_cast
    congr 1
    ring
  rw [hroot] at h
  convert h using 3 with y
  · congr 1
    linear_combination ((y : ℂ) ^ 2 / 2) * I_sq
  · linear_combination (-(c - z) ^ 2 / 2 : ℂ) * I_sq

/-- The double integral behind the Laplace form: `t^{s−1} e^{−(z+t) w + w²/2}` is integrable over
`t > 0` and the line `w = c + i y`, for `0 < c` and `0 < Re s`. -/
private theorem integrable_cpow_mul_cexp_prod {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re)
    (z : ℂ) :
    Integrable (fun q : ℝ × ℝ => (q.1 : ℂ) ^ (s - 1) *
      cexp (-(z + q.1) * (c + q.2 * I) + (c + q.2 * I) ^ 2 / 2))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have h₁ := integrableOn_cpow_mul_exp_neg_mul_Ioi (w := c) hs (by simpa using hc)
  have h₂ : Integrable fun y : ℝ => cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) := by
    simpa using integrable_cexp_neg_mul_add_sq_div_two_mul_cpow hc.ne' z 0
  -- The remaining factor `e^{−i t y}` has norm one.
  refine ((h₁.mul_prod h₂).bdd_mul (c := 1) (f := fun q : ℝ × ℝ => cexp ((-(q.1 * q.2) : ℝ) * I))
    (by fun_prop) (.of_forall fun q => (norm_exp_ofReal_mul_I _).le)).congr
    (.of_forall fun q => ?_)
  dsimp only
  rw [mul_left_comm, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The integral over the vertical line as a Laplace integral**: for `0 < c` and `0 < Re s`,
`Γ(s) ∫_ℝ e^{−z w + w²/2} w^{−s} dy = √(2π) ∫₀^∞ t^{s−1} e^{−(z + t)²/2} dt`, where
`w = c + i y`. -/
theorem Gamma_mul_integral_cexp_neg_mul_add_sq_div_two_mul_cpow_neg {c : ℝ} (hc : 0 < c) {s : ℂ}
    (hs : 0 < s.re) (z : ℂ) :
    Gamma s * ∫ y : ℝ, cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) * (c + y * I) ^ (-s) =
      Real.sqrt (2 * π) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(z + t) ^ 2 / 2) := by
  have hleft (y : ℝ) :
      Gamma s * (cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) * (c + y * I) ^ (-s)) =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) *
          cexp (-(z + t) * (c + y * I) + (c + y * I) ^ 2 / 2) := by
    rw [mul_left_comm, ← integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs (z := c + y * I)
      (by simpa using hc), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [mul_left_comm, ← Complex.exp_add]
    ring_nf
  have hright (t : ℝ) :
      ∫ y : ℝ, (t : ℂ) ^ (s - 1) * cexp (-(z + t) * (c + y * I) + (c + y * I) ^ 2 / 2) =
        Real.sqrt (2 * π) * ((t : ℂ) ^ (s - 1) * cexp (-(z + t) ^ 2 / 2)) := by
    rw [integral_const_mul, integral_cexp_neg_mul_add_sq_div_two, mul_left_comm]
  rw [← integral_const_mul, ← integral_const_mul]
  simp only [hleft, ← hright]
  exact (integral_integral_swap (f := fun t y : ℝ => (t : ℂ) ^ (s - 1) *
    cexp (-(z + t) * (c + y * I) + (c + y * I) ^ 2 / 2))
    (integrable_cpow_mul_cexp_prod hc hs z)).symm

/-- **The recurrence in the power**: along the line `w = c + i y` with `0 < c`,
`∫_ℝ e^{−z w + w²/2} w^{p+1} dy = z ∫_ℝ e^{−z w + w²/2} w^p dy − p ∫_ℝ e^{−z w + w²/2} w^{p−1} dy`,
for all complex `z` and `p`. -/
theorem integral_cexp_neg_mul_add_sq_div_two_mul_cpow_add_one {c : ℝ} (hc : 0 < c) (z p : ℂ) :
    ∫ y : ℝ, cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) * (c + y * I) ^ (p + 1) =
      z * (∫ y : ℝ, cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) * (c + y * I) ^ p) -
        p * ∫ y : ℝ, cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) * (c + y * I) ^ (p - 1) := by
  have hint (q : ℂ) := integrable_cexp_neg_mul_add_sq_div_two_mul_cpow hc.ne' z q
  have hderiv (y : ℝ) :
      HasDerivAt (fun y : ℝ => cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) * (c + y * I) ^ p)
        (I * (cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) * (c + y * I) ^ (p + 1) -
          z * (cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) * (c + y * I) ^ p) +
          p * (cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) * (c + y * I) ^ (p - 1)))) y := by
    have hslit : (c + y * I : ℂ) ∈ slitPlane := Or.inl (by simpa using hc)
    have hw : HasDerivAt (fun y : ℝ => (c + y * I : ℂ)) I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (c : ℂ)
    have hexp (w : ℂ) : HasDerivAt (fun w : ℂ => cexp (-z * w + w ^ 2 / 2))
        (cexp (-z * w + w ^ 2 / 2) * (-z + w)) w := by
      refine HasDerivAt.cexp (((hasDerivAt_id' w).const_mul (-z)).add
        ((hasDerivAt_pow 2 w).div_const 2) |>.congr_deriv ?_)
      simp
    refine (((hexp _).mul ((hasDerivAt_id' _).cpow_const hslit)).comp y hw).congr_deriv ?_
    rw [cpow_add_one_of_ne_zero (slitPlane_ne_zero hslit)]
    ring
  have hsub : Integrable fun y : ℝ =>
      cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) * (c + y * I) ^ (p + 1) -
        z * (cexp (-z * (c + y * I) + (c + y * I) ^ 2 / 2) * (c + y * I) ^ p) :=
    (hint (p + 1)).sub ((hint p).const_mul z)
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    ((hsub.add ((hint (p - 1)).const_mul p)).const_mul I) (hint p)
  rw [integral_const_mul, integral_add hsub ((hint (p - 1)).const_mul p),
    integral_sub (hint (p + 1)) ((hint p).const_mul z), integral_const_mul,
    integral_const_mul] at hzero
  linear_combination (mul_eq_zero.1 hzero).resolve_left I_ne_zero

end TauCeti
