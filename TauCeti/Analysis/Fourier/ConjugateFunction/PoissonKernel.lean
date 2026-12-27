/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Dilation
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Basic
import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.Poisson.Series
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.HalfAngle

/-!
# The conjugate Poisson kernel of the disc

The conjugate Poisson kernel of the unit disc, in the variable `t` of the circle `ℝ / ℤ`, is
`Q_r(t) = 2 r sin (2πt) / (1 - 2 r cos (2πt) + r²)`. Together with the Poisson kernel `P_r` it
forms the Herglotz–Riesz kernel: `P_r(t) + i Q_r(t) = (1 + z) / (1 - z)` with `z = r e^{2πit}`.

For an integrable function `f` on the circle, the function
`r e^{2πix} ↦ (P_r ∗ f)(x) + i (Q_r ∗ f)(x)` is therefore holomorphic on the unit disc, so that
`Q_r ∗ f` is a harmonic conjugate of the Poisson integral of a real function `f`. On the characters
`e_m(x) = e^{2πimx}` one has `Q_r ∗ e_m = -i sign(m) r^{|m|} e_m` for `|r| < 1`, and as `r → 1`
the kernel `Q_r(t)` tends to `cot (πt)`, the kernel of the conjugate function on the circle.

For `r ≠ 1`, the Poisson integral `P_r ∗ f` is `TauCeti.poissonDilation r f`.

Taking imaginary parts on the unit circle gives the Fourier series `∑ m : ℤ, σ m * r ^ |m| * e_m` of
the conjugate Poisson kernel, where `σ m = -i sign(m)` is the symbol `Int.periodicHilbertSymbol` of
the periodic Hilbert transform (`TauCeti.hasSum_fourier_im_herglotzRieszKernel`).

## Main definitions

* `TauCeti.circleConjugatePoissonKernel`: the kernel `Q_r(t)`.

## Main results

* `TauCeti.herglotzRieszKernel_mul_toCircle_one`: `P_r + i Q_r` is the Herglotz–Riesz kernel.
* `TauCeti.circleConjugatePoissonKernel_one_left`,
  `TauCeti.tendsto_circleConjugatePoissonKernel`: `Q_1(t) = cot (πt)`, and `Q_r(t) → cot (πt)` as
  `r → 1`.
* `TauCeti.circleConjugatePoissonKernel_neg_right`: `Q_r` is odd.
* `TauCeti.hasSum_circleConjugatePoissonKernel`,
  `TauCeti.hasSum_fourier_circleConjugatePoissonKernel`: the sine series and the Fourier series of
  `Q_r`, for `|r| < 1`.
* `TauCeti.integral_circleConjugatePoissonKernel_smul_fourier`: the action on characters, where
  `-i sign(m)` is the symbol `Int.periodicHilbertSymbol` of the periodic Hilbert transform.
* `TauCeti.integral_herglotzRieszKernel_mul_toCircle_smul`: the Herglotz–Riesz integral of `f` is
  `P_r ∗ f + i Q_r ∗ f` for `r ≠ 1`.
* `MeasureTheory.Integrable.differentiableOn_poissonDilation_add_I_smul_integral`:
  `P_r ∗ f + i Q_r ∗ f` is holomorphic on the unit disc.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, Exercise 4.1.4,
  p. 253.
* F. W. King, *Hilbert Transforms*, Vol. 1, Cambridge University Press, 2009, (3.66)–(3.68), p. 94.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace TauCeti

/-- **The conjugate Poisson kernel** of the unit disc in the variable `t` of the circle `ℝ / ℤ`:
`Q_r(t) = 2 r sin (2πt) / (1 - 2 r cos (2πt) + r²)`. -/
def circleConjugatePoissonKernel (r t : ℝ) : ℝ :=
  2 * r * Real.sin (2 * π * t) / (1 - 2 * r * Real.cos (2 * π * t) + r ^ 2)

/-- The defining formula of `TauCeti.circleConjugatePoissonKernel`. -/
theorem circleConjugatePoissonKernel_def (r t : ℝ) :
    circleConjugatePoissonKernel r t =
      2 * r * Real.sin (2 * π * t) / (1 - 2 * r * Real.cos (2 * π * t) + r ^ 2) := (rfl)

/-- At `r = 0` the conjugate Poisson kernel vanishes. -/
@[simp]
theorem circleConjugatePoissonKernel_zero_left (t : ℝ) : circleConjugatePoissonKernel 0 t = 0 := by
  simp [circleConjugatePoissonKernel_def]

/-- At `t = 0` the conjugate Poisson kernel vanishes. -/
@[simp]
theorem circleConjugatePoissonKernel_zero_right (r : ℝ) :
    circleConjugatePoissonKernel r 0 = 0 := by
  simp [circleConjugatePoissonKernel_def]

/-- The conjugate Poisson kernel is odd in `t`. -/
@[simp]
theorem circleConjugatePoissonKernel_neg_right (r t : ℝ) :
    circleConjugatePoissonKernel r (-t) = -circleConjugatePoissonKernel r t := by
  simp [circleConjugatePoissonKernel_def, neg_div]

/-- The conjugate Poisson kernel has period `1` in `t`. -/
theorem periodic_circleConjugatePoissonKernel (r : ℝ) :
    Function.Periodic (circleConjugatePoissonKernel r) 1 := fun t ↦ by
  simp [circleConjugatePoissonKernel_def, mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- At `r = 1` the conjugate Poisson kernel is `cot (πt)`. Both sides are `0` at integers `t`. -/
@[simp]
theorem circleConjugatePoissonKernel_one_left (t : ℝ) :
    circleConjugatePoissonKernel 1 t = Real.cot (π * t) := by
  rw [show π * t = 2 * π * t / 2 by ring, Real.cot_half, circleConjugatePoissonKernel_def,
    show 1 - 2 * 1 * Real.cos (2 * π * t) + 1 ^ 2 = 2 * (1 - Real.cos (2 * π * t)) by ring,
    mul_one, mul_div_mul_left _ _ two_ne_zero]

/-! ### The Herglotz–Riesz kernel -/

/-- **The conjugate Poisson kernel and the Herglotz–Riesz kernel.** With `z = r e^{2πit}`,
`(1 + z) / (1 - z) = P_r(t) + i Q_r(t)`, for all real `r` and `t`. -/
theorem herglotzRieszKernel_mul_toCircle_one (r t : ℝ) :
    herglotzRieszKernel 0 (r * AddCircle.toCircle (t : AddCircle (1 : ℝ))) 1 =
      poissonKernel 0 r (AddCircle.toCircle (t : AddCircle (1 : ℝ))) +
        circleConjugatePoissonKernel r t * I := by
  set z : Circle := AddCircle.toCircle (t : AddCircle (1 : ℝ)) with hz
  have hre : (z : ℂ).re = Real.cos (2 * π * t) := by rw [hz, AddCircle.re_toCircle_coe, div_one]
  have him : (z : ℂ).im = Real.sin (2 * π * t) := by rw [hz, AddCircle.im_toCircle_coe, div_one]
  apply Complex.ext
  · -- The real part is the Poisson kernel, and `‖1 - r z‖ = ‖z - r‖` on the unit circle.
    have hn : ‖(1 : ℂ) - r * z‖ = ‖(z : ℂ) - r‖ := by
      rw [norm_sub_ofReal_mul_eq_norm_ofReal_mul_sub (by simp), mul_one, norm_sub_rev]
    rw [← Function.comp_apply (f := re), ← poissonKernel_eq_re_herglotzRieszKernel]
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    simp [poissonKernel_def, hn]
  · have hsq : normSq (1 - r * z) = 1 - 2 * r * Real.cos (2 * π * t) + r ^ 2 := by
      simp [normSq_sub, hre]
      ring
    simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
    simp [herglotzRieszKernel_def, div_im, hsq, hre, him, circleConjugatePoissonKernel_def]
    ring

/-- The conjugate Poisson kernel is the imaginary part of the Herglotz–Riesz kernel. -/
theorem im_herglotzRieszKernel_mul_toCircle_one (r t : ℝ) :
    (herglotzRieszKernel 0 (r * AddCircle.toCircle (t : AddCircle (1 : ℝ))) 1).im =
      circleConjugatePoissonKernel r t := by
  simp [herglotzRieszKernel_mul_toCircle_one]

/-- For `|r| ≠ 1` the conjugate Poisson kernel is continuous in `t`. -/
theorem continuous_circleConjugatePoissonKernel {r : ℝ} (hr : |r| ≠ 1) :
    Continuous (circleConjugatePoissonKernel r) := by
  exact (continuous_im.comp ((continuous_herglotzRieszKernel_mul_toCircle_one hr).comp
    (AddCircle.continuous_mk' 1))).congr fun t ↦ im_herglotzRieszKernel_mul_toCircle_one r t

/-- **The conjugate Poisson kernel tends to the conjugate kernel**: `Q_r(t) → cot (πt)` as
`r → 1`, for every real `t`. At integers `t` all terms are `0`. -/
theorem tendsto_circleConjugatePoissonKernel (t : ℝ) :
    Tendsto (fun r ↦ circleConjugatePoissonKernel r t) (𝓝 1) (𝓝 (Real.cot (π * t))) := by
  rw [← circleConjugatePoissonKernel_one_left]
  by_cases hc : Real.cos (2 * π * t) = 1
  · have hs : Real.sin (2 * π * t) = 0 := Real.sin_eq_zero_iff_cos_eq.2 (Or.inl hc)
    simp [circleConjugatePoissonKernel_def, hs]
  · simp only [circleConjugatePoissonKernel_def]
    refine ContinuousAt.div (by fun_prop) (by fun_prop) fun h ↦ hc ?_
    linarith

/-! ### Series expansions -/

/-- **The sine series of the conjugate Poisson kernel**: `Q_r(t) = 2 ∑_{n ≥ 1} rⁿ sin (2πnt)` for
`|r| < 1`. -/
theorem hasSum_circleConjugatePoissonKernel {r : ℝ} (hr : |r| < 1) (t : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * (r ^ (n + 1) * Real.sin (2 * π * ((n + 1 : ℕ) * t))))
      (circleConjugatePoissonKernel r t) := by
  have h := Complex.hasSum_four_mul_pow_mul_sin (x := r) (z := ↑(π * t)) (by simpa using hr)
  apply Complex.hasSum_ofReal.mp
  rw [circleConjugatePoissonKernel_def]
  convert h.mul_left (1 / 2) using 1
  · funext n
    push_cast
    ring_nf
  · push_cast
    ring_nf

open scoped ComplexConjugate in
/-- For `|r| < 1`, the imaginary part of the Herglotz–Riesz kernel on the circle has Fourier
coefficients `-i sign(m) r^{|m|}`: they are the symbol of the periodic Hilbert transform times
`r^{|m|}`. -/
theorem hasSum_fourier_im_herglotzRieszKernel {T r : ℝ} (hr : |r| < 1)
    (s : AddCircle T) :
    HasSum (fun m : ℤ ↦ AddCircle.fourier m s • (Int.periodicHilbertSymbol m * (r : ℂ) ^ m.natAbs))
      ((herglotzRieszKernel 0 (r * AddCircle.toCircle s) 1).im : ℂ) := by
  have h := (hasSum_herglotzRieszKernel (c := 0) (z := 1)
    (w := r * AddCircle.toCircle s) (by simpa using hr)).mul_left (-I / 2)
  simp only [sub_zero, div_one] at h
  set w : ℂ := r * AddCircle.toCircle s with hw
  set g : ℤ → ℂ := fun m ↦
    AddCircle.fourier m s • (Int.periodicHilbertSymbol m * (r : ℂ) ^ m.natAbs) with hg
  have hpos (n : ℕ) : g (n + 1 : ℕ) = -I / 2 * (2 * w ^ (n + 1)) := by
    have hσ : Int.periodicHilbertSymbol (n + 1 : ℕ) = -I :=
      Int.periodicHilbertSymbol_of_pos (by positivity)
    simp only [hg, fourier_apply_eq_coe_toCircle_zpow, hσ, zpow_natCast, Int.natAbs_natCast,
      hw, mul_pow, smul_eq_mul]
    ring
  have hneg (n : ℕ) : g (-(n + 1 : ℤ)) = conj (g (n + 1 : ℕ)) := by
    rw [← Nat.cast_add_one]
    simp only [hg, AddCircle.fourier_neg, Int.periodicHilbertSymbol_neg, Int.natAbs_neg,
      smul_eq_mul, map_mul, map_pow, conj_ofReal, Int.conj_periodicHilbertSymbol]
  have h1 : HasSum (fun n : ℕ ↦ g (n + 1 : ℕ)) (-I / 2 * (herglotzRieszKernel 0 w 1 - 1)) := by
    simpa only [hpos] using h
  have h0 : HasSum (fun n : ℕ ↦ g n) (-I / 2 * (herglotzRieszKernel 0 w 1 - 1)) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simpa [hg] using h1
  have h2 : HasSum (fun n : ℕ ↦ g (-(n + 1 : ℤ)))
      (conj (-I / 2 * (herglotzRieszKernel 0 w 1 - 1))) := by
    simpa only [hneg, Function.comp_def] using h1.map (starRingEnd ℂ) continuous_conj
  have hre : (-I / 2 * (herglotzRieszKernel 0 w 1 - 1)).re =
      (herglotzRieszKernel 0 w 1).im / 2 := by
    simp
    ring
  convert h0.of_nat_of_neg_add_one h2 using 1
  rw [add_conj, hre, ofReal_mul, ofReal_div, ofReal_ofNat, mul_div_cancel₀ _ two_ne_zero]

/-- **The Fourier series of the conjugate Poisson kernel**: for `|r| < 1`,
`Q_r(t) = ∑_{m ∈ ℤ} -i sign(m) r^{|m|} e^{2πimt}`, where `-i sign(m)` is
`Int.periodicHilbertSymbol m`. -/
theorem hasSum_fourier_circleConjugatePoissonKernel {r : ℝ} (hr : |r| < 1) (t : ℝ) :
    HasSum (fun m : ℤ ↦ AddCircle.fourier m (t : AddCircle (1 : ℝ)) •
        (Int.periodicHilbertSymbol m * (r : ℂ) ^ m.natAbs))
      (circleConjugatePoissonKernel r t : ℂ) := by
  simpa only [im_herglotzRieszKernel_mul_toCircle_one] using
    hasSum_fourier_im_herglotzRieszKernel hr (t : AddCircle (1 : ℝ))

/-! ### Conjugate Poisson integrals -/

/-- The conjugate Poisson integral over a period as a convolution integral on the circle. -/
private theorem setIntegral_circleConjugatePoissonKernel_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r : ℝ) (f : AddCircle (1 : ℝ) → E) (x : AddCircle (1 : ℝ)) :
    ∫ t in Ioc (-1 / 2 : ℝ) (1 / 2),
        circleConjugatePoissonKernel r t • f (x - (t : AddCircle (1 : ℝ))) =
      ∫ s, (herglotzRieszKernel 0 (r * AddCircle.toCircle s) 1).im • f (x - s)
        ∂AddCircle.haarAddCircle := by
  have h := AddCircle.integral_preimage 1 (-1 / 2)
    fun s ↦ (herglotzRieszKernel 0 (r * AddCircle.toCircle s) 1).im • f (x - s)
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul, ← h,
    show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num]
  simp only [im_herglotzRieszKernel_mul_toCircle_one]

/-- **The conjugate Poisson integral of a character**: `Q_r ∗ e_m = -i sign(m) r^{|m|} e_m` for
`|r| < 1`, where `e_m(x) = e^{2πimx}` and `-i sign(m)` is `Int.periodicHilbertSymbol m`. -/
theorem integral_circleConjugatePoissonKernel_smul_fourier {r : ℝ} (hr : |r| < 1) (m : ℤ)
    (x : AddCircle (1 : ℝ)) :
    ∫ t in Ioc (-1 / 2 : ℝ) (1 / 2), circleConjugatePoissonKernel r t •
        AddCircle.fourier m (x - (t : AddCircle (1 : ℝ))) =
      Int.periodicHilbertSymbol m * (r : ℂ) ^ m.natAbs * AddCircle.fourier m x := by
  have h := congrFun (AddCircle.fourierCoeff_eq_of_hasSum
    (hasSum_fourier_im_herglotzRieszKernel (T := 1) hr)) m
  rw [setIntegral_circleConjugatePoissonKernel_smul, ← h, mul_comm, ← smul_eq_mul,
    ← integral_fourier_smul_sub_eq, ← integral_sub_left_eq_self _ AddCircle.haarAddCircle x]
  simp only [sub_sub_cancel, real_smul, smul_eq_mul, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The Herglotz–Riesz integral splits into Poisson and conjugate Poisson integrals.** For
integrable `f` on the circle `ℝ / ℤ` and real `r ≠ 1`, the integral against `f` of the
Herglotz–Riesz kernel with pole `r e^{2πix}` is `(P_r ∗ f)(x) + i (Q_r ∗ f)(x)`. For `r = -1` the
kernels `Q_r` and the Herglotz–Riesz kernel are singular, and the integrals are `0` when they do
not converge absolutely. -/
theorem integral_herglotzRieszKernel_mul_toCircle_smul {r : ℝ} (hr : r ≠ 1)
    {f : AddCircle (1 : ℝ) → E} (hf : Integrable f AddCircle.haarAddCircle)
    (x : AddCircle (1 : ℝ)) :
    ∫ s, herglotzRieszKernel 0 (r * AddCircle.toCircle x) (AddCircle.toCircle s) • f s
        ∂AddCircle.haarAddCircle =
      poissonDilation r f x + I • ∫ t in Ioc (-1 / 2 : ℝ) (1 / 2),
        circleConjugatePoissonKernel r t • f (x - (t : AddCircle (1 : ℝ))) := by
  -- The real part of the kernel is the Poisson kernel.
  have hre (s : AddCircle (1 : ℝ)) :
      (herglotzRieszKernel 0 (r * AddCircle.toCircle s) 1).re =
        poissonKernel 0 r (AddCircle.toCircle s) := by
    induction s using QuotientAddGroup.induction_on with | H t => ?_
    simp [herglotzRieszKernel_mul_toCircle_one]
  -- Rotate the pole and the boundary point by `toCircle (x - s)`, and split the kernel.
  have hker (s : AddCircle (1 : ℝ)) :
      herglotzRieszKernel 0 (r * AddCircle.toCircle x) (AddCircle.toCircle (x - s)) • f (x - s) =
        poissonKernel 0 r (AddCircle.toCircle s) • f (x - s) +
          I • (herglotzRieszKernel 0 (r * AddCircle.toCircle s) 1).im • f (x - s) := by
    have hrot : herglotzRieszKernel 0 (r * AddCircle.toCircle x) (AddCircle.toCircle (x - s)) =
        herglotzRieszKernel 0 (r * AddCircle.toCircle s) 1 := by
      rw [← herglotzRieszKernel_mul_mul (Circle.coe_ne_zero (AddCircle.toCircle (x - s)))
        (r * AddCircle.toCircle s) 1, mul_one, mul_left_comm, ← Circle.coe_mul,
        ← AddCircle.toCircle_add, sub_add_cancel]
    rw [hrot, ← hre, ← coe_smul, ← coe_smul, smul_smul, ← add_smul, mul_comm I, re_add_im]
  rw [setIntegral_circleConjugatePoissonKernel_smul, poissonDilation_apply hr,
    ← integral_smul, ← integral_sub_left_eq_self _ _ x]
  simp only [hker]
  by_cases hr' : r = -1
  · -- The Poisson kernel vanishes, so there is only one term.
    simp [hr', poissonKernel_def]
  have hK := continuous_herglotzRieszKernel_mul_toCircle_one (T := 1) (r := r) (by grind)
  have hint {φ : AddCircle (1 : ℝ) → ℝ} (hφ : Continuous φ) :
      Integrable (fun s ↦ φ s • f (x - s)) AddCircle.haarAddCircle :=
    ((HasCompactSupport.of_compactSpace φ).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) hφ hf.locallyIntegrable x).integrable
  refine integral_add ?_ ((hint (continuous_im.comp hK)).smul I)
  simpa only [Function.comp_apply, hre] using hint (continuous_re.comp hK)

/-- **`P_r ∗ f + i Q_r ∗ f` is holomorphic on the unit disc.** For integrable `f` on the circle
`ℝ / ℤ`, with values in a complex normed space, the function
`z = r e^{2πix} ↦ (P_r ∗ f)(x) + i (Q_r ∗ f)(x)` is holomorphic on the open unit disc. Here
`r = ‖z‖`, and `x` is the class of `arg z / (2π)`. -/
theorem _root_.MeasureTheory.Integrable.differentiableOn_poissonDilation_add_I_smul_integral
    {f : AddCircle (1 : ℝ) → E}
    (hf : Integrable f AddCircle.haarAddCircle) :
    DifferentiableOn ℂ (fun z : ℂ ↦ poissonDilation ‖z‖ f (arg z / (2 * π) : ℝ) +
      I • ∫ t in Ioc (-1 / 2 : ℝ) (1 / 2), circleConjugatePoissonKernel ‖z‖ t •
        f ((arg z / (2 * π) : ℝ) - (t : AddCircle (1 : ℝ)))) (Metric.ball 0 1) := by
  refine (hf.differentiableOn_integral_herglotzRieszKernel_toCircle_smul.mono
    (Set.disjoint_left.1 Metric.sphere_disjoint_ball.symm)).congr fun z hz ↦ ?_
  have hz1 : ‖z‖ ≠ 1 := (mem_ball_zero_iff.1 hz).ne
  have hpolar : (‖z‖ : ℂ) * AddCircle.toCircle ((arg z / (2 * π) : ℝ) : AddCircle (1 : ℝ)) = z := by
    rw [AddCircle.toCircle_apply_mk, div_one, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp,
      norm_mul_exp_arg_mul_I]
  rw [← integral_herglotzRieszKernel_mul_toCircle_smul hz1 hf, hpolar]

end TauCeti
