/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.LaplaceTransform.Ray
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.LaplaceTransform.BinomialKernel.Ray
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SolutionSpace
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.HalfLineExpKernel
import TauCeti.Analysis.SpecialFunctions.Pow.ParametricIntegral

/-!
# The Laplace integral of Tricomi's function

For `0 < Re a` and `0 < Re z`, Tricomi's function has the Laplace integral representation
(DLMF 13.4.4)

`U(a, b, z) = Γ(a)⁻¹ ∫₀^∞ e^{−zt} t^{a−1} (1 + t)^{b−a−1} dt`.

This identifies `Complex.kummerU`, which is defined through the regularized Kummer functions, with
the integral by which `U` is usually introduced as the solution of Kummer's equation recessive at
`+∞`; Whittaker's function `W_{κ,μ}` inherits the corresponding integral.

## Main results

* `Complex.integrableOn_exp_neg_mul_mul_cpow_mul_one_add_cpow_Ioi`: the integrand is integrable
  on `(0, ∞)` for `0 < Re a` and `0 < Re z`;
* `Complex.kummerU_eq_integral`: the Laplace integral DLMF 13.4.4.
* `Complex.kummerULog_eq_inv_Gamma_mul_rayLaplace`: the same integral along the ray `arg t = θ`,
  `|θ| < π`, for the continuation `U(a, b, e^w)` on the strip `|Im w + θ| < π/2`. Together the rays
  cover `|Im w| < 3π/2`.
* `Complex.kummerU_eq_cpow_mul_integral` gives the rescaled integral on the slit plane.

## Implementation notes

Write `L(a, c, z) = ∫₀^∞ e^{−zt} t^{a−1} (1 + t)^c dt`, so that the integral of DLMF 13.4.4 is
`L(a, b − a − 1, z)`. Differentiation under the integral sign gives
`∂_z L(a, c, z) = −L(a + 1, c, z)`, and integration by parts of
`d/dt (e^{−zt} t^a (1 + t)^{c+1})` shows that `L(a, b − a − 1, ·)` solves Kummer's equation
`z w'' + (b − z) w' − a w = 0` on the right half-plane. For `0 < Re b < 1` the solutions there
are the combinations `c₁ 𝐌(a, b, z) + c₂ z^{1−b} 𝐌(a − b + 1, 2 − b, z)`
(`IsOpen.exists_eq_mul_add_mul_of_kummerEquation`), and the coefficients are read off as
`x ↓ 0`: `L(a, b − a − 1, x) → Γ(a) Γ(1 − b) / Γ(a − b + 1)` (a Beta integral) gives `c₁`, and
`x^b ∂_x L(a, b − a − 1, x) → −Γ(b)` (after the substitution `t = s / x`) gives `c₂`. These are
the coefficients of Tricomi's bracket, so the identity holds for `0 < Re b < 1`; both sides are
entire in `b`, which extends it to every `b`. The comparison with the solutions of Kummer's
equation follows Lebedev, §9.11, who fixes the second coefficient by the growth at `+∞` instead.

## References

* NIST Digital Library of Mathematical Functions, 13.4.4, <https://dlmf.nist.gov/13.4.E4>.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, §9.11.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 7, (10.04).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### Bounds and integrability -/

/-- The cast `1 + t` of a real number `t`. -/
private theorem one_add_ofReal_eq (t : ℝ) : 1 + (t : ℂ) = ((1 + t : ℝ) : ℂ) := by
  push_cast
  ring

/-- Points of the ball `B(z, r)` have real part within `r` of `Re z`. -/
private theorem abs_re_sub_lt_of_mem_ball {w z : ℂ} {r : ℝ} (hw : w ∈ Metric.ball z r) :
    |w.re - z.re| < r := by
  rw [← sub_re]
  exact (abs_re_le_norm (w - z)).trans_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hw)

/-- The norm of the Laplace integrand. -/
private theorem norm_laplaceIntegrand (a c z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖cexp (-(z * t)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ c‖ =
      t ^ (a.re - 1) * (1 + t) ^ c.re * Real.exp (-(z.re * t)) := by
  rw [norm_mul, norm_mul, norm_exp, norm_cpow_eq_rpow_re_of_pos ht, one_add_ofReal_eq,
    norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_re, one_re]
  ring

/-- The Laplace integrand of Tricomi's function, `e^{−zt} t^{a−1} (1 + t)^c`, is integrable on
`(0, ∞)` for `0 < Re a` and `0 < Re z`, for every `c`. -/
theorem integrableOn_exp_neg_mul_mul_cpow_mul_one_add_cpow_Ioi {a z : ℂ} (c : ℂ)
    (ha : 0 < a.re) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => cexp (-(z * t)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ c)
      (Ioi 0) := by
  refine (TauCeti.integrableOn_rpow_mul_one_add_rpow_mul_exp c.re ha hz).mono'
    (by fun_prop : Measurable fun t : ℝ =>
      cexp (-(z * t)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ c).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) => ?_))
  rw [norm_laplaceIntegrand a c z ht]

/-! ### The integral as a function of `z` -/

/-- The Laplace integral `L(a, c, z) = ∫₀^∞ e^{−zt} t^{a−1} (1 + t)^c dt`. -/
private def laplaceU (a c z : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, cexp (-(z * t)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ c

/-- `∂_z L(a, c, z) = −L(a + 1, c, z)` on the right half-plane. -/
private theorem hasDerivAt_laplaceU {a z : ℂ} (c : ℂ) (ha : 0 < a.re) (hz : 0 < z.re) :
    HasDerivAt (laplaceU a c) (-laplaceU (a + 1) c z) z := by
  set δ := z.re / 2 with hδ
  have hδ0 : 0 < δ := half_pos hz
  have hball : ∀ w ∈ Metric.ball z δ, δ < w.re := fun w hw => by
    linarith [(abs_lt.mp (abs_re_sub_lt_of_mem_ball hw)).1]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun w (t : ℝ) => cexp (-(w * t)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ c)
    (F' := fun w (t : ℝ) => -(cexp (-(w * t)) * (t : ℂ) ^ (a + 1 - 1) * (1 + (t : ℂ)) ^ c))
    (bound := fun t => t ^ ((a.re + 1) - 1) * (1 + t) ^ c.re * Real.exp (-(δ * t)))
    (Metric.ball_mem_nhds z hδ0)
    (Eventually.of_forall fun w => (by fun_prop : Measurable fun t : ℝ =>
      cexp (-(w * t)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ c).aestronglyMeasurable)
    (integrableOn_exp_neg_mul_mul_cpow_mul_one_add_cpow_Ioi c ha hz)
    (by fun_prop : Measurable fun t : ℝ =>
      -(cexp (-(z * t)) * (t : ℂ) ^ (a + 1 - 1) * (1 + (t : ℂ)) ^ c)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) w hw => ?_))
    (TauCeti.integrableOn_rpow_mul_one_add_rpow_mul_exp c.re (by linarith) hδ0)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) w _ => ?_))
  · have h := key.2
    rw [integral_neg] at h
    exact h
  · rw [norm_neg, norm_laplaceIntegrand _ _ _ ht, add_re, one_re]
    have := hball w hw
    gcongr
  · have hE : HasDerivAt (fun w : ℂ => cexp (-(w * t))) (cexp (-(w * t)) * -(1 * (t : ℂ))) w :=
      ((hasDerivAt_id w).mul_const (t : ℂ)).neg.cexp
    convert (hE.mul_const ((t : ℂ) ^ (a - 1))).mul_const ((1 + (t : ℂ)) ^ c) using 1
    rw [add_sub_cancel_right, ← mul_cpow_sub_one (ofReal_ne_zero.mpr ht.ne')]
    ring

/-- The `z`-derivative of the Laplace integral on the right half-plane. -/
private theorem deriv_laplaceU {a z : ℂ} (c : ℂ) (ha : 0 < a.re) (hz : 0 < z.re) :
    deriv (laplaceU a c) z = -laplaceU (a + 1) c z :=
  (hasDerivAt_laplaceU c ha hz).deriv

/-- The second `z`-derivative of the Laplace integral on the right half-plane. -/
private theorem iterate_deriv_two_laplaceU {a z : ℂ} (c : ℂ) (ha : 0 < a.re) (hz : 0 < z.re) :
    deriv^[2] (laplaceU a c) z = laplaceU (a + 2) c z := by
  have hev : deriv (laplaceU a c) =ᶠ[𝓝 z] fun w => -laplaceU (a + 1) c w := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
    exact deriv_laplaceU c ha hw
  have hneg : (fun w => -laplaceU (a + 1) c w) = -laplaceU (a + 1) c := rfl
  rw [Function.iterate_succ_apply, Function.iterate_one, hev.deriv_eq, hneg, deriv.neg,
    deriv_laplaceU c (by rw [add_re, one_re]; linarith) hz, neg_neg, add_assoc, one_add_one_eq_two]

/-- The derivative of the boundary term `e^{−zt} t^a (1 + t)^{c+1}` of the integration by parts,
written through the Laplace integrands of `L(a + 2, c, z)`, `L(a + 1, c, z)` and `L(a, c, z)`. -/
private theorem hasDerivAt_laplaceBoundary (a c z : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => cexp (-(z * s)) * (s : ℂ) ^ (a + 1 - 1) * (1 + (s : ℂ)) ^ (c + 1))
      (-z * (cexp (-(z * t)) * (t : ℂ) ^ (a + 2 - 1) * (1 + (t : ℂ)) ^ c) +
        (a + c + 1 - z) * (cexp (-(z * t)) * (t : ℂ) ^ (a + 1 - 1) * (1 + (t : ℂ)) ^ c) +
        a * (cexp (-(z * t)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ c)) t := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have h1ts : (1 + (t : ℂ)) ∈ slitPlane := by
    rw [one_add_ofReal_eq]
    exact ofReal_mem_slitPlane.mpr (by linarith)
  have hE : HasDerivAt (fun s : ℝ => cexp (-(z * s))) (cexp (-(z * t)) * -(z * 1)) t :=
    (((hasDerivAt_id (t : ℂ)).const_mul z).neg.cexp).comp_ofReal
  have hP : HasDerivAt (fun s : ℝ => (s : ℂ) ^ (a + 1 - 1))
      ((a + 1 - 1) * (t : ℂ) ^ (a + 1 - 1 - 1)) t :=
    ((hasStrictDerivAt_cpow_const (ofReal_mem_slitPlane.mpr ht)).hasDerivAt).comp_ofReal
  have hQ : HasDerivAt (fun s : ℝ => (1 + (s : ℂ)) ^ (c + 1))
      ((c + 1) * (1 + (t : ℂ)) ^ (c + 1 - 1) * 1) t :=
    (((hasDerivAt_id (t : ℂ)).const_add 1).cpow_const h1ts).comp_ofReal
  convert (hE.mul hP).mul hQ using 1
  set T := (t : ℂ) ^ (a - 1)
  set C := (1 + (t : ℂ)) ^ c
  have h1 : (t : ℂ) ^ (a + 1 - 1) = T * t := by
    rw [add_sub_cancel_right, ← mul_cpow_sub_one ht0, mul_comm]
  have h2 : (t : ℂ) ^ (a + 2 - 1) = T * t * t := by
    rw [show a + 2 - 1 = a + 1 - 1 + 1 by ring, cpow_add _ _ ht0, cpow_one, h1]
  have h0 : (t : ℂ) ^ (a + 1 - 1 - 1) = T := by rw [add_sub_cancel_right]
  have h3 : (1 + (t : ℂ)) ^ (c + 1) = C * (1 + t) := by
    rw [cpow_add _ _ (by simpa using slitPlane_ne_zero h1ts), cpow_one]
  simp only [Pi.mul_apply]
  rw [h0, h1, h2, h3, add_sub_cancel_right, add_sub_cancel_right]
  ring

/-- The boundary term `e^{−zt} t^a (1 + t)^{c+1}` of the integration by parts tends to `0` as
`t → ∞`, for `0 ≤ Re a` and `0 < Re z`. -/
private theorem tendsto_laplaceBoundary_atTop {a z : ℂ} (c : ℂ) (ha : 0 ≤ a.re) (hz : 0 < z.re) :
    Tendsto (fun t : ℝ => cexp (-(z * t)) * (t : ℂ) ^ (a + 1 - 1) * (1 + (t : ℂ)) ^ (c + 1))
      atTop (𝓝 0) := by
  have hdecay := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a.re + (c.re + 1)) z.re hz).comp
    (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul (Real.exp z.re)
  rw [mul_zero] at hdecay
  refine squeeze_zero_norm' ?_ hdecay
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply, id]
  rw [norm_laplaceIntegrand _ _ _ ht, add_re, one_re, add_sub_cancel_right, add_re, one_re]
  have : t ^ a.re ≤ (1 + t) ^ a.re := Real.rpow_le_rpow ht.le (by linarith) ha
  have he : Real.exp z.re * Real.exp (-z.re * (1 + t)) = Real.exp (-(z.re * t)) := by
    rw [← Real.exp_add]
    ring_nf
  calc t ^ a.re * (1 + t) ^ (c.re + 1) * Real.exp (-(z.re * t))
      ≤ (1 + t) ^ a.re * (1 + t) ^ (c.re + 1) * Real.exp (-(z.re * t)) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add (by linarith), ← he]
      ring

/-- **Integration by parts**:
`z L(a + 2, c, z) − (a + c + 1 − z) L(a + 1, c, z) − a L(a, c, z) = 0`, from
`∫₀^∞ d/dt (e^{−zt} t^a (1 + t)^{c+1}) dt = 0`. -/
private theorem laplaceU_recurrence {a z : ℂ} (c : ℂ) (ha : 0 < a.re) (hz : 0 < z.re) :
    z * laplaceU (a + 2) c z - (a + c + 1 - z) * laplaceU (a + 1) c z - a * laplaceU a c z = 0 := by
  set K : ℂ → ℝ → ℂ := fun e t => cexp (-(z * t)) * (t : ℂ) ^ (e - 1) * (1 + (t : ℂ)) ^ c
  have hK : ∀ e : ℂ, 0 < e.re → IntegrableOn (K e) (Ioi 0) := fun e he =>
    integrableOn_exp_neg_mul_mul_cpow_mul_one_add_cpow_Ioi c he hz
  set g : ℝ → ℂ := fun t => cexp (-(z * t)) * (t : ℂ) ^ (a + 1 - 1) * (1 + (t : ℂ)) ^ (c + 1)
  -- `g` vanishes at `0` and is continuous there
  have hg0 : g 0 = 0 := by
    simp only [g, ofReal_zero, add_sub_cancel_right, zero_cpow (ne_zero_of_re_pos ha), mul_zero,
      zero_mul]
  have hcont : ContinuousWithinAt g (Ici 0) 0 := by
    have hP : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (a + 1 - 1)) 0 := by
      rw [add_sub_cancel_right]
      exact continuousAt_ofReal_cpow_const 0 a (Or.inl ha)
    have hQ : ContinuousAt (fun t : ℝ => (1 + (t : ℂ)) ^ (c + 1)) 0 :=
      ContinuousAt.cpow (by fun_prop) continuousAt_const (by simp)
    exact ((by fun_prop : Continuous fun t : ℝ => cexp (-(z * t))).continuousAt.mul hP
      |>.mul hQ).continuousWithinAt
  have i2 : IntegrableOn (fun t => -z * K (a + 2) t) (Ioi 0) :=
    (hK _ (by rw [add_re, re_ofNat]; linarith)).const_mul (-z)
  have i1 : IntegrableOn (fun t => (a + c + 1 - z) * K (a + 1) t) (Ioi 0) :=
    (hK _ (by rw [add_re, one_re]; linarith)).const_mul _
  have i0 : IntegrableOn (fun t => a * K a t) (Ioi 0) := (hK _ ha).const_mul a
  have i21 : IntegrableOn
      (fun t => -z * K (a + 2) t + (a + c + 1 - z) * K (a + 1) t) (Ioi 0) := i2.add i1
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun t (ht : 0 < t) => hasDerivAt_laplaceBoundary a c z ht) (i21.add i0)
    (tendsto_laplaceBoundary_atTop c ha.le hz)
  rw [hg0, sub_zero, integral_add i21 i0, integral_add i2 i1, integral_const_mul,
    integral_const_mul, integral_const_mul] at hibp
  simp only [K] at hibp
  simp only [laplaceU]
  linear_combination -hibp

/-! ### The integral as a function of the exponent `c` -/

/-- For `0 < Re a` and `0 < Re z`, the Laplace integral `L(a, c, z)` is entire in `c`. -/
private theorem differentiable_laplaceU_middle {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    Differentiable ℂ fun c => laplaceU a c z := by
  intro c₀
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun c (t : ℝ) => cexp (-(z * t)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ c)
    (F' := fun c (t : ℝ) =>
      cexp (-(z * t)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ c * log (1 + (t : ℂ)))
    (bound := fun t => t ^ ((a.re + 1) - 1) * (1 + t) ^ (c₀.re + 1) * Real.exp (-(z.re * t)))
    (Metric.ball_mem_nhds c₀ one_pos)
    (Eventually.of_forall fun c => (by fun_prop : Measurable fun t : ℝ =>
      cexp (-(z * t)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ c).aestronglyMeasurable)
    (integrableOn_exp_neg_mul_mul_cpow_mul_one_add_cpow_Ioi c₀ ha hz)
    ((by fun_prop : Measurable fun t : ℝ =>
      cexp (-(z * t)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ c₀ *
        log (1 + (t : ℂ))).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) c hc => ?_))
    (TauCeti.integrableOn_rpow_mul_one_add_rpow_mul_exp (c₀.re + 1) (by linarith) hz)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) c _ => ?_))
  · exact key.2.differentiableAt
  · have hlog : ‖log (1 + (t : ℂ))‖ ≤ t := by
      rw [one_add_ofReal_eq, ← ofReal_log (by linarith), norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)]
    have hc : c.re ≤ c₀.re + 1 := by linarith [(abs_lt.mp (abs_re_sub_lt_of_mem_ball hc)).2]
    rw [norm_mul, norm_laplaceIntegrand _ _ _ ht, add_sub_cancel_right]
    have hpow : t ^ a.re = t ^ (a.re - 1) * t := by
      rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
    have hrc : (1 + t) ^ c.re ≤ (1 + t) ^ (c₀.re + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hc
    rw [hpow]
    calc t ^ (a.re - 1) * (1 + t) ^ c.re * Real.exp (-(z.re * t)) * ‖log (1 + (t : ℂ))‖
        ≤ t ^ (a.re - 1) * (1 + t) ^ (c₀.re + 1) * Real.exp (-(z.re * t)) * t := by gcongr
      _ = _ := by ring
  · have h1t0 : (1 + (t : ℂ)) ≠ 0 := by
      rw [one_add_ofReal_eq]
      exact ofReal_ne_zero.mpr (by linarith)
    have hQ := (hasDerivAt_id' c).const_cpow (c := 1 + (t : ℂ)) (Or.inl h1t0)
    convert hQ.const_mul (cexp (-(z * t)) * (t : ℂ) ^ (a - 1)) using 1
    ring

/-! ### The behaviour at `z = 0` -/

/-- For `0 < Re a` and `Re (a + c) < 0`, `L(a, c, x) → Γ(a) Γ(−c − a) / Γ(−c)` as `x ↓ 0`: the
limit is the Beta integral `∫₀^∞ t^{a−1} (1 + t)^c dt`. -/
private theorem tendsto_laplaceU_nhdsGT_zero {a c : ℂ} (ha : 0 < a.re) (hac : (a + c).re < 0) :
    Tendsto (fun x : ℝ => laplaceU a c x) (𝓝[>] 0)
      (𝓝 (Gamma a * Gamma (-c - a) / Gamma (-c))) := by
  have hM := hasMellin_one_add_cpow_neg (s := a) (a := -c) ha
    (by rw [add_re] at hac; simp; linarith)
  simp only [neg_neg] at hM
  rw [← hM.2, mellin]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => ‖(t : ℂ) ^ (a - 1) • (1 + (t : ℂ)) ^ c‖)
    (Eventually.of_forall fun x => (by fun_prop : Measurable fun t : ℝ =>
      cexp (-((x : ℂ) * t)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ c).aestronglyMeasurable) ?_
    hM.1.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) => ?_)
    rw [mul_assoc, norm_mul, smul_eq_mul, norm_exp]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, Left.neg_nonpos_iff]
    positivity
  · refine Eventually.of_forall fun t => ?_
    have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) ((by fun_prop : Continuous
      fun x : ℝ => cexp (-((x : ℂ) * t)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ c).tendsto 0)
    simpa using h

/-- For `0 < Re a` and `0 < Re (a + c + 1)`, `∫₀^∞ e^{−s} s^a (x + s)^c ds → Γ(a + c + 1)` as
`x ↓ 0`, by dominated convergence. -/
private theorem tendsto_integral_exp_neg_mul_cpow_mul_add_cpow {a c : ℂ} (ha : 0 < a.re)
    (hb : 0 < (a + c + 1).re) :
    Tendsto
      (fun x : ℝ => ∫ s : ℝ in Ioi 0, cexp (-(s : ℂ)) * (s : ℂ) ^ a * ((x + s : ℝ) : ℂ) ^ c)
      (𝓝[>] 0) (𝓝 (Gamma (a + c + 1))) := by
  have hbr : (a + c + 1).re - 1 = a.re + c.re := by rw [add_re, add_re, one_re]; ring
  rw [Gamma_eq_integral hb, GammaIntegral]
  have hcongr : ∫ s : ℝ in Ioi 0, ((Real.exp (-s) : ℝ) : ℂ) * (s : ℂ) ^ (a + c + 1 - 1) =
      ∫ s : ℝ in Ioi 0, cexp (-(s : ℂ)) * (s : ℂ) ^ a * (((0 : ℝ) + s : ℝ) : ℂ) ^ c := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    rw [zero_add, show a + c + 1 - 1 = a + c by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hs.ne'), ofReal_exp, ofReal_neg, mul_assoc]
  rw [hcongr]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ => Real.exp (-s) * s ^ ((a + c + 1).re - 1) +
      s ^ ((a.re + 1) - 1) * (1 + s) ^ c.re * Real.exp (-(1 * s)))
    (Eventually.of_forall fun x => (by fun_prop : Measurable fun s : ℝ =>
      cexp (-(s : ℂ)) * (s : ℂ) ^ a * ((x + s : ℝ) : ℂ) ^ c).aestronglyMeasurable) ?_
    ((Real.GammaIntegral_convergent hb).add
      (TauCeti.integrableOn_rpow_mul_one_add_rpow_mul_exp c.re (by linarith) one_pos)) ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with x ⟨hx0, hx1⟩
    refine (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun s (hs : 0 < s) => ?_)
    rw [norm_mul, norm_mul, norm_exp, norm_cpow_eq_rpow_re_of_pos hs,
      norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re, ofReal_re, hbr, add_sub_cancel_right,
      Real.rpow_add hs, one_mul]
    -- `(x + s)^{Re c} ≤ s^{Re c} + (1 + s)^{Re c}` for `0 < x < 1`, whatever the sign of `Re c`
    have hxs : (x + s) ^ c.re ≤ s ^ c.re + (1 + s) ^ c.re := by
      rcases le_total c.re 0 with hc | hc
      · exact (Real.rpow_le_rpow_of_nonpos hs (by linarith) hc).trans
          (le_add_of_nonneg_right (by positivity))
      · exact (Real.rpow_le_rpow (by linarith) (by linarith) hc).trans
          (le_add_of_nonneg_left (by positivity))
    calc Real.exp (-s) * s ^ a.re * (x + s) ^ c.re
        ≤ Real.exp (-s) * s ^ a.re * (s ^ c.re + (1 + s) ^ c.re) := by gcongr
      _ = _ := by ring
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun s (hs : 0 < s) => ?_)
    have hcont : ContinuousAt (fun x : ℝ => ((x + s : ℝ) : ℂ) ^ c) 0 :=
      ContinuousAt.cpow (by fun_prop) continuousAt_const
        (by rw [zero_add]; exact ofReal_mem_slitPlane.mpr hs)
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (hcont.const_mul (cexp (-(s : ℂ)) * (s : ℂ) ^ a)).tendsto

/-- For `0 < Re a` and `0 < Re (a + c + 1)`, `x^{a+c+1} L(a + 1, c, x) → Γ(a + c + 1)` as
`x ↓ 0`. -/
private theorem tendsto_cpow_mul_laplaceU_nhdsGT_zero {a c : ℂ} (ha : 0 < a.re)
    (hb : 0 < (a + c + 1).re) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ (a + c + 1) * laplaceU (a + 1) c x) (𝓝[>] 0)
      (𝓝 (Gamma (a + c + 1))) :=
  (tendsto_integral_exp_neg_mul_cpow_mul_add_cpow ha hb).congr'
    (eventually_nhdsWithin_of_forall fun _ hx => by
      simpa only [laplaceU, add_sub_cancel_right] using
        (TauCeti.cpow_mul_integral_exp_neg_mul_mul_cpow_mul_one_add_cpow_Ioi a c hx).symm)

/-- An entire function of `z`, evaluated along the positive reals, tends to its value at `0`. -/
private theorem tendsto_ofReal_nhdsGT_zero_of_analyticAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    Tendsto (fun x : ℝ => f x) (𝓝[>] 0) (𝓝 (f 0)) := by
  have h : ContinuousAt (fun x : ℝ => f x) 0 :=
    ContinuousAt.comp_of_eq hf.continuousAt continuous_ofReal.continuousAt ofReal_zero
  exact tendsto_nhdsWithin_of_tendsto_nhds h.tendsto

/-! ### The regularized pair at `z = 0` -/

/-- For `Re b < 1`, `c₁ 𝐌(a, b, x) + c₂ x^{1−b} 𝐌(a − b + 1, 2 − b, x) → c₁ / Γ(b)` as `x ↓ 0`. -/
private theorem tendsto_kummer_pair_nhdsGT_zero {a b : ℂ} (c₁ c₂ : ℂ) (hb : b.re < 1) :
    Tendsto (fun x : ℝ => c₁ * regularizedHGFun {a} {b} x +
      c₂ * ((x : ℂ) ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} x)) (𝓝[>] 0)
      (𝓝 (c₁ * (Gamma b)⁻¹)) := by
  have hM := tendsto_ofReal_nhdsGT_zero_of_analyticAt
    (analyticAt_regularizedHGFun_of_card_le (a := {a}) (b := {b}) (by simp) 0)
  have hN := tendsto_ofReal_nhdsGT_zero_of_analyticAt
    (analyticAt_regularizedHGFun_of_card_le (a := {a - b + 1}) (b := {2 - b}) (by simp) 0)
  have hV := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
    (tendsto_ofReal_cpow_nhds_zero (s := 1 - b) (by rw [sub_re, one_re]; linarith))
  simpa [regularizedHGFun_zero, regularizedHGFunCoeff_singleton_zero] using
    (hM.const_mul c₁).add ((hV.mul hN).const_mul c₂)

/-- For `0 < Re b < 1`, `x^b ∂_x [c₁ 𝐌(a, b, x) + c₂ x^{1−b} 𝐌(a − b + 1, 2 − b, x)]` tends to
`c₂ / Γ(1 − b)` as `x ↓ 0`. -/
private theorem tendsto_cpow_mul_deriv_kummer_pair_nhdsGT_zero {a b : ℂ} (c₁ c₂ : ℂ)
    (hb0 : 0 < b.re) (hb1 : b.re < 1) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ b * deriv (fun w => c₁ * regularizedHGFun {a} {b} w +
      c₂ * (w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w)) x) (𝓝[>] 0)
      (𝓝 (c₂ * (Gamma (1 - b))⁻¹)) := by
  set M := regularizedHGFun {a} {b}
  set N := regularizedHGFun {a - b + 1} {2 - b}
  have hMa : ∀ w, AnalyticAt ℂ M w := analyticAt_regularizedHGFun_of_card_le (by simp)
  have hNa : ∀ w, AnalyticAt ℂ N w := analyticAt_regularizedHGFun_of_card_le (by simp)
  -- the derivative of the pair, multiplied by `x^b`
  have hpt : ∀ x : ℝ, 0 < x → (x : ℂ) ^ b * deriv (fun w => c₁ * M w + c₂ * (w ^ (1 - b) * N w)) x =
      c₁ * ((x : ℂ) ^ b * deriv M x) + c₂ * ((1 - b) * N x + x * deriv N x) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hpow : HasDerivAt (fun w : ℂ => w ^ (1 - b)) ((1 - b) * (x : ℂ) ^ (1 - b - 1)) x :=
      (hasStrictDerivAt_cpow_const (ofReal_mem_slitPlane.mpr hx)).hasDerivAt
    have hd : HasDerivAt (fun w => c₁ * M w + c₂ * (w ^ (1 - b) * N w))
        (c₁ * deriv M x + c₂ * ((1 - b) * (x : ℂ) ^ (1 - b - 1) * N x + x ^ (1 - b) * deriv N x))
        x := (((hMa x).differentiableAt.hasDerivAt).const_mul c₁).add
      ((hpow.mul (hNa x).differentiableAt.hasDerivAt).const_mul c₂)
    have h1 : (x : ℂ) ^ b * (x : ℂ) ^ (1 - b - 1) = 1 := by
      rw [show 1 - b - 1 = -b by ring, cpow_neg,
        mul_inv_cancel₀ (cpow_ne_zero_iff.mpr (Or.inl hx0))]
    have h2 : (x : ℂ) ^ b * (x : ℂ) ^ (1 - b) = x := by
      rw [← cpow_add _ _ hx0, add_sub_cancel, cpow_one]
    rw [hd.deriv]
    linear_combination (c₂ * (1 - b) * N x) * h1 + (c₂ * deriv N x) * h2
  have hlim := ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_ofReal_cpow_nhds_zero hb0)).mul
    (tendsto_ofReal_nhdsGT_zero_of_analyticAt (hMa 0).deriv)).const_mul c₁ |>.add
    ((((tendsto_ofReal_nhdsGT_zero_of_analyticAt (hNa 0)).const_mul (1 - b)).add
    (tendsto_nhdsWithin_of_tendsto_nhds (continuous_ofReal.tendsto' 0 0 ofReal_zero) |>.mul
    (tendsto_ofReal_nhdsGT_zero_of_analyticAt (hNa 0).deriv))).const_mul c₂)
  have h1b : 1 - b ≠ 0 := ne_zero_of_re_pos (by rw [sub_re, one_re]; linarith)
  have hΓ : (1 - b) * (Gamma (2 - b))⁻¹ = (Gamma (1 - b))⁻¹ := by
    rw [show 2 - b = (1 - b) + 1 by ring, Gamma_add_one _ h1b, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ h1b, one_mul]
  refine (hlim.congr' (eventually_nhdsWithin_of_forall fun x hx => (hpt x hx).symm)).trans ?_
  simp only [zero_mul, zero_add, mul_zero, add_zero, regularizedHGFun_zero,
    regularizedHGFunCoeff_singleton_zero, N, hΓ]
  exact le_rfl

/-! ### The Laplace integral -/

/-- The Laplace integral solves Kummer's equation `z w'' + (b − z) w' − a w = 0` on the right
half-plane, with `w = L(a, b − a − 1, ·)`. -/
private theorem laplaceU_kummerEquation {a b z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    z * deriv^[2] (laplaceU a (b - a - 1)) z + (b - z) * deriv (laplaceU a (b - a - 1)) z -
      a * laplaceU a (b - a - 1) z = 0 := by
  rw [iterate_deriv_two_laplaceU _ ha hz, deriv_laplaceU _ ha hz]
  linear_combination laplaceU_recurrence (b - a - 1) ha hz

/-- DLMF 13.4.4 in the strip `0 < Re b < 1`, where the coefficients of the Laplace integral in
the regularized pair are read off at `z = 0`. -/
private theorem laplaceU_eq_Gamma_mul_kummerU_of_re_mem_Ioo {a b z : ℂ} (ha : 0 < a.re)
    (hb0 : 0 < b.re) (hb1 : b.re < 1) (hz : 0 < z.re) :
    laplaceU a (b - a - 1) z = Gamma a * kummerU a b z := by
  have hH : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hbZ : ∀ n : ℤ, b ≠ n := by
    rintro n rfl
    rw [intCast_re] at hb0 hb1
    have h0 : (0 : ℤ) < n := by exact_mod_cast hb0
    have h1 : n < 1 := by exact_mod_cast hb1
    omega
  obtain ⟨c₁, c₂, hpair⟩ := hH.exists_eq_mul_add_mul_of_kummerEquation hbZ
    (convex_halfSpace_re_gt 0).isPreconnected (fun w hw => mem_slitPlane_iff.mpr (Or.inl hw))
    (fun w hw => (hasDerivAt_laplaceU _ ha hw).differentiableAt.differentiableWithinAt)
    (fun w hw => laplaceU_kummerEquation ha hw)
  have hmem : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ {w : ℂ | 0 < w.re} := fun x hx => by simpa using hx
  -- the coefficient `c₁`, from the value at `0`
  have h₁ : Gamma a * Gamma (1 - b) / Gamma (a - b + 1) = c₁ * (Gamma b)⁻¹ := by
    have hL := tendsto_laplaceU_nhdsGT_zero (c := b - a - 1) ha (by
      rw [show a + (b - a - 1) = b - 1 by ring, sub_re, one_re]; linarith)
    rw [show -(b - a - 1) - a = 1 - b by ring, show -(b - a - 1) = a - b + 1 by ring] at hL
    exact tendsto_nhds_unique (hL.congr' (eventually_nhdsWithin_of_forall fun (x : ℝ) hx =>
      hpair x (hmem x hx))) (tendsto_kummer_pair_nhdsGT_zero c₁ c₂ hb1)
  -- the coefficient `c₂`, from the derivative at `0`
  have h₂ : Gamma b = -(c₂ * (Gamma (1 - b))⁻¹) := by
    have hL := tendsto_cpow_mul_laplaceU_nhdsGT_zero (c := b - a - 1) ha (by
      rw [show a + (b - a - 1) + 1 = b by ring]; exact hb0)
    rw [show a + (b - a - 1) + 1 = b by ring] at hL
    refine tendsto_nhds_unique (hL.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_))
      (tendsto_cpow_mul_deriv_kummer_pair_nhdsGT_zero (a := a) c₁ c₂ hb0 hb1).neg
    have hx := hmem x hx
    rw [← (Filter.eventuallyEq_of_mem (hH.mem_nhds hx) hpair).deriv_eq,
      deriv_laplaceU _ ha hx, mul_neg, neg_neg]
  -- the coefficients are those of Tricomi's bracket
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hz
  have hΓa := Gamma_ne_zero_of_re_pos ha
  have hΓb := Gamma_ne_zero_of_re_pos hb0
  have hΓ1b : Gamma (1 - b) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [sub_re, one_re]; linarith)
  have hΓab : Gamma (a - b + 1) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by rw [add_re, sub_re, one_re]; linarith)
  have hc₁ : c₁ = Gamma b * Gamma a * Gamma (1 - b) / Gamma (a - b + 1) := by
    field_simp at h₁ ⊢
    linear_combination -h₁
  have hc₂ : c₂ = -(Gamma b * Gamma (1 - b)) := by
    field_simp at h₂
    linear_combination h₂
  rw [hpair z hz, kummerU_def, kummerULog_eq_div_sin a hbZ, kummerUBracket_def, exp_log hz0,
    mul_comm (1 - b) (log z), ← cpow_def_of_ne_zero hz0, ← Gamma_mul_Gamma_one_sub, hc₁, hc₂]
  field_simp
  ring

/-- **The Laplace integral of Tricomi's function** (DLMF 13.4.4): for `0 < Re a` and `0 < Re z`,
`U(a, b, z) = Γ(a)⁻¹ ∫₀^∞ e^{−zt} t^{a−1} (1 + t)^{b−a−1} dt`, for every `b`. -/
theorem kummerU_eq_integral {a b z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    kummerU a b z = (Gamma a)⁻¹ *
      ∫ t : ℝ in Ioi 0, cexp (-(z * t)) * (t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (b - a - 1) := by
  -- both sides are entire in `b`, and they agree on the strip `0 < Re b < 1`
  have hf : AnalyticOnNhd ℂ (fun b => laplaceU a (b - a - 1) z) univ := fun b _ =>
    ((differentiable_laplaceU_middle ha hz).comp (f := fun b : ℂ => b - a - 1)
      (by fun_prop)).analyticAt b
  have hg : AnalyticOnNhd ℂ (fun b => Gamma a * kummerU a b z) univ := fun b _ =>
    ((differentiable_kummerU_left z).comp ((differentiable_const a).prodMk differentiable_id)
      |>.const_mul (Gamma a)).analyticAt b
  have hstrip : {b : ℂ | 0 < b.re ∧ b.re < 1} ∈ 𝓝 (1 / 2 : ℂ) :=
    ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re
      continuous_const)).mem_nhds (by norm_num)
  have h := congrFun (hf.eq_of_eventuallyEq hg (Filter.eventuallyEq_of_mem hstrip
    fun b hb => laplaceU_eq_Gamma_mul_kummerU_of_re_mem_Ioo ha hb.1 hb.2 hz)) b
  unfold laplaceU at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos ha), one_mul]

/-- **The Laplace integral of Tricomi's function along a rotated ray.** For `Re a > 0`, `|θ| < π`
and `|Im w + θ| < π/2`, `U(a, b, e^w) = Γ(a)⁻¹ ∫ e^{−e^w t} t^{a−1} (1 + t)^{b−a−1} dt`, where the
integral is taken along the ray from `0` to `∞ e^{iθ}` and the left side is the continuation of
`U(a, b, ·)` to the logarithmic plane. For `θ = 0` this is DLMF 13.4.4. -/
theorem kummerULog_eq_inv_Gamma_mul_rayLaplace {a b w : ℂ} (ha : 0 < a.re) {θ : ℝ} (hθ : |θ| < π)
    (hw : |w.im + θ| < π / 2) :
    kummerULog a b w = (Gamma a)⁻¹ *
      TauCeti.rayLaplace (fun t => t ^ (a - 1) * (1 + t) ^ (b - a - 1)) θ w := by
  set S : Set ℂ := {u | |u.im + θ| < π / 2} with hS
  have hSo : IsOpen S := by
    simpa [preimage, hS] using
      (TauCeti.isOpen_setOf_abs_im_lt (π / 2)).preimage
        (continuous_id.add (continuous_const (y := (θ * I : ℂ))))
  have hSc : IsPreconnected S := by
    simpa [preimage, hS] using
      ((TauCeti.convex_setOf_abs_im_lt (π / 2)).translate_preimage_left (θ * I)).isPreconnected
  -- both sides are holomorphic on the strip, and they agree where it meets `|Im u| < π/2`
  have hL : AnalyticOnNhd ℂ (kummerULog a b) S :=
    DifferentiableOn.analyticOnNhd (by fun_prop) hSo
  have hR : AnalyticOnNhd ℂ (fun u => (Gamma a)⁻¹ *
      TauCeti.rayLaplace (fun t => t ^ (a - 1) * (1 + t) ^ (b - a - 1)) θ u) S :=
    ((differentiableOn_rayLaplace_cpow_mul_one_add_cpow a (b - a - 1) θ).const_mul _).analyticOnNhd
      hSo
  have hθ2 : |θ / 2| < π / 2 := by
    rw [abs_div, abs_two]
    linarith
  have hu₀ : (-(θ / 2 : ℝ) * I : ℂ) ∈ S := by
    simp only [hS, mem_ofPred_eq]
    convert hθ2 using 2
    simp
    ring
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR hSc hu₀ ?_ hw
  have h0 : ∀ᶠ u in 𝓝 (-(θ / 2 : ℝ) * I : ℂ), |u.im| < π / 2 :=
    (TauCeti.isOpen_setOf_abs_im_lt (π / 2)).mem_nhds (by simpa [abs_div] using hθ2)
  filter_upwards [h0, hSo.mem_nhds hu₀] with u hu huS
  obtain ⟨hu₁, hu₂⟩ := abs_lt.1 hu
  rw [eqOn_rayLaplace_cpow_mul_one_add_cpow a (b - a - 1) hθ (θ' := 0) (by simp [Real.pi_pos])
      ⟨huS, by simpa using hu⟩, TauCeti.rayLaplace_zero_angle,
    ← kummerU_exp a b (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    kummerU_eq_integral ha (re_exp_pos_of_abs_im_lt hu)]
  simp only [smul_eq_mul, mul_assoc]

/-- For `Re a > 0` and `z` in the slit plane, Tricomi's function satisfies
`U(a, b, z) = z^{1−b} / Γ(a) ∫₀^∞ t^{a−1} e^{−t} (t + z)^{b−a−1} dt`. -/
theorem kummerU_eq_cpow_mul_integral {a b z : ℂ} (ha : 0 < a.re) (hz : z ∈ slitPlane) :
    kummerU a b z = z ^ (1 - b) / Gamma a *
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * cexp (-t) * ((t : ℂ) + z) ^ (b - a - 1) := by
  have hd := TauCeti.differentiableOn_integral_mul_ofReal_add_cpow
    (g := fun t ↦ (t : ℂ) ^ (a - 1) * cexp (-t)) one_mem_slitPlane
    ((TauCeti.integrableOn_cpow_mul_cexp_neg_mul_add_cpow_iff (b - a - 1)
      one_mem_slitPlane).2 (by simp [ha]))
  have hp : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (1 - b)) slitPlane :=
    differentiableOn_id.cpow_const fun _ hw ↦ hw
  refine (analyticOnNhd_kummerU a b).eqOn_slitPlane_of_ofReal_pos_eq
    (((hp.div_const (Gamma a)).mul hd).analyticOnNhd isOpen_slitPlane) ?_ hz
  intro x hx
  have h := TauCeti.cpow_mul_integral_exp_neg_mul_mul_cpow_mul_one_add_cpow_Ioi
    (a - 1) (b - a - 1) hx
  rw [show a - 1 + (b - a - 1) + 1 = -(1 - b) by ring, cpow_neg] at h
  simp only [ofReal_add, add_comm (x : ℂ) _] at h
  simp only [Pi.mul_apply]
  simp_rw [mul_comm (_ ^ (a - 1)) (cexp (-_))]
  rw [kummerU_eq_integral ha (by simpa using hx), ← h]
  have hx' : (x : ℂ) ^ (1 - b) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr hx.ne'))
  field_simp

end Complex
