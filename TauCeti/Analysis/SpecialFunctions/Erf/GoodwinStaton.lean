/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Dawson.Basic
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Ei
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Analysis.SpecialFunctions.Pow.ParametricIntegral
import TauCeti.NumberTheory.Harmonic.GammaDeriv

/-!
# The Goodwin–Staton integral

The Goodwin–Staton integral is

$$
G(z) = \int_0^\infty \frac{e^{-t^2}}{t + z}\, dt
$$

(DLMF 7.2.12). The integral converges absolutely for `z` in the slit plane, that is, off the closed
negative real axis. This file proves that `G` is holomorphic there and satisfies
`G'(z) = √π - 1 / z - 2 z G(z)`, and that `G(conj z) = conj (G z)`.

Dawson's integral `F` satisfies `F' = 1 - 2 z F`, and with the entire exponential integral `Ein` the
differential equation has the explicit solution
`√π F(z) - e^{-z²} (2 log z + γ - Ein(-z²)) / 2`. It is `G`, since both sides behave like
`-log x - γ / 2` as `x → 0⁺`. For `z = x > 0` this is
`G(x) = √π F(x) - e^{-x²} Ei(x²) / 2` (DLMF 7.5.13).

## Main declarations

* `TauCeti.goodwinStaton`: the Goodwin–Staton integral `G`.
* `TauCeti.integrableOn_goodwinStaton_integrand`: absolute convergence on the slit plane.
* `TauCeti.hasDerivAt_goodwinStaton`, `TauCeti.differentiableOn_goodwinStaton`:
  `G'(z) = √π - 1 / z - 2 z G(z)`, and `G` is holomorphic on the slit plane.
* `TauCeti.goodwinStaton_conj`: `G(conj z) = conj (G z)`.
* `TauCeti.goodwinStaton_ofReal`: the real integral representation for real arguments.
* `TauCeti.tendsto_goodwinStaton_add_log`: `G(x) + log x → -γ / 2` as `x → 0⁺`.
* `TauCeti.goodwinStaton_eq_dawson_sub_expIntegralEin`:
  `G` in terms of Dawson's integral and `Ein`, on the slit plane.
* `TauCeti.goodwinStaton_ofReal_eq_dawson_sub_expIntegralEi`:
  `G(x)` in terms of Dawson's integral and `Ei(x²)`, for `x > 0`.
* `TauCeti.tendsto_mul_goodwinStaton_atTop`: `x G(x) → √π / 2` as `x → ∞`.

## References

* NIST *Digital Library of Mathematical Functions*, 7.2.12 and 7.5.13, https://dlmf.nist.gov/7.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 2,
  Exercise 4.4, p. 44.
* B. Braams, [lean-DLMF](https://github.com/bjbraams/lean-DLMF),
  `DLMF/ErrorFunctions/Integrals/GaussianAndCauchy.lean`, formalizes the intermediate
  logarithmic identity and the real Dawson formula via Cauchy integral boundary values.
  Here we use an independent differential-equation proof on the slit plane.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate NNReal Real Topology

namespace TauCeti

/-- The **Goodwin–Staton integral** `G(z) = ∫₀^∞ e^{-t²} / (t + z) dt` (DLMF 7.2.12), for `z` in the
slit plane. -/
def goodwinStaton (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2) / (t + z)

/-- The defining integral of `goodwinStaton`. -/
theorem goodwinStaton_def (z : ℂ) :
    goodwinStaton z = ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2) / (t + z) := (rfl)

/-! ### Convergence, derivative and conjugation -/

private theorem integrableOn_goodwinStaton_integrand_pow {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2) / (t + z) ^ n) (Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2)) (Ioi 0) := by
    simpa [ofReal_exp] using
      ((integrable_exp_neg_mul_sq one_pos).ofReal (𝕜 := ℂ)).integrableOn (s := Ioi 0)
  have h := integrableOn_mul_ofReal_add_cpow_of_re_le
    (g := fun t ↦ cexp (-(t : ℂ) ^ 2)) (s₁ := 0) (s₂ := -(n : ℂ)) hz hz
    (by simp) (μ := volume) (by simpa using hg)
  simpa only [cpow_neg, cpow_natCast, div_eq_mul_inv] using h

/-- The integral defining `G(z)` converges absolutely for `z` in the slit plane. -/
theorem integrableOn_goodwinStaton_integrand {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2) / (t + z)) (Ioi 0) := by
  simpa only [pow_one] using integrableOn_goodwinStaton_integrand_pow hz 1

-- Differentiation under the integral sign.
private theorem hasDerivAt_goodwinStaton_integral {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt goodwinStaton (∫ t in Ioi (0 : ℝ), -(cexp (-(t : ℂ) ^ 2) / (t + z) ^ 2)) z := by
  have h := hasDerivAt_integral_div_ofReal_add_pow (g := fun t ↦ cexp (-(t : ℂ) ^ 2))
    (μ := volume) hz (k := 1) (by simpa using integrableOn_goodwinStaton_integrand hz)
  unfold goodwinStaton
  simpa only [pow_one, one_add_one_eq_two, Nat.cast_one, neg_mul, one_mul, integral_neg] using h

/-- `G'(z) = √π - 1 / z - 2 z G(z)` on the slit plane. -/
theorem hasDerivAt_goodwinStaton {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt goodwinStaton (√π - 1 / z - 2 * z * goodwinStaton z) z := by
  have hne (t : ℝ) (ht : 0 ≤ t) : (t : ℂ) + z ≠ 0 :=
    slitPlane_ne_zero (ofReal_add_mem_slitPlane hz ht)
  have hgauss : IntegrableOn (fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2)) (Ioi 0) := by
    simpa only [pow_zero, div_one] using integrableOn_goodwinStaton_integrand_pow hz 0
  have h₁ := integrableOn_goodwinStaton_integrand hz
  have h₂ := integrableOn_goodwinStaton_integrand_pow hz 2
  -- integrate the derivative of `e^{-t²} / (t + z)` over `(0, ∞)`
  have hderiv (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2) / (t + z))
        (-(cexp (-(t : ℂ) ^ 2) / (t + z) ^ 2) - (2 * cexp (-(t : ℂ) ^ 2) -
          2 * z * (cexp (-(t : ℂ) ^ 2) / (t + z)))) t := by
    have h := ((hasDerivAt_pow 2 (t : ℂ)).fun_neg.cexp.fun_div
      ((hasDerivAt_id' (t : ℂ)).add_const z) (hne t ht)).comp_ofReal
    convert h using 1
    have := hne t ht
    field_simp
    ring
  have h₂' : IntegrableOn (fun t : ℝ ↦ -(cexp (-(t : ℂ) ^ 2) / (t + z) ^ 2)) (Ioi 0) := h₂.neg
  have h₃ : IntegrableOn (fun t : ℝ ↦ 2 * cexp (-(t : ℂ) ^ 2) -
      2 * z * (cexp (-(t : ℂ) ^ 2) / (t + z))) (Ioi 0) :=
    (hgauss.const_mul 2).sub (h₁.const_mul (2 * z))
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (h₂'.sub h₃)
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t ht ↦ hderiv t (le_of_lt ht))
      (h₂'.sub h₃) h₁)
  rw [integral_sub h₂' h₃, integral_sub (hgauss.const_mul 2) (h₁.const_mul (2 * z)),
    integral_const_mul, integral_const_mul, integral_cexp_neg_sq_Ioi, ← goodwinStaton_def] at hint
  convert hasDerivAt_goodwinStaton_integral hz using 1
  simp only [ofReal_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, Complex.exp_zero] at hint
  linear_combination -hint

/-- `G` is holomorphic on the slit plane. -/
theorem differentiableOn_goodwinStaton : DifferentiableOn ℂ goodwinStaton slitPlane :=
  fun _ hz ↦ (hasDerivAt_goodwinStaton hz).differentiableAt.differentiableWithinAt

/-- `G(conj z) = conj (G z)`. -/
@[simp]
theorem goodwinStaton_conj (z : ℂ) : goodwinStaton (conj z) = conj (goodwinStaton z) := by
  rw [goodwinStaton_def, goodwinStaton_def, ← integral_conj]
  congr 1 with t
  simp only [map_div₀, map_add, conj_ofReal, ← exp_conj, map_neg, map_pow]

/-! ### Behaviour at the origin -/

/-- At real arguments, the Goodwin–Staton integral is a real integral. -/
theorem goodwinStaton_ofReal (x : ℝ) :
    goodwinStaton x = (∫ t in Ioi (0 : ℝ), rexp (-t ^ 2) / (t + x) : ℝ) := by
  rw [goodwinStaton_def, ← integral_complex_ofReal]
  simp only [ofReal_div, ofReal_exp, ofReal_neg, ofReal_pow, ofReal_add]

/-- The real part of the Goodwin–Staton integral at a real argument. -/
theorem goodwinStaton_ofReal_re (x : ℝ) :
    (goodwinStaton x).re = ∫ t in Ioi (0 : ℝ), rexp (-t ^ 2) / (t + x) := by
  rw [goodwinStaton_ofReal, ofReal_re]

/-- The Goodwin–Staton integral is real on the real axis. -/
@[simp] theorem goodwinStaton_ofReal_im (x : ℝ) : (goodwinStaton x).im = 0 := by
  rw [goodwinStaton_ofReal, ofReal_im]

-- A bound of `2 t e^{-t²} log (t + x)` that does not depend on `x ∈ (0, 1]`.
private theorem norm_mul_log_add_le {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (hx1 : x ≤ 1) :
    ‖2 * t * rexp (-t ^ 2) * Real.log (t + x)‖ ≤
      ‖2 * t * rexp (-t ^ 2) * Real.log t‖ + 2 * (t ^ 2 * rexp (-t ^ 2)) := by
  have hlog : |Real.log (t + x)| ≤ |Real.log t| + t := by
    have h₁ : Real.log t ≤ Real.log (t + x) := Real.log_le_log ht (by linarith)
    have h₂ : Real.log (t + x) ≤ t + x - 1 := Real.log_le_sub_one_of_pos (by positivity)
    exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log t)], by linarith [abs_nonneg (Real.log t)]⟩
  have hc : 0 ≤ 2 * t * rexp (-t ^ 2) := by positivity
  rw [norm_mul, norm_mul _ (Real.log t), Real.norm_of_nonneg hc, Real.norm_eq_abs,
    Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hlog hc]

private theorem integrableOn_bound :
    IntegrableOn (fun t : ℝ ↦ ‖2 * t * rexp (-t ^ 2) * Real.log t‖ + 2 * (t ^ 2 * rexp (-t ^ 2)))
      (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ ↦ 2 * t * rexp (-t ^ 2) * Real.log t) (Ioi 0) := by
    simpa only [mul_assoc, IntegrableOn] using integrableOn_mul_exp_neg_sq_mul_log.const_mul 2
  exact h.norm.add
    (by simpa using ((integrableOn_Ioi_pow_mul_exp_neg_mul_sq_iff 2).2 one_pos).const_mul 2)

-- Integration by parts moves the singularity of `G(x)` at `x = 0` to `-log x`.
private theorem goodwinStaton_ofReal_add_log {x : ℝ} (hx : 0 < x) :
    goodwinStaton x + Real.log x =
      (∫ t in Ioi (0 : ℝ), 2 * t * rexp (-t ^ 2) * Real.log (t + x) : ℝ) := by
  have hderiv (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun t ↦ rexp (-t ^ 2) * Real.log (t + x))
        (rexp (-t ^ 2) / (t + x) - 2 * t * rexp (-t ^ 2) * Real.log (t + x)) t := by
    have hne : t + x ≠ 0 := (add_pos_of_nonneg_of_pos ht hx).ne'
    convert (hasDerivAt_pow 2 t).fun_neg.exp.fun_mul (((hasDerivAt_id' t).add_const x).log hne)
      using 1
    ring
  have h₁ : IntegrableOn (fun t : ℝ ↦ rexp (-t ^ 2) / (t + x)) (Ioi 0) := by
    apply (IntegrableOn.iff_ofReal (𝕜 := ℂ)).mpr
    change IntegrableOn (fun t : ℝ ↦ ((rexp (-t ^ 2) / (t + x) : ℝ) : ℂ)) (Ioi 0)
    simp only [ofReal_div, ofReal_exp, ofReal_neg, ofReal_pow, ofReal_add]
    exact integrableOn_goodwinStaton_integrand (ofReal_mem_slitPlane.2 hx)
  have hlog := integrableOn_Ioi_pow_mul_exp_neg_sq_mul_log_add x
  have h₂ : IntegrableOn (fun t : ℝ ↦ 2 * t * rexp (-t ^ 2) * Real.log (t + x)) (Ioi 0) := by
    simpa only [IntegrableOn, pow_one, mul_assoc] using (hlog 1).const_mul 2
  have h₃ : IntegrableOn (fun t : ℝ ↦ rexp (-t ^ 2) * Real.log (t + x)) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using hlog 0
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (h₁.sub h₂)
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t ht ↦ hderiv t (le_of_lt ht))
      (h₁.sub h₂) h₃)
  rw [integral_sub h₁ h₂] at hint
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero,
    zero_add, one_mul, zero_sub] at hint
  rw [goodwinStaton_ofReal, ← ofReal_add]
  congr 1
  linarith

/-- `G(x) + log x → -γ / 2` as `x → 0⁺`, where `γ` is the Euler–Mascheroni constant. -/
theorem tendsto_goodwinStaton_add_log :
    Tendsto (fun x : ℝ ↦ goodwinStaton x + Real.log x) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant / 2)) := by
  have h : Tendsto (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), 2 * t * rexp (-t ^ 2) * Real.log (t + x))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), 2 * t * rexp (-t ^ 2) * Real.log t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun x ↦ by fun_prop) ?_
      integrableOn_bound ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦ ?_))
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with x hx
      exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦
        norm_mul_log_add_le ht hx.1 hx.2)
    · have hc : ContinuousAt (fun x : ℝ ↦ 2 * t * rexp (-t ^ 2) * Real.log (t + x)) 0 :=
        continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log
          (by simpa using (mem_Ioi.1 ht).ne'))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hγ : ∫ t in Ioi (0 : ℝ), 2 * t * rexp (-t ^ 2) * Real.log t =
      -Real.eulerMascheroniConstant / 2 := by
    rw [eulerMascheroniConstant_eq_neg_integral_mul_exp_neg_sq_mul_log]
    simp only [mul_assoc, integral_const_mul]
    ring
  rw [hγ] at h
  have h' := (continuous_ofReal.tendsto _).comp h
  push_cast at h'
  refine h'.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  exact (goodwinStaton_ofReal_add_log hx).symm

/-! ### The relation to Dawson's integral and the exponential integral -/

-- The difference in the Dawson identity, multiplied by `e^{z²}`.
private def goodwinStatonDiff (z : ℂ) : ℂ :=
  cexp (z ^ 2) * (goodwinStaton z - √π * dawson z) +
    (2 * log z + Real.eulerMascheroniConstant - expIntegralEin (-z ^ 2)) / 2

private theorem hasDerivAt_goodwinStatonDiff {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt goodwinStatonDiff 0 z := by
  have hz₀ := slitPlane_ne_zero hz
  have h₁ := (hasDerivAt_goodwinStaton hz).fun_sub ((hasDerivAt_dawson z).const_mul (√π : ℂ))
  have h₂ := (hasDerivAt_pow 2 z).cexp.fun_mul h₁
  have h₃ := (hasDerivAt_expIntegralEin (neg_ne_zero.2 (pow_ne_zero 2 hz₀))).comp z
    (hasDerivAt_pow 2 z).fun_neg
  have h₄ := ((((hasDerivAt_id' z).clog hz).const_mul 2).add_const
    (Real.eulerMascheroniConstant : ℂ)).fun_sub h₃
  refine (h₂.fun_add (h₄.div_const 2)).congr_deriv ?_
  rw [neg_neg]
  field_simp
  ring

private theorem tendsto_goodwinStatonDiff :
    Tendsto (fun x : ℝ ↦ goodwinStatonDiff x) (𝓝[>] 0) (𝓝 0) := by
  have hc {f : ℂ → ℂ} (hf : Continuous f) : Tendsto (fun x : ℝ ↦ f x) (𝓝[>] 0) (𝓝 (f 0)) := by
    simpa [Function.comp_def] using
      ((hf.comp continuous_ofReal).tendsto 0).mono_left nhdsWithin_le_nhds
  have hexp := hc (f := fun z ↦ cexp (z ^ 2)) (by fun_prop)
  have hdaw := hc (f := fun z ↦ cexp (z ^ 2) * (√π * dawson z))
    ((by fun_prop : Continuous fun z : ℂ ↦ cexp (z ^ 2)).mul
      (differentiable_dawson.continuous.const_mul _))
  have hEin := hc (f := fun z ↦ (Real.eulerMascheroniConstant - expIntegralEin (-z ^ 2)) / 2)
    ((continuous_const.sub (differentiable_expIntegralEin.continuous.comp
      (by fun_prop))).div_const 2)
  have h := (((hexp.mul tendsto_goodwinStaton_add_log).sub hdaw).add hEin).add
    ((continuous_ofReal.tendsto _).comp Real.tendsto_one_sub_exp_sq_mul_log)
  refine (h.congr' ?_).trans_eq ?_
  · filter_upwards [eventually_mem_nhdsWithin] with x hx
    rw [goodwinStatonDiff, ← ofReal_log (le_of_lt hx), Function.comp_apply]
    push_cast
    ring
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.exp_zero,
      one_mul, dawson_zero, mul_zero, sub_zero, neg_zero, expIntegralEin_zero, ofReal_zero,
      add_zero, nhds_eq_nhds_iff]
    ring

/-- On the slit plane, `G(z) = √π F(z) - e^{-z²} (2 log z + γ - Ein(-z²)) / 2`, where `F` is
Dawson's integral and `Ein` is the entire exponential integral. -/
theorem goodwinStaton_eq_dawson_sub_expIntegralEin {z : ℂ} (hz : z ∈ slitPlane) :
    goodwinStaton z = √π * dawson z - cexp (-z ^ 2) / 2 *
      (2 * log z + Real.eulerMascheroniConstant - expIntegralEin (-z ^ 2)) := by
  have hconst (w : ℂ) (hw : w ∈ slitPlane) : goodwinStatonDiff w = goodwinStatonDiff 1 :=
    isOpen_slitPlane.is_const_of_deriv_eq_zero
      (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
      (fun v hv ↦ (hasDerivAt_goodwinStatonDiff hv).differentiableAt.differentiableWithinAt)
      (fun v hv ↦ (hasDerivAt_goodwinStatonDiff hv).deriv) hw one_mem_slitPlane
  have h₁ : goodwinStatonDiff 1 = 0 := tendsto_nhds_unique
    (f := fun x : ℝ ↦ goodwinStatonDiff x) (tendsto_const_nhds.congr'
      (eventually_mem_nhdsWithin.mono fun x hx ↦ (hconst x (ofReal_mem_slitPlane.2 hx)).symm))
    tendsto_goodwinStatonDiff
  have h := (hconst z hz).trans h₁
  rw [goodwinStatonDiff] at h
  have hexp : cexp (-z ^ 2) * cexp (z ^ 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination cexp (-z ^ 2) * h - (goodwinStaton z - √π * dawson z) * hexp

/-- **DLMF 7.5.13**: `G(x) = √π F(x) - e^{-x²} Ei(x²) / 2` for `x > 0`, where `F` is Dawson's
integral. -/
theorem goodwinStaton_ofReal_eq_dawson_sub_expIntegralEi {x : ℝ} (hx : 0 < x) :
    goodwinStaton x = √π * dawson x - rexp (-x ^ 2) / 2 * Real.expIntegralEi (x ^ 2) := by
  rw [goodwinStaton_eq_dawson_sub_expIntegralEin (ofReal_mem_slitPlane.2 hx),
    Real.ofReal_expIntegralEi, Real.log_pow, ← ofReal_log hx.le]
  push_cast
  ring

/-- `x G(x) → √π / 2` as `x → ∞`. -/
theorem tendsto_mul_goodwinStaton_atTop :
    Tendsto (fun x : ℝ ↦ x * goodwinStaton x) atTop (𝓝 (√π / 2)) := by
  rw [← integral_cexp_neg_sq_Ioi]
  simp only [goodwinStaton_def, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ rexp (-t ^ 2))
    (.of_forall fun x ↦ Measurable.aestronglyMeasurable (by fun_prop)) ?_
    (by simpa only [IntegrableOn, neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq one_pos).integrableOn (s := Ioi 0))
    (.of_forall fun t ↦ ?_)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦ ?_)
    have ht' := mem_Ioi.1 ht
    rw [mul_div_left_comm, norm_mul, ← ofReal_pow, ← ofReal_neg, ← ofReal_exp, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← ofReal_add, ← ofReal_div, norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le ((div_le_one (by positivity)).2 (by linarith))
  · have h : Tendsto (fun x : ℝ ↦ x / (t + x)) atTop (𝓝 1) := by
      simpa only [add_zero, add_comm t] using tendsto_add_div_add_atTop (0 : ℝ) t
    have h' := ((continuous_ofReal.tendsto _).comp h).const_mul (cexp (-(t : ℂ) ^ 2))
    rw [ofReal_one, mul_one] at h'
    refine h'.congr fun x ↦ ?_
    rw [Function.comp_apply]
    push_cast
    ring

end TauCeti
