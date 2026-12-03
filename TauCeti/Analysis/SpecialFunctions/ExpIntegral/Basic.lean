/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.LegendreFraction

/-!
# The generalized exponential integral

The generalized exponential integral `E_p(z) = z^{p−1} Γ(1 − p, z)` (DLMF 8.19.1) is defined
here for all complex `p` and `z` from the principal upper incomplete Gamma function
`Complex.upperIncompleteGamma` and the principal power. On `Complex.slitPlane` it is the
principal branch; at `z = 0` the definition gives the junk value `0`. Its
continuation to the logarithmic plane is `TauCeti.expIntegralELog p w = e^{(p−1)w} Γ(1 − p, e^w)`,
built from `Complex.upperIncompleteGammaLog`.

## Main definitions

* `TauCeti.expIntegralE p z`: the generalized exponential integral `E_p(z)`.
* `TauCeti.expIntegralELog p w`: `E_p(e^w)` on the logarithmic plane.

## Main results

* `TauCeti.analyticOnNhd_expIntegralE`, `TauCeti.differentiable_expIntegralE_left`: `E_p` is
  holomorphic on the slit plane, and entire in `p` for each `z` in the slit plane;
* `TauCeti.differentiable_expIntegralELog`, `TauCeti.differentiable_expIntegralELog_left`:
  `expIntegralELog` is entire in `w` and in `p`;
* `TauCeti.expIntegralELog_log`, `TauCeti.expIntegralELog_ofReal`: on the principal sheet
  `expIntegralELog p (log z) = E_p(z)`, and `expIntegralELog p x = E_p(eˣ)` for real `x`;
* `TauCeti.expIntegralE_eq_cpow_mul_integral`: DLMF 8.19.2, the integral along the horizontal ray
  from `z`;
* `TauCeti.cpow_one_sub_mul_expIntegralE`: `z^{1−p} E_p(z) = Γ(1 − p, z)` for `z ≠ 0`, the
  identity behind the terminant function of DLMF 8.22.1;
* `TauCeti.expIntegralE_eq_integral`: DLMF 8.19.3, `E_p(z) = ∫₁^∞ e^{−zt} t^{−p} dt` for
  `Re z > 0`;
* `TauCeti.expIntegralE_eq_mul_integral_div_one_add`: DLMF 8.19.4 (equivalently 2.11.5),
  `E_p(z) = z^{p−1} e^{−z} Γ(p)⁻¹ ∫₀^∞ t^{p−1} e^{−zt} (1 + t)⁻¹ dt` for `Re z > 0`, `Re p > 0`;
* `TauCeti.expIntegralE_zero_left`, `TauCeti.expIntegralE_one_left`,
  `TauCeti.expIntegralE_zero_right`, `TauCeti.expIntegralELog_zero_left`: `E₀(z) = e^{−z}/z`,
  `E₁(z) = Γ(0, z)`, the junk value `E_p(0) = 0`, and
  `expIntegralELog 0 w = e^{−w} e^{−e^w}`.

## Implementation notes

DLMF 8.19.3 is the rotated Kummer-Laplace representation
`Complex.kummerLaplace_zero_eq_cpow_neg_mul_exp_mul_upperIncompleteGamma` of `Γ(1 − p, z)` on the
right half-plane, shifted from `(0, ∞)` to `(1, ∞)`. DLMF 8.19.4 writes `(1 + t)⁻¹` as
`∫₀^∞ e^{−(1+t)s} ds`, exchanges the two integrals, and evaluates the inner one with the Gamma
integral `Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos` with complex rate `z + s`.

## References

* NIST Digital Library of Mathematical Functions, §8.19, <https://dlmf.nist.gov/8.19>, and
  equations 2.11.5 and 8.22.1.

The definitions and the statements follow the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), files `DLMF/Confluent/Basic/ExponentialIntegrals.lean`
(`expIntegralE`) and `DLMF/IncompleteGamma/ExponentialIntegral/RepresentationsAndContinuation.lean`
(`genExpIntEOnLog`, `expIntegralE_horizontal_integral`, `expIntegralE_laplace_complex`,
`expIntegralE_stieltjes`); the proofs are new, since there `Γ(a, z)` is built from Kummer's `U`.
-/

public section

noncomputable section

open Complex MeasureTheory Set

namespace TauCeti

/-- The generalized exponential integral `E_p(z) = z^{p−1} Γ(1 − p, z)` (DLMF 8.19.1), with the
principal power and the principal upper incomplete Gamma function. On the cut `(−∞, 0]` the value
is junk; in particular `E_p(0) = 0`. -/
def expIntegralE (p z : ℂ) : ℂ :=
  z ^ (p - 1) * upperIncompleteGamma (1 - p) z

/-- The defining formula `E_p(z) = z^{p−1} Γ(1 − p, z)`. -/
theorem expIntegralE_def (p z : ℂ) :
    expIntegralE p z = z ^ (p - 1) * upperIncompleteGamma (1 - p) z := (rfl)

/-- The generalized exponential integral on the logarithmic plane,
`E_p(e^w) = e^{(p−1)w} Γ(1 − p, e^w)`, with `Γ(1 − p, e^w)` the continuation
`Complex.upperIncompleteGammaLog` from the positive real axis. -/
def expIntegralELog (p w : ℂ) : ℂ :=
  cexp ((p - 1) * w) * upperIncompleteGammaLog (1 - p) w

/-- The defining formula `expIntegralELog p w = e^{(p−1)w} Γ_log(1 − p, w)`. -/
theorem expIntegralELog_def (p w : ℂ) :
    expIntegralELog p w = cexp ((p - 1) * w) * upperIncompleteGammaLog (1 - p) w := (rfl)

/-! ### Special values -/

/-- `E₀(z) = e^{−z}/z`; at `z = 0` both sides are `0`. -/
@[simp]
theorem expIntegralE_zero_left (z : ℂ) : expIntegralE 0 z = cexp (-z) / z := by
  rw [expIntegralE_def, zero_sub, sub_zero, upperIncompleteGamma_one_left, cpow_neg_one,
    div_eq_inv_mul]

/-- `E₁(z) = Γ(0, z)`. -/
@[simp]
theorem expIntegralE_one_left (z : ℂ) : expIntegralE 1 z = upperIncompleteGamma 0 z := by
  simp [expIntegralE_def]

/-- The junk value of the definition at the origin: `E_p(0) = 0` for every `p`. For `p ≠ 1` the
factor `0^{p−1}` vanishes; for `p = 1` the ray integral `∫₀^∞ t⁻¹ e^{−t} dt` of `Γ(0, 0)`
diverges. DLMF's value `E_p(0) = 1/(p − 1)` for `Re p > 1` is the limit along the slit plane, not
this value. -/
@[simp]
theorem expIntegralE_zero_right (p : ℂ) : expIntegralE p 0 = 0 := by
  rcases ne_or_eq p 1 with hp | rfl
  · rw [expIntegralE_def, zero_cpow (sub_ne_zero.2 hp), zero_mul]
  rw [expIntegralE_one_left, upperIncompleteGamma_def, integral_undef, mul_zero]
  -- `t⁻¹ e^{−t} ≥ e^{−1} t⁻¹` on `(0, 1]`, and `t⁻¹` is not integrable there
  intro h
  replace h : IntegrableOn (fun t : ℝ => ((0 : ℂ) + t) ^ ((0 : ℂ) - 1) * cexp (-(t : ℂ)))
    (Ioi 0) := h
  refine (intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1)).not.2 (by simp) ?_
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ((h.mono_set Ioc_subset_Ioi_self).norm.const_mul (Real.exp 1)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, ht1⟩
  rw [zero_add, zero_sub, cpow_neg_one, norm_mul, norm_inv, norm_inv, norm_real, norm_exp,
    neg_re, ofReal_re, Real.norm_of_nonneg ht0.le, mul_left_comm, ← Real.exp_add]
  exact le_mul_of_one_le_right (inv_nonneg.2 ht0.le) (Real.one_le_exp (by linarith))

/-- `E₀(e^w) = e^{−w} e^{−e^w}` on the whole logarithmic plane. -/
@[simp]
theorem expIntegralELog_zero_left (w : ℂ) :
    expIntegralELog 0 w = cexp (-w) * cexp (-cexp w) := by
  simp [expIntegralELog_def]

/-! ### The principal sheet -/

/-- On the principal sheet, `expIntegralELog p (log z) = E_p(z)` for `z` in the slit plane. -/
theorem expIntegralELog_log (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    expIntegralELog p (log z) = expIntegralE p z := by
  rw [expIntegralELog_def, upperIncompleteGammaLog_log hz, expIntegralE_def,
    cpow_def_of_ne_zero (slitPlane_ne_zero hz), mul_comm (log z)]

/-- On the real axis of the logarithmic plane, `expIntegralELog p x = E_p(eˣ)`. -/
@[simp]
theorem expIntegralELog_ofReal (p : ℂ) (x : ℝ) :
    expIntegralELog p x = expIntegralE p (Real.exp x) := by
  have h := expIntegralELog_log p (ofReal_mem_slitPlane.2 (Real.exp_pos x))
  rwa [← ofReal_log (Real.exp_pos x).le, Real.log_exp] at h

/-! ### Holomorphy -/

/-- `E_p` is holomorphic on the slit plane, for every `p`. -/
theorem analyticOnNhd_expIntegralE (p : ℂ) : AnalyticOnNhd ℂ (expIntegralE p) slitPlane :=
  fun z hz => (analyticAt_id.cpow analyticAt_const hz).mul
    (analyticOnNhd_upperIncompleteGamma (1 - p) z hz)

/-- `p ↦ E_p(z)` is entire, for every `z` in the slit plane. -/
theorem differentiable_expIntegralE_left {z : ℂ} (hz : z ∈ slitPlane) :
    Differentiable ℂ fun p => expIntegralE p z :=
  fun p => ((differentiableAt_id.sub_const 1).const_cpow (Or.inl (slitPlane_ne_zero hz))).mul
    ((differentiable_upperIncompleteGamma_left hz).comp (differentiable_id.const_sub 1) p)

/-- `w ↦ expIntegralELog p w` is entire, for every `p`. -/
theorem differentiable_expIntegralELog (p : ℂ) : Differentiable ℂ (expIntegralELog p) :=
  ((differentiable_id.const_mul _).cexp).mul (differentiable_upperIncompleteGammaLog _)

/-- `p ↦ expIntegralELog p w` is entire, for every `w`. -/
theorem differentiable_expIntegralELog_left (w : ℂ) :
    Differentiable ℂ fun p => expIntegralELog p w :=
  (((differentiable_id.sub_const 1).mul_const w).cexp).mul
    ((differentiable_upperIncompleteGammaLog_left w).comp (differentiable_id.const_sub 1))

/-! ### Integral representations -/

/-- **DLMF 8.19.2**: `E_p(z) = z^{p−1} ∫₀^∞ e^{−(z+t)} (z + t)^{−p} dt`, the integral along the
horizontal ray from `z`. It holds for all `z`, as an identity of the definitions; the integral
converges for `z` in the slit plane. -/
theorem expIntegralE_eq_cpow_mul_integral (p z : ℂ) :
    expIntegralE p z =
      z ^ (p - 1) * ∫ t in Ioi (0 : ℝ), cexp (-(z + t)) / (z + t) ^ p := by
  rw [expIntegralE_def, upperIncompleteGamma_eq_integral, sub_sub_cancel_left]
  simp_rw [cpow_neg, div_eq_inv_mul]

/-- `z^{1−p} E_p(z) = Γ(1 − p, z)` for `z ≠ 0`. Multiplied by `Γ(p)`, this is the identity
`Γ(p) z^{1−p} E_p(z) = Γ(p) Γ(1 − p, z)` that defines the terminant function (DLMF 8.22.1). -/
theorem cpow_one_sub_mul_expIntegralE (p : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (1 - p) * expIntegralE p z = upperIncompleteGamma (1 - p) z := by
  rw [expIntegralE_def, ← mul_assoc, ← cpow_add _ _ hz, sub_add_sub_cancel', sub_self, cpow_zero,
    one_mul]

/-- **DLMF 8.19.3**: `E_p(z) = ∫₁^∞ e^{−zt} t^{−p} dt` for `Re z > 0`. -/
theorem expIntegralE_eq_integral (p : ℂ) {z : ℂ} (hz : 0 < z.re) :
    expIntegralE p z = ∫ t in Ioi (1 : ℝ), cexp (-(z * t)) / (t : ℂ) ^ p := by
  have h := kummerLaplace_zero_eq_cpow_neg_mul_exp_mul_upperIncompleteGamma (1 - p)
    (z := z) (Or.inl hz)
  rw [kummerLaplace_eq_integral_of_re_pos 0 _ hz, neg_sub, sub_sub_cancel_left] at h
  have hshift : (∫ t in Ioi (1 : ℝ), cexp (-(z * t)) / (t : ℂ) ^ p) =
      ∫ t in Ioi (0 : ℝ), cexp (-(z * ((1 + t : ℝ) : ℂ))) / ((1 + t : ℝ) : ℂ) ^ p := by
    simpa only [preimage_const_add_Ioi, sub_self] using
      ((measurePreserving_add_left volume (1 : ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.addLeft (1 : ℝ)).measurableEmbedding
        (fun t : ℝ => cexp (-(z * t)) / (t : ℂ) ^ p) (Ioi 1)).symm
  have he : cexp (-z) * cexp z = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [hshift, expIntegralE_def]
  calc z ^ (p - 1) * upperIncompleteGamma (1 - p) z
      = cexp (-z) * (z ^ (p - 1) * cexp z * upperIncompleteGamma (1 - p) z) := by
        linear_combination (-(z ^ (p - 1) * upperIncompleteGamma (1 - p) z)) * he
    _ = _ := by
        rw [← h, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [ofReal_add, ofReal_one, mul_one_add, neg_add, Complex.exp_add, pow_zero, mul_one,
          cpow_neg, div_eq_mul_inv, neg_mul]
        ring

/-- The integrand of the double integral behind DLMF 8.19.4,
`(s, t) ↦ e^{−s} t^{p−1} e^{−(z+s)t}`, is integrable on `(0, ∞)²` for `Re p > 0`, `Re z > 0`. -/
private theorem integrable_exp_mul_cpow_mul_exp {p z : ℂ} (hp : 0 < p.re) (hz : 0 < z.re) :
    Integrable (Function.uncurry fun s t : ℝ =>
        cexp (-(s : ℂ)) * ((t : ℂ) ^ (p - 1) * cexp (-((z + s) * t))))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hs : IntegrableOn (fun s : ℝ => cexp (-(s : ℂ))) (Ioi 0) := by
    simpa using integrableOn_exp_mul_complex_Ioi (a := -1) (by norm_num) 0
  refine (hs.norm.mul_prod (integrableOn_cpow_mul_exp_neg_mul_Ioi hp hz).norm).mono'
    (by fun_prop) ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with ⟨s, t⟩ hq
  obtain ⟨hs₀, ht₀⟩ := hq
  simp only [Function.uncurry_apply_pair, norm_mul, norm_exp]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (norm_nonneg _)) (Real.exp_pos _).le
  simp only [neg_re, mul_re, add_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_le_neg_iff]
  nlinarith [mem_Ioi.1 hs₀, mem_Ioi.1 ht₀]

/-- **DLMF 8.19.4**: for `Re z > 0` and `Re p > 0`,
`E_p(z) = z^{p−1} e^{−z} Γ(p)⁻¹ ∫₀^∞ t^{p−1} e^{−zt} (1 + t)⁻¹ dt`. This is also DLMF 2.11.5. -/
theorem expIntegralE_eq_mul_integral_div_one_add {p z : ℂ} (hp : 0 < p.re) (hz : 0 < z.re) :
    expIntegralE p z = z ^ (p - 1) * cexp (-z) / Gamma p *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(z * t)) / (1 + t) := by
  have hzs (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : 0 < (z + s).re := by
    simpa using add_pos hz (mem_Ioi.1 hs)
  have hswap := integral_integral_swap (integrable_exp_mul_cpow_mul_exp hp hz)
  -- the inner integral over `t` is a Gamma integral with complex rate `z + s`
  have hleft : (∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
      cexp (-(s : ℂ)) * ((t : ℂ) ^ (p - 1) * cexp (-((z + s) * t)))) =
      Gamma p * (cexp z * upperIncompleteGamma (1 - p) z) := by
    rw [upperIncompleteGamma_def, sub_sub_cancel_left, ← mul_assoc (cexp z), ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hp (hzs s hs)]
    ring
  -- the inner integral over `s` is `(1 + t)⁻¹`
  have hright : (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
      cexp (-(s : ℂ)) * ((t : ℂ) ^ (p - 1) * cexp (-((z + s) * t)))) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(z * t)) / (1 + t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h1t : (1 + t : ℂ) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_add, ofReal_ne_zero]
      linarith [mem_Ioi.1 ht]
    have hexp := integral_exp_mul_complex_Ioi (a := -(1 + t : ℂ))
      (by simpa using (by linarith [mem_Ioi.1 ht] : -(1 + t) < 0)) 0
    rw [ofReal_zero, mul_zero, Complex.exp_zero] at hexp
    calc (∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ)) * ((t : ℂ) ^ (p - 1) * cexp (-((z + s) * t))))
        = (t : ℂ) ^ (p - 1) * cexp (-(z * t)) * ∫ s in Ioi (0 : ℝ), cexp (-(1 + t : ℂ) * s) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
          have h : -(s : ℂ) + -((z + s) * t) = -(z * t) + -(1 + t : ℂ) * s := by ring
          rw [mul_left_comm, ← Complex.exp_add, h, Complex.exp_add]
          ring
      _ = _ := by rw [hexp]; field_simp
  rw [hleft, hright] at hswap
  rw [← hswap, expIntegralE_def]
  have hΓ := Gamma_ne_zero_of_re_pos hp
  have he : cexp (-z) * cexp z = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  field_simp
  linear_combination (-(z ^ (p - 1) * upperIncompleteGamma (1 - p) z)) * he

end TauCeti
