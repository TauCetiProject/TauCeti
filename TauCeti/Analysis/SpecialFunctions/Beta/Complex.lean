/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Rational.Mellin
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Euler's second beta integral with complex parameters

For parameters `a`, `b` with positive real parts and a positive real shift `x`, the
kernel `t ^ (a - 1) * (x + t) ^ (-(a + b))` is absolutely integrable on the positive
half-line. Its integral is `Gamma a * Gamma b / Gamma (a + b) * x ^ (-b)`.
All complex powers use the principal branch. In the beta integrals their bases are positive
real numbers; the Stieltjes section below also takes the principal power `z ^ (-α)` of a
complex `z` in the slit plane.

The unit-shift case is already supplied by `Complex.hasMellin_one_add_cpow_neg`.
Scaling gives the arbitrary positive shift. These formulas supply the model integrals
for expansions of Stieltjes transforms.

On `(0, 1) × ℝ`, a Beta kernel `t ^ (u y - 1) * (1 - t) ^ (v y - 1)` whose exponent functions
`u, v : ℝ → ℂ` are measurable with constant positive real parts `u₀, v₀` combines with any
integrable function `g : ℝ → ℂ` into a product-integrable kernel
`Complex.integrable_beta_mul_profile`, justifying Fubini swaps in Beta-weighted vertical
integrals.

For `0 < α < 1` the Stieltjes transform of `t ^ (-α)` is
`∫₀^∞ t ^ (-α) (t + z)⁻¹ dt = π / sin (π α) * z ^ (-α)` for every `z` in the slit plane
(`Complex.integral_cpow_neg_mul_inv_add`). For positive real `z` this is Euler's integral
`B(1 - α, α) = π / sin (π α)` after scaling; both sides are holomorphic in `z` on the slit plane,
so the identity theorem extends it there.

## Main results

* `Complex.integrableOn_cpow_mul_add_cpow`: absolute integrability on `(0, ∞)` of the shifted
  complex beta kernel `t ^ (a - 1) * (x + t) ^ (-(a + b))`.
* `Complex.integral_cpow_mul_add_cpow`: evaluation of the shifted complex beta integral (DLMF
  2.6.4).
* `Complex.integrableOn_Ioo_sub_cpow_mul_sub_cpow`: absolute integrability on `(c, w)` of the
  complex beta kernel `(v - c) ^ (a - 1) * (w - v) ^ (b - 1)`.
* `Complex.integrableOn_cpow_mul_abs_add_cpow`: absolute integrability on `(0, ∞)` of
  `t ^ (a - 1) * |t + γ| ^ (-b)` for `0 < Re a < Re b < 1` and `γ ≠ 0`, where the shift may put
  a weak singularity inside the half-line.
* `Complex.integrable_beta_mul_profile`: product integrability on `(0, 1) × ℝ` of
  `t ^ (u y - 1) * (1 - t) ^ (v y - 1) * g y` when `Re (u y) = u₀ > 0`, `Re (v y) = v₀ > 0`,
  and `g` is integrable on `ℝ`.
* `Complex.integral_cpow_neg_mul_inv_add`: the Stieltjes transform of `t ^ (-α)` on the slit plane.
* `Complex.integral_cpow_neg_mul_div_one_add_mul`: the Mellin transform
  `∫₀^∞ t ^ (-z) x / (1 + t x) dt = π / sin (π z) * x ^ z` for `0 < Re z < 1` and `x ≥ 0`.
* `Complex.integrableOn_cpow_neg_mul_div_one_add_mul`: the integrability of its integrand
  `t ↦ t ^ (-z) x / (1 + t x)` on `(0, ∞)`.
* `Complex.integral_pow_mul_one_sub_pow`: Euler's beta integral at natural exponents,
  `∫₀¹ tᵖ (1 - t)^q dt = p! q! / (p + q + 1)!`.
* `Complex.integral_sub_cpow_mul_sub_cpow`: Euler's beta integral for `u < x`,
  `Re a > 0` and `Re b > 0`,
  `∫_u^x (t - u) ^ (a - 1) (x - t) ^ (b - 1) dt = Γ(a) Γ(b) / Γ(a + b) (x - u) ^ (a + b - 1)`.

## References

* NIST Digital Library of Mathematical Functions, §2.6(i), equation (2.6.4),
  <https://dlmf.nist.gov/2.6.E4>.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Complex

private lemma betaKernel_scale (a b : ℂ) {x t : ℝ} (hx : 0 < x) :
    ((x * t : ℝ) : ℂ) ^ (a - 1) * ((x + x * t : ℝ) : ℂ) ^ (-(a + b)) =
      (x : ℂ) ^ (-b - 1) * ((t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (-(a + b))) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hfactor : x + x * t = x * (1 + t) := by ring
  have harg (z : ℂ) : (x : ℂ).arg + z.arg ∈ Ioc (-Real.pi) Real.pi := by
    simpa only [arg_ofReal_of_nonneg hx.le, zero_add] using
      (mem_Ioc.mpr ⟨neg_pi_lt_arg z, arg_le_pi z⟩)
  rw [hfactor, ofReal_mul, ofReal_mul, mul_cpow (harg _) _, mul_cpow (harg _) _,
    ofReal_add, ofReal_one]
  calc
    _ = ((x : ℂ) ^ (a - 1) * (x : ℂ) ^ (-(a + b))) *
        ((t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (-(a + b))) := by ring
    _ = _ := by
      rw [← cpow_add _ _ hx0]
      congr 2
      ring

/-- The shifted complex beta kernel is absolutely integrable on the positive half-line.
Both endpoint conditions are encoded by the positive real parts of the parameters. -/
theorem integrableOn_cpow_mul_add_cpow {a b : ℂ} {x : ℝ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * ((x + t : ℝ) : ℂ) ^ (-(a + b)))
      (Ioi 0) := by
  have hm := hasMellin_one_add_cpow_neg (s := a) (a := a + b) ha (by simp; linarith)
  have hi : IntegrableOn (fun t : ℝ =>
      (x : ℂ) ^ (-b - 1) * ((t : ℂ) ^ (a - 1) * (1 + (t : ℂ)) ^ (-(a + b))))
      (Ioi 0) := by
    simpa only [MellinConvergent, smul_eq_mul, mul_left_comm] using
      hm.1.const_smul ((x : ℂ) ^ (-b - 1))
  have hs := IntegrableOn.congr_fun hi
    (fun t _ => (betaKernel_scale a b hx).symm) measurableSet_Ioi
  simpa only [mul_zero] using
    (integrableOn_Ioi_comp_mul_left_iff _ 0 hx).mp hs

/-- The Beta-type model integral with positive real shift and complex exponents
(DLMF 2.6.4), using principal complex powers. -/
theorem integral_cpow_mul_add_cpow {a b : ℂ} {x : ℝ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * ((x + t : ℝ) : ℂ) ^ (-(a + b))) =
      Gamma a * Gamma b / Gamma (a + b) * (x : ℂ) ^ (-b) := by
  have hscale := integral_comp_mul_left_Ioi'
    (fun t : ℝ => (t : ℂ) ^ (a - 1) * ((x + t : ℝ) : ℂ) ^ (-(a + b))) 0 hx
  rw [mul_zero] at hscale
  rw [← hscale, setIntegral_congr_fun measurableSet_Ioi
    (fun (t : ℝ) _ => betaKernel_scale a b hx (t := t)),
    integral_const_mul, real_smul]
  have hm := (hasMellin_one_add_cpow_neg (s := a) (a := a + b) ha (by simp; linarith)).2
  simp only [mellin, smul_eq_mul, add_sub_cancel_left] at hm
  rw [hm]
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  calc
    _ = (Gamma a * Gamma b / Gamma (a + b)) *
        ((x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (-b - 1)) := by rw [cpow_one]; ring
    _ = _ := by rw [← cpow_add _ _ hx0]; congr 2; ring

/-- The complex beta kernel `(v - c) ^ (a - 1) * (w - v) ^ (b - 1)` is absolutely integrable on
`(c, w)` when both parameters have positive real part. Its norm is the real beta kernel at the
real parts, `TauCeti.integrableOn_Ioo_sub_rpow_mul_sub_rpow`. -/
theorem integrableOn_Ioo_sub_cpow_mul_sub_cpow {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (c w : ℝ) :
    IntegrableOn (fun v : ℝ ↦ ((v - c : ℝ) : ℂ) ^ (a - 1) * ((w - v : ℝ) : ℂ) ^ (b - 1))
      (Ioo c w) := by
  refine (TauCeti.integrableOn_Ioo_sub_rpow_mul_sub_rpow ha hb c w).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (sub_pos.2 hv.1),
    norm_cpow_eq_rpow_re_of_pos (sub_pos.2 hv.2), sub_re, sub_re, one_re]

/-- For `0 < Re a < Re b < 1` and `γ ≠ 0`, the kernel `t ^ (a - 1) * |t + γ| ^ (-b)` is absolutely
integrable on the positive half-line: `Re a > 0` controls the endpoint `0`, `Re b < 1` the
singularity at `t = -γ` when `γ < 0`, and `Re a < Re b` the decay at infinity. -/
theorem integrableOn_cpow_mul_abs_add_cpow {a b : ℂ} {γ : ℝ} (ha : 0 < a.re) (hab : a.re < b.re)
    (hb : b.re < 1) (hγ : γ ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * ((|t + γ| : ℝ) : ℂ) ^ (-b)) (Ioi 0) := by
  have hba : 0 < (b - a).re := by simpa using hab
  have h1b : 0 < (1 - b).re := by simpa using hb
  rcases hγ.lt_or_gt with hγ | hγ
  · -- the singularity `t = -γ` lies inside the half-line: split there
    set k := -γ with hk
    have hk0 : 0 < k := by linarith
    rw [← Ioo_union_Ici_eq_Ioi hk0]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_Ioo_sub_cpow_mul_sub_cpow ha h1b 0 k).congr_fun (fun t ht ↦ ?_)
        measurableSet_Ioo
      beta_reduce
      rw [abs_of_neg (by linarith [ht.2] : t + γ < 0), sub_zero, show 1 - b - 1 = -b by ring,
        show -(t + γ) = k - t by rw [hk]; ring]
    · rw [integrableOn_Ici_iff_integrableOn_Ioi, ← zero_add k,
        ← TauCeti.integrableOn_Ioi_comp_add_right_iff]
      refine (integrableOn_cpow_mul_add_cpow h1b hba hk0).congr_fun (fun t (ht : 0 < t) ↦ ?_)
        measurableSet_Ioi
      beta_reduce
      rw [show t + k + γ = t by rw [hk]; ring, abs_of_pos ht]
      ring_nf
  · refine (integrableOn_cpow_mul_add_cpow ha hba hγ).congr_fun (fun t (ht : 0 < t) ↦ ?_)
      measurableSet_Ioi
    rw [abs_of_pos (by linarith : 0 < t + γ), add_comm t γ, add_sub_cancel]

/-- Product integrability on `(0, 1) × ℝ` of a Beta-weighted kernel
`(t, y) ↦ t ^ (u y - 1) * (1 - t) ^ (v y - 1) * g y`, where `u, v : ℝ → ℂ` are measurable with
constant positive real parts `u₀, v₀` and `g : ℝ → ℂ` is integrable on `ℝ`. -/
theorem integrable_beta_mul_profile {u₀ v₀ : ℝ} {u v : ℝ → ℂ} {g : ℝ → ℂ}
    (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_re : ∀ y, (u y).re = u₀) (hv_re : ∀ y, (v y).re = v₀)
    (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) (hg_int : Integrable g) :
    Integrable
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (u p.2 - 1) * (1 - (p.1 : ℂ)) ^ (v p.2 - 1) * g p.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  have hmeas_oo : (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure ℝ) =
      volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    simpa [Measure.volume_eq_prod] using
      Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (Ioo 0 1) univ
  have hφ : Integrable
      (fun t : ℝ ↦ ‖(t : ℂ) ^ ((u₀ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((v₀ : ℂ) - 1)‖)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hb_conv := betaIntegral_convergent (u := u₀) (v := v₀) (by simpa using hu₀)
      (by simpa using hv₀)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hb_conv
    exact (hb_conv.mono_set Ioo_subset_Ioc_self).norm
  have hbeta_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (u p.2 - 1) * (1 - (p.1 : ℂ)) ^ (v p.2 - 1))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      (p.1 : ℂ) ^ (u p.2 - 1) * (1 - (p.1 : ℂ)) ^ (v p.2 - 1)).aestronglyMeasurable
  have hF_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (u p.2 - 1) * (1 - (p.1 : ℂ)) ^ (v p.2 - 1) * g p.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) :=
    hbeta_meas.mul hg_int.aestronglyMeasurable.comp_snd
  refine (hφ.mul_prod hg_int.norm).mono' hF_meas ?_
  rw [hmeas_oo]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with
    ⟨t, y⟩ ⟨⟨ht0, ht1⟩, _⟩
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  rw [← ofReal_one, ← ofReal_sub]
  simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, norm_cpow_eq_rpow_re_of_pos h1t,
    sub_re, ofReal_re, hu_re, hv_re]
  exact le_rfl

-- The elementary and half-integer cases check the normalization and the shift factor.
example {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), ((x + t : ℝ) : ℂ) ^ (-2 : ℂ)) = (x : ℂ)⁻¹ := by
  convert integral_cpow_mul_add_cpow (a := 1) (b := 1) (by norm_num) (by norm_num) hx using 1 <;>
    norm_num [cpow_neg_one, Gamma_nat_eq_factorial]

example :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-(1 / 2) : ℂ) * (1 + (t : ℂ))⁻¹) = (Real.pi : ℂ) := by
  have h := integral_cpow_mul_add_cpow (a := 1 / 2) (b := 1 / 2) (x := 1)
    (by norm_num) (by norm_num) zero_lt_one
  norm_num [cpow_neg_one, Gamma_one_half_eq, ← sq] at h
  convert h using 1
  rw [← cpow_nat_mul]
  norm_num

/-! ### The Stieltjes transform of `t ^ (-α)` -/

section Stieltjes

variable {α : ℝ}

/-- For `0 < α < 1` and `z` in the slit plane, `t ↦ t ^ (-α) (t + z)⁻¹` is integrable on the
positive half-line. -/
theorem integrableOn_cpow_neg_mul_inv_add (hα₀ : 0 < α) (hα₁ : α < 1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-(α : ℂ)) * ((t : ℂ) + z)⁻¹) (Ioi 0) := by
  obtain ⟨c, hc, hcz⟩ := TauCeti.exists_pos_mul_one_add_le_norm_ofReal_add hz
  refine ((TauCeti.integrableOn_rpow_neg_div_add α 1 hα₀ hα₁ one_pos).const_mul c⁻¹).mono' ?_ ?_
  · exact (by fun_prop : Measurable fun t : ℝ ↦
      (t : ℂ) ^ (-(α : ℂ)) * ((t : ℂ) + z)⁻¹).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_mul, norm_inv, norm_cpow_eq_rpow_re_of_pos ht, neg_re, ofReal_re]
    calc t ^ (-α) * ‖(t : ℂ) + z‖⁻¹ ≤ t ^ (-α) * (c * (1 + t))⁻¹ := by
          gcongr
          exact hcz t ht.le
      _ = c⁻¹ * (t ^ (-α) / (t + 1)) := by
          field_simp
          ring

/-- The integral `∫₀^∞ t ^ (-α) (t + z)⁻¹ dt` is holomorphic in `z` on the slit plane. -/
private theorem differentiableOn_integral_cpow_neg_mul_inv_add (hα₀ : 0 < α) (hα₁ : α < 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-(α : ℂ)) * ((t : ℂ) + z)⁻¹)
      slitPlane := by
  intro z₀ hz₀
  -- on a ball around `z₀`, `‖t + w‖ ≥ c (1 + t)` uniformly
  obtain ⟨c, hc, hcz⟩ := TauCeti.exists_pos_forall_mem_ball_mul_one_add_le_norm_add hz₀
  have hlow {w : ℂ} (hw : w ∈ Metric.ball z₀ c) {t : ℝ} (ht : 0 < t) :
      c * (1 + t) ≤ ‖(t : ℂ) + w‖ := by
    have h := hcz w hw ⟨t, ht.le⟩
    rwa [add_comm w] at h
  have hne {w : ℂ} (hw : w ∈ Metric.ball z₀ c) {t : ℝ} (ht : 0 < t) : (t : ℂ) + w ≠ 0 :=
    norm_pos_iff.mp ((mul_pos hc (by linarith)).trans_le (hlow hw ht))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun w t ↦ (t : ℂ) ^ (-(α : ℂ)) * ((t : ℂ) + w)⁻¹)
    (F' := fun w t ↦ (t : ℂ) ^ (-(α : ℂ)) * -(((t : ℂ) + w) ^ 2)⁻¹)
    (bound := fun t ↦ (c ^ 2)⁻¹ * (t ^ (-α) / (t + 1)))
    (Metric.ball_mem_nhds z₀ hc) ?_ (integrableOn_cpow_neg_mul_inv_add hα₀ hα₁ hz₀) ?_ ?_
    ((TauCeti.integrableOn_rpow_neg_div_add α 1 hα₀ hα₁ one_pos).const_mul _)
    ?_).2.differentiableAt.differentiableWithinAt
  · exact Eventually.of_forall fun w ↦ (by fun_prop : Measurable fun t : ℝ ↦
      (t : ℂ) ^ (-(α : ℂ)) * ((t : ℂ) + w)⁻¹).aestronglyMeasurable
  · exact (by fun_prop : Measurable fun t : ℝ ↦
      (t : ℂ) ^ (-(α : ℂ)) * -(((t : ℂ) + z₀) ^ 2)⁻¹).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
    have hl := hlow hw ht
    rw [norm_mul, norm_neg, norm_inv, norm_pow, norm_cpow_eq_rpow_re_of_pos ht, neg_re, ofReal_re]
    have h1 : ((1 + t) ^ 2)⁻¹ ≤ (t + 1)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      nlinarith
    calc t ^ (-α) * (‖(t : ℂ) + w‖ ^ 2)⁻¹ ≤ t ^ (-α) * ((c * (1 + t)) ^ 2)⁻¹ := by
          gcongr
      _ = (c ^ 2)⁻¹ * (t ^ (-α) * ((1 + t) ^ 2)⁻¹) := by rw [mul_pow, mul_inv]; ring
      _ ≤ (c ^ 2)⁻¹ * (t ^ (-α) / (t + 1)) := by
          rw [div_eq_mul_inv]
          gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
    exact ((hasDerivAt_id w).const_add (t : ℂ)).inv (hne hw ht) |>.const_mul _ |>.congr_deriv
      (by simp only [id]; ring)

/-- **The Stieltjes transform of `t ^ (-α)`.** For `0 < α < 1` and `z` in the slit plane,
`∫₀^∞ t ^ (-α) (t + z)⁻¹ dt = π / sin (π α) * z ^ (-α)`, with the principal power. -/
theorem integral_cpow_neg_mul_inv_add (hα₀ : 0 < α) (hα₁ : α < 1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-(α : ℂ)) * ((t : ℂ) + z)⁻¹ =
      ((Real.pi / Real.sin (Real.pi * α) : ℝ) : ℂ) * z ^ (-(α : ℂ)) := by
  -- both sides are holomorphic on the slit plane and agree on the positive reals
  have hreal {x : ℝ} (hx : 0 < x) :
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-(α : ℂ)) * ((t : ℂ) + x)⁻¹ =
        ((Real.pi / Real.sin (Real.pi * α) : ℝ) : ℂ) * (x : ℂ) ^ (-(α : ℂ)) := by
    rw [← ofReal_neg, ← ofReal_cpow hx.le, ← ofReal_mul,
      ← TauCeti.integral_rpow_neg_div_add α x hα₀ hα₁ hx, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [div_eq_mul_inv, ofReal_mul, ofReal_inv, ofReal_add, ofReal_cpow ht.le]
  have hG : DifferentiableOn ℂ
      (fun z : ℂ ↦ ((Real.pi / Real.sin (Real.pi * α) : ℝ) : ℂ) * z ^ (-(α : ℂ))) slitPlane :=
    fun w hw ↦ (differentiableAt_id.cpow_const hw).const_mul _ |>.differentiableWithinAt
  exact ((differentiableOn_integral_cpow_neg_mul_inv_add hα₀ hα₁).analyticOnNhd
    isOpen_slitPlane).eqOn_slitPlane_of_ofReal_pos_eq (hG.analyticOnNhd isOpen_slitPlane)
    (fun x hx ↦ hreal hx) hz

/-- **The Mellin transform of `x / (1 + t x)` in `t`, at a complex exponent.** For
`0 < Re z < 1` and `x ≥ 0`,
`∫ t in Ioi 0, t ^ (-z) * (x / (1 + t x)) = π / sin (π z) * x ^ z`, with principal powers. This is
`TauCeti.integral_rpow_neg_mul_div_one_add_mul` for complex exponents; for `x > 0` it is
`Complex.integral_cpow_mul_add_cpow` at the shift `x⁻¹`, since `x / (1 + t x) = (x⁻¹ + t)⁻¹`. -/
theorem integral_cpow_neg_mul_div_one_add_mul {z : ℂ} (hz : 0 < z.re) (hz1 : z.re < 1) {x : ℝ}
    (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-z) * (x / (1 + t * x)) =
      Real.pi / sin (Real.pi * z) * (x : ℂ) ^ z := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [zero_cpow (ne_of_apply_ne re hz.ne')]
  have harg : arg (x : ℂ) ≠ Real.pi := by simp [arg_ofReal_of_nonneg hx.le, Real.pi_ne_zero.symm]
  -- `Complex.integral_cpow_mul_add_cpow` at `a = 1 - z`, `b = z` and the shift `x⁻¹`.
  have h : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-z) * ((x⁻¹ + t : ℝ) : ℂ) ^ (-1 : ℂ) =
      Real.pi / sin (Real.pi * z) * (x : ℂ) ^ z := by
    simpa [mul_comm (Gamma (1 - z)), Gamma_mul_Gamma_one_sub, inv_cpow _ _ harg, cpow_neg] using
      integral_cpow_mul_add_cpow (a := 1 - z) (b := z) (x := x⁻¹) (by simpa using hz1) hz
        (inv_pos.2 hx)
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [cpow_neg_one]
  push_cast
  field_simp

end Stieltjes

/-! ### Integrability of the Mellin integrand of `x / (1 + t x)` at a complex exponent -/

section FractionalLinear

variable {s : ℂ}

/-- For `x > 0` and `t ≥ 0`, the shifted beta kernel with parameters `1 - s` and `s` at the shift
`x⁻¹` is `t ^ (-s) x / (1 + t x)`. -/
private theorem cpow_sub_one_mul_inv_add_cpow_eq {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    (t : ℂ) ^ (1 - s - 1) * ((x⁻¹ + t : ℝ) : ℂ) ^ (-(1 - s + s)) =
      (t : ℂ) ^ (-s) * (x / (1 + t * x)) := by
  have : (1 + t * x : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + t * x).ne'
  rw [sub_sub_cancel_left, sub_add_cancel, cpow_neg_one]
  push_cast
  field_simp

/-- For `0 < re s < 1` and `x ≥ 0`, `t ↦ t ^ (-s) x / (1 + t x)` is integrable on the positive
half-line. -/
theorem integrableOn_cpow_neg_mul_div_one_add_mul (hs : 0 < s.re) (hs1 : s.re < 1) {x : ℝ}
    (hx : 0 ≤ x) : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s) * (x / (1 + t * x))) (Ioi 0) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  exact (integrableOn_cpow_mul_add_cpow (a := 1 - s) (b := s) (by simpa using hs1) hs
    (inv_pos.2 hx)).congr_fun (fun t (ht : 0 < t) ↦ cpow_sub_one_mul_inv_add_cpow_eq hx ht.le)
    measurableSet_Ioi

end FractionalLinear

/-- Euler's beta integral at natural exponents, with complex values:
`∫₀¹ tᵖ (1 - t)^q dt = p! q! / (p + q + 1)!`. This is the cast to `ℂ` of
`TauCeti.integral_pow_mul_one_sub_pow`. -/
theorem integral_pow_mul_one_sub_pow (p q : ℕ) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ p * (1 - (t : ℂ)) ^ q =
      p.factorial * q.factorial / (p + q + 1).factorial := by
  have h := congrArg ofReal (TauCeti.integral_pow_mul_one_sub_pow p q)
  rw [← intervalIntegral.integral_ofReal] at h
  push_cast at h
  exact h

/-- **Euler's beta integral on an arbitrary interval**, with complex parameters of positive real
part: for `u < x`, the integral of `(t - u) ^ (a - 1) * (x - t) ^ (b - 1)` over `(u, x)` is
`Gamma a * Gamma b / Gamma (a + b) * (x - u) ^ (a + b - 1)`. -/
theorem integral_sub_cpow_mul_sub_cpow {a b : ℂ} {u x : ℝ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hux : u < x) :
    (∫ t in u..x, ((t - u : ℝ) : ℂ) ^ (a - 1) * ((x - t : ℝ) : ℂ) ^ (b - 1)) =
      Gamma a * Gamma b / Gamma (a + b) * ((x - u : ℝ) : ℂ) ^ (a + b - 1) := by
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * (((x - u : ℝ) : ℂ) - t) ^ (b - 1)) (a := u) (b := x) u
  rw [sub_self, betaIntegral_scaled a b (sub_pos.2 hux)] at hshift
  rw [← betaIntegral_eq_Gamma_mul_div a b ha hb, mul_comm, ← hshift]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [ofReal_sub, sub_sub_sub_cancel_right]

end Complex
