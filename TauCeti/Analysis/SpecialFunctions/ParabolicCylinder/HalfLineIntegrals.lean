/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.ParabolicCylinder
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Half-line integrals of Weber's function with an algebraic kernel

For `Re z > 0`, Weber's function `U(a, z)` (`TauCeti.parabolicCylinderU`) has the integral
representations

* `U(a, z) = z e^{−z²/4} / Γ(a/2 + ¼) · ∫₀^∞ t^{a/2−¾} e^{−t} (z² + 2t)^{−a/2−¾} dt` for
  `Re a > −½` (DLMF 12.5.2);
* `U(a, z) = e^{−z²/4} / Γ(a/2 + ¾) · ∫₀^∞ t^{a/2−¼} e^{−t} (z² + 2t)^{−a/2−¼} dt` for
  `Re a > −3/2` (DLMF 12.5.3).

The powers are principal. They are holomorphic in `z` on the half-plane `Re z > 0`, which squares
into the plane slit along the negative real axis.

## Main results

* `TauCeti.integrableOn_cpow_mul_cexp_neg_mul_add_two_mul_cpow_iff`: for `w` in the slit plane and
  every `p`, the integrand `t^s e^{−t} (w + 2t)^p` is integrable on `(0, ∞)` exactly when
  `Re s > −1`. With `w = z²` this covers both formulas.
* `TauCeti.parabolicCylinderU_eq_mul_integral_cpow`: DLMF 12.5.2.
* `TauCeti.parabolicCylinderU_eq_integral_cpow`: DLMF 12.5.3.

## Implementation notes

For `z = x > 0` the formulas are the Laplace integral of Tricomi's function
(`Complex.kummerU_eq_integral`) at `x²/2`, with the lower parameters `½` and `3/2`, after the
substitution `t ↦ 2t/x²`. The integral `∫₀^∞ t^s e^{−t} (w + 2t)^p dt` is holomorphic in `w` on the
slit plane, so the identity theorem extends both formulas to `Re z > 0`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.5(i)](https://dlmf.nist.gov/12.5.i),
  equations 12.5.2 and 12.5.3.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Springer, 1966, §8.1.4, p. 328.

The proofs are adapted from `DLMF/ParabolicCylinder/IntegralTools.lean` and
`DLMF/ParabolicCylinder/Integrals/Representations.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Complex MeasureTheory Set Topology
open scoped Real

namespace TauCeti

/-! ### The integral as a function of the base point -/

/-- Near a point of the slit plane, the integrand `t^s e^{−t} (w + 2t)^p` is bounded, uniformly in
`w`, by an integrable function of `t > 0`. -/
private theorem exists_bound_cpow_mul_cexp_neg_mul_add_two_mul_cpow {s : ℂ} (p : ℂ)
    (hs : -1 < s.re) {w₀ : ℂ} (hw₀ : w₀ ∈ slitPlane) :
    ∃ u ∈ 𝓝 w₀, ∃ bound : ℝ → ℝ, Integrable bound (volume.restrict (Ioi 0)) ∧
      ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ w ∈ u,
        ‖(t : ℂ) ^ s * cexp (-t) * (w + 2 * t) ^ p‖ ≤ bound t := by
  obtain ⟨c, hc, hcw⟩ := exists_pos_forall_mem_ball_mul_one_add_le_norm_add hw₀
  set C := ‖w₀‖ + c + 2
  set K := max (c ^ p.re) (C ^ p.re) * Real.exp (π * |p.im|)
  refine ⟨Metric.ball w₀ c, Metric.ball_mem_nhds _ hc,
    fun t ↦ K * (t ^ (s.re + 1 - 1) * (1 + t) ^ p.re * Real.exp (-(1 * t))),
    (integrableOn_rpow_mul_one_add_rpow_mul_exp p.re (by linarith) one_pos).const_mul K, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
  have hlow : c * (1 + t) ≤ ‖w + 2 * t‖ := by
    have h : c * (1 + 2 * t) ≤ ‖w + 2 * t‖ := by
      simpa [Real.coe_toNNReal, ht.le] using hcw w hw (2 * t).toNNReal
    nlinarith
  have hupp : ‖w + 2 * t‖ ≤ C * (1 + t) := by
    have h : ‖w‖ ≤ ‖w₀‖ + c := by
      linarith [norm_le_norm_add_norm_sub' w w₀, mem_ball_iff_norm.1 hw]
    have h2 : ‖(2 * t : ℂ)‖ = 2 * t := by simp [abs_of_pos ht]
    nlinarith [norm_add_le w (2 * t), norm_nonneg w₀]
  have hpow := norm_cpow_le_max_rpow_mul_exp (by positivity) hlow hupp (abs_arg_le_pi _) p
  rw [Real.mul_rpow hc.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← max_mul_of_nonneg _ _ (by positivity)] at hpow
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, ← ofReal_neg, norm_exp_ofReal,
    add_sub_cancel_right, one_mul]
  calc t ^ s.re * Real.exp (-t) * ‖(w + 2 * t) ^ p‖
      ≤ t ^ s.re * Real.exp (-t) *
          (max (c ^ p.re) (C ^ p.re) * (1 + t) ^ p.re * Real.exp (π * |p.im|)) := by gcongr
    _ = K * (t ^ s.re * (1 + t) ^ p.re * Real.exp (-t)) := by ring

/-- For `w` in the slit plane and every `p`, the integrand `t^s e^{−t} (w + 2t)^p` of DLMF 12.5.2
and 12.5.3 is integrable on `(0, ∞)` exactly when `Re s > −1`. -/
theorem integrableOn_cpow_mul_cexp_neg_mul_add_two_mul_cpow_iff {s w : ℂ} (p : ℂ)
    (hw : w ∈ slitPlane) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s * cexp (-t) * (w + 2 * t) ^ p) (Ioi 0) ↔ -1 < s.re := by
  refine ⟨fun h ↦ ?_, fun hs ↦ ?_⟩
  · -- near `0` the factor `e^{−t} (w + 2t)^p` is continuous and has no zero
    have hne {t : ℝ} (ht : t ∈ Icc 0 1) : w + 2 * t ∈ slitPlane := by
      simpa using add_ofReal_mem_slitPlane hw (mul_nonneg zero_le_two ht.1)
    have hcont : ContinuousOn (fun t : ℝ ↦ cexp t * (w + 2 * t) ^ (-p)) (Icc 0 1) := by
      refine .mul (by fun_prop) (.cpow_const (f := fun t : ℝ ↦ w + 2 * (t : ℂ)) (by fun_prop) ?_)
      exact fun t ↦ hne
    rw [← intervalIntegral.integrableOn_Ioo_cpow_iff one_pos,
      ← integrableOn_Icc_iff_integrableOn_Ioo]
    have hF := (integrableOn_Icc_iff_integrableOn_Ioc (b := 1)).2
      (h.mono_set Ioc_subset_Ioi_self)
    refine (hF.mul_continuousOn hcont isCompact_Icc).congr_fun (fun t ht ↦ ?_) measurableSet_Icc
    have h1 : cexp (-t) * cexp t = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have h2 : (w + 2 * t) ^ p * (w + 2 * t) ^ (-p) = 1 := by
      rw [← cpow_add _ _ (slitPlane_ne_zero (hne ht)), add_neg_cancel, cpow_zero]
    linear_combination (t : ℂ) ^ s * (w + 2 * t) ^ p * (w + 2 * t) ^ (-p) * h1 + (t : ℂ) ^ s * h2
  · obtain ⟨u, hu, bound, hbound, h⟩ :=
      exists_bound_cpow_mul_cexp_neg_mul_add_two_mul_cpow p hs hw
    exact hbound.mono' (by fun_prop) (h.mono fun t ht ↦ ht w (mem_of_mem_nhds hu))

/-- The integral `∫₀^∞ t^s e^{−t} (w + 2t)^p dt` is holomorphic in `w` on the slit plane. For
`Re s ≤ −1` it diverges, and its value is `0` by convention. -/
private theorem differentiableOn_integral_cpow_mul_cexp_neg_mul_add_two_mul_cpow (s p : ℂ) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ ∫ t : ℝ in Ioi 0, (t : ℂ) ^ s * cexp (-t) * (w + 2 * t) ^ p) slitPlane := by
  by_cases hs : -1 < s.re
  · refine (analyticOnNhd_integral_of_dominated isOpen_slitPlane (fun w _ ↦ by fun_prop)
      (fun w hw ↦ exists_bound_cpow_mul_cexp_neg_mul_add_two_mul_cpow p hs hw)
      ?_).differentiableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
    have hne : w + 2 * t ∈ slitPlane := by
      simpa using add_ofReal_mem_slitPlane hw (mul_nonneg zero_le_two ht.le)
    exact ((differentiableAt_id.add_const _).cpow_const hne).const_mul _
      |>.differentiableWithinAt
  · exact (differentiableOn_const 0).congr fun w hw ↦ integral_undef
      (mt (integrableOn_cpow_mul_cexp_neg_mul_add_two_mul_cpow_iff p hw).1 hs)

/-- The substitution `t ↦ 2t/x²` in the Laplace integral of Tricomi's function at `x²/2`. -/
private theorem integral_cexp_neg_sq_div_two_mul {x : ℝ} (hx : 0 < x) (s p : ℂ) :
    ∫ t : ℝ in Ioi 0, cexp (-((x : ℂ) ^ 2 / 2 * t)) * (t : ℂ) ^ s * (1 + (t : ℂ)) ^ p =
      2 ^ (s + 1) * (x : ℂ) ^ (-2 * (s + 1 + p)) *
        ∫ t : ℝ in Ioi 0, (t : ℂ) ^ s * cexp (-t) * ((x : ℂ) ^ 2 + 2 * t) ^ p := by
  have hb : 0 < x ^ 2 / 2 := by positivity
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hsq (q : ℂ) : ((x ^ 2 : ℝ) : ℂ) ^ q = (x : ℂ) ^ (2 * q) := by
    simpa using ofReal_pow_cpow hx.le 2 q
  have hhalf (q : ℂ) : ((x ^ 2 / 2 : ℝ) : ℂ) ^ q = (x : ℂ) ^ (2 * q) * 2 ^ (-q) := by
    rw [← hsq, div_eq_mul_inv, ofReal_mul, ofReal_mul_cpow (by positivity), ofReal_inv,
      ofReal_ofNat, inv_cpow _ _ (by simp [Real.pi_ne_zero.symm]), cpow_neg]
  have h := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ (t : ℂ) ^ s * cexp (-t) * ((x : ℂ) ^ 2 + 2 * t) ^ p) 0 hb
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ((x ^ 2 / 2 * t : ℝ) : ℂ) ^ s * cexp (-(x ^ 2 / 2 * t : ℝ)) *
      ((x : ℂ) ^ 2 + 2 * (x ^ 2 / 2 * t : ℝ)) ^ p = (x : ℂ) ^ (2 * s) * 2 ^ (-s) *
        (x : ℂ) ^ (2 * p) * (cexp (-((x : ℂ) ^ 2 / 2 * t)) * (t : ℂ) ^ s * (1 + (t : ℂ)) ^ p) := by
    intro t _
    rw [show (x : ℂ) ^ 2 + 2 * (x ^ 2 / 2 * t : ℝ) = (x ^ 2 : ℝ) * (1 + t) by push_cast; ring,
      ofReal_mul_cpow (by positivity), hsq, ofReal_mul, ofReal_mul_cpow hb.le, hhalf]
    push_cast
    ring
  rw [mul_zero, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, real_smul] at h
  have h2 : (2 : ℂ) ^ (s + 1) * 2 ^ (-s) = 2 := by
    rw [← cpow_add _ _ two_ne_zero, add_neg_cancel_comm, cpow_one]
  have hxp :
      (x : ℂ) ^ (-2 * (s + 1 + p)) * ((x : ℂ) ^ (2 * s) * (x : ℂ) ^ (2 * p) * x ^ 2) = 1 := by
    rw [← cpow_ofNat x 2, ← cpow_add _ _ hx0, ← cpow_add _ _ hx0, ← cpow_add _ _ hx0,
      show -2 * (s + 1 + p) + (2 * s + 2 * p + 2) = 0 by ring, cpow_zero]
  set J := ∫ t : ℝ in Ioi 0, (t : ℂ) ^ s * cexp (-t) * ((x : ℂ) ^ 2 + 2 * t) ^ p
  have hJ : J = x ^ 2 / 2 * (((x ^ 2 / 2)⁻¹ : ℝ) * J) := by
    push_cast
    field_simp
  rw [hJ, ← h]
  linear_combination (-(∫ t : ℝ in Ioi 0, cexp (-((x : ℂ) ^ 2 / 2 * t)) * (t : ℂ) ^ s *
    (1 + (t : ℂ)) ^ p)) * (hxp + (x : ℂ) ^ (-2 * (s + 1 + p)) *
      ((x : ℂ) ^ (2 * s) * (x : ℂ) ^ (2 * p) * x ^ 2) / 2 * h2)

/-- Tricomi's function at `x²/2`, for `x > 0`, as an integral against `(x² + 2t)^{b−a−1}`. -/
private theorem two_cpow_neg_mul_kummerU_sq_div_two {x : ℝ} (hx : 0 < x) {a : ℂ} (b : ℂ)
    (ha : 0 < a.re) :
    2 ^ (-a) * kummerU a b ((x : ℂ) ^ 2 / 2) = (x : ℂ) ^ (2 - 2 * b) / Gamma a *
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * cexp (-t) * ((x : ℂ) ^ 2 + 2 * t) ^ (b - a - 1) := by
  have h2 : (2 : ℂ) ^ (-a) * 2 ^ a = 1 := by
    rw [← cpow_add _ _ two_ne_zero, neg_add_cancel, cpow_zero]
  rw [kummerU_eq_integral ha (by rw [← ofReal_pow]; norm_cast; positivity),
    integral_cexp_neg_sq_div_two_mul hx, sub_add_cancel,
    show -2 * (a + (b - a - 1)) = 2 - 2 * b by ring]
  linear_combination (x : ℂ) ^ (2 - 2 * b) / Gamma a *
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * cexp (-t) *
      ((x : ℂ) ^ 2 + 2 * t) ^ (b - a - 1)) * h2

/-! ### Weber's function -/

/-- The identity theorem for DLMF 12.5.2 and 12.5.3: an entire function that agrees on `(0, ∞)`
with `g(z) ∫₀^∞ t^s e^{−t} (z² + 2t)^p dt`, for an entire `g`, agrees with it for `Re z > 0`. -/
private theorem eq_mul_integral_cpow_of_ofReal {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) {s p : ℂ}
    (h : ∀ x : ℝ, 0 < x → f x =
      g x * ∫ t : ℝ in Ioi 0, (t : ℂ) ^ s * cexp (-t) * ((x : ℂ) ^ 2 + 2 * t) ^ p)
    {z : ℂ} (hz : 0 < z.re) :
    f z = g z * ∫ t : ℝ in Ioi 0, (t : ℂ) ^ s * cexp (-t) * (z ^ 2 + 2 * t) ^ p := by
  have hsq : MapsTo (fun z : ℂ ↦ z ^ 2) {z | 0 < z.re} slitPlane := fun z hz ↦ by
    simpa only [sq] using mul_mem_slitPlane_of_re_pos hz hz
  refine hf.differentiableOn.eqOn_of_frequently_ofReal_eq (Ω := {z | 0 < z.re}) (t₀ := 1)
    (hg.differentiableOn.mul
      ((differentiableOn_integral_cpow_mul_cexp_neg_mul_add_two_mul_cpow s p).comp
        (by fun_prop) hsq))
    (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt 0).isPreconnected
    (by simp) ?_ hz
  exact (eventually_nhdsWithin_of_eventually_nhds
    ((lt_mem_nhds one_pos).mono fun x hx ↦ h x hx)).frequently

/-- **DLMF 12.5.2**: for `Re a > −½` and `Re z > 0`,
`U(a, z) = z e^{−z²/4} / Γ(a/2 + ¼) · ∫₀^∞ t^{a/2−¾} e^{−t} (z² + 2t)^{−a/2−¾} dt`. -/
theorem parabolicCylinderU_eq_mul_integral_cpow {a z : ℂ} (ha : -1 / 2 < a.re) (hz : 0 < z.re) :
    parabolicCylinderU a z = z * cexp (-z ^ 2 / 4) / Gamma (1 / 4 + a / 2) *
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a / 2 - 3 / 4) * cexp (-t) *
        (z ^ 2 + 2 * t) ^ (-a / 2 - 3 / 4) := by
  refine eq_mul_integral_cpow_of_ofReal
    (g := fun z ↦ z * cexp (-z ^ 2 / 4) / Gamma (1 / 4 + a / 2))
    (differentiable_parabolicCylinderU a) (by fun_prop) (fun x hx ↦ ?_) hz
  have harg : arg x = 0 := arg_ofReal_of_nonneg hx.le
  have h := two_cpow_neg_mul_kummerU_sq_div_two hx (a := a / 2 + 1 / 4) (1 / 2) (by simp; linarith)
  rw [show a / 2 + 1 / 4 - 1 = a / 2 - 3 / 4 by ring,
    show (1 / 2 : ℂ) - (a / 2 + 1 / 4) - 1 = -a / 2 - 3 / 4 by ring,
    show (2 : ℂ) - 2 * (1 / 2) = 1 by ring, cpow_one, add_comm (a / 2)] at h
  rw [parabolicCylinderU_eq_kummerU_one_half a (ofReal_ne_zero.2 hx.ne')
    (by simp [harg, Real.pi_pos]) (by rw [harg]; positivity), add_comm (a / 2)]
  linear_combination cexp (-x ^ 2 / 4) * h

/-- **DLMF 12.5.3**: for `Re a > −3/2` and `Re z > 0`,
`U(a, z) = e^{−z²/4} / Γ(a/2 + ¾) · ∫₀^∞ t^{a/2−¼} e^{−t} (z² + 2t)^{−a/2−¼} dt`. -/
theorem parabolicCylinderU_eq_integral_cpow {a z : ℂ} (ha : -3 / 2 < a.re) (hz : 0 < z.re) :
    parabolicCylinderU a z = cexp (-z ^ 2 / 4) / Gamma (3 / 4 + a / 2) *
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a / 2 - 1 / 4) * cexp (-t) *
        (z ^ 2 + 2 * t) ^ (-a / 2 - 1 / 4) := by
  refine eq_mul_integral_cpow_of_ofReal
    (g := fun z ↦ cexp (-z ^ 2 / 4) / Gamma (3 / 4 + a / 2))
    (differentiable_parabolicCylinderU a) (by fun_prop) (fun x hx ↦ ?_) hz
  have harg : arg x = 0 := arg_ofReal_of_nonneg hx.le
  have h := two_cpow_neg_mul_kummerU_sq_div_two hx (a := a / 2 + 3 / 4) (3 / 2) (by simp; linarith)
  rw [show a / 2 + 3 / 4 - 1 = a / 2 - 1 / 4 by ring,
    show (3 / 2 : ℂ) - (a / 2 + 3 / 4) - 1 = -a / 2 - 1 / 4 by ring,
    show (2 : ℂ) - 2 * (3 / 2) = -1 by ring, cpow_neg_one, add_comm (a / 2)] at h
  rw [parabolicCylinderU_eq_kummerU_three_halves a (ofReal_ne_zero.2 hx.ne')
    (by simp [harg, Real.pi_pos]) (by rw [harg]; positivity), add_comm (a / 2)]
  linear_combination x * cexp (-x ^ 2 / 4) * h + cexp (-x ^ 2 / 4) / Gamma (3 / 4 + a / 2) *
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a / 2 - 1 / 4) * cexp (-t) *
      ((x : ℂ) ^ 2 + 2 * t) ^ (-a / 2 - 1 / 4)) * mul_inv_cancel₀ (ofReal_ne_zero.2 hx.ne')

end TauCeti
