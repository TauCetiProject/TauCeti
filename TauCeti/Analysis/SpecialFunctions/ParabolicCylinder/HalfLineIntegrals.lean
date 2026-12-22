/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.ParabolicCylinder
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.ParametricIntegral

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

/-- Extract the scale factor to put the kernel in the slit-plane integral form. -/
private theorem cpow_mul_cexp_neg_mul_add_two_mul_cpow (s p w : ℂ) (t : ℝ) :
    (t : ℂ) ^ s * cexp (-t) * (w + 2 * t) ^ p =
      2 ^ p * ((t : ℂ) ^ s * cexp (-t) * ((t : ℂ) + w / 2) ^ p) := by
  rw [show w + 2 * t = ((2 : ℝ) : ℂ) * (t + w / 2) by push_cast; ring,
    ofReal_mul_cpow zero_le_two, ofReal_ofNat]
  ring

/-- Integrability of the rescaled kernel at any point of the slit plane. -/
private theorem integrableOn_cpow_mul_cexp_neg_mul_add_cpow {s w : ℂ} (p : ℂ)
    (hs : -1 < s.re) (hw : w ∈ slitPlane) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s * cexp (-t) * ((t : ℂ) + w) ^ p) (Ioi 0) := by
  refine (integrableOn_mul_ofReal_add_cpow_iff_norm_mul_one_add_rpow
    (g := fun t ↦ (t : ℂ) ^ s * cexp (-t)) hw p).2 ⟨by fun_prop, ?_⟩
  refine (integrableOn_rpow_mul_one_add_rpow_mul_exp (σ := s.re + 1) p.re
    (by linarith) one_pos).congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, ← ofReal_neg, norm_exp_ofReal,
    add_sub_cancel_right, one_mul, mul_right_comm]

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
  · have hw' : w / 2 ∈ slitPlane := by simpa using div_ofReal_mem_slitPlane hw zero_lt_two
    simp_rw [cpow_mul_cexp_neg_mul_add_two_mul_cpow]
    exact (integrableOn_cpow_mul_cexp_neg_mul_add_cpow p hs hw').const_mul _

/-- Tricomi's function at `x²/2`, for `x > 0`, as an integral against `(x² + 2t)^{b−a−1}`. -/
private theorem two_cpow_neg_mul_kummerU_sq_div_two {x : ℝ} (hx : 0 < x) {a : ℂ} (b : ℂ)
    (ha : 0 < a.re) :
    2 ^ (-a) * kummerU a b ((x : ℂ) ^ 2 / 2) = (x : ℂ) ^ (2 - 2 * b) / Gamma a *
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * cexp (-t) * ((x : ℂ) ^ 2 + 2 * t) ^ (b - a - 1) := by
  have h := cpow_mul_laplaceU_eq_integral (a - 1) (b - a - 1)
    (show 0 < x ^ 2 / 2 by positivity)
  have he : ((x ^ 2 / 2 : ℝ) : ℂ) ^ (b - 1) = (x : ℂ) ^ (2 * (b - 1)) * 2 ^ (-(b - 1)) := by
    rw [div_eq_mul_inv, ofReal_mul, ofReal_mul_cpow (by positivity), ofReal_inv,
      ofReal_ofNat, inv_cpow _ _ (by simp [Real.pi_ne_zero.symm]), cpow_neg]
    simp only [ofReal_pow, ofReal_pow_cpow hx.le, Nat.cast_ofNat]
  rw [show a - 1 + (b - a - 1) + 1 = b - 1 by ring, he] at h
  push_cast at h
  rw [kummerU_eq_integral ha (by rw [← ofReal_pow]; norm_cast; positivity)]
  simp_rw [cpow_mul_cexp_neg_mul_add_two_mul_cpow, integral_const_mul]
  conv_rhs at h =>
    simp only [mul_comm (cexp (-_)) (_ ^ (a - 1)), add_comm ((x : ℂ) ^ 2 / 2) _]
  rw [← h]
  have hx0 := ofReal_ne_zero.mpr hx.ne'
  have hx1 : (x : ℂ) ^ (2 - 2 * b) * (x : ℂ) ^ (2 * (b - 1)) = 1 := by
    rw [← cpow_add _ _ hx0, show 2 - 2 * b + 2 * (b - 1) = 0 by ring, cpow_zero]
  have h2 : (2 : ℂ) ^ (b - a - 1) * 2 ^ (-(b - 1)) = 2 ^ (-a) := by
    rw [← cpow_add _ _ two_ne_zero, show b - a - 1 + -(b - 1) = -a by ring]
  rw [← h2, ← mul_one ((2 : ℂ) ^ (b - a - 1) * 2 ^ (-(b - 1)))]
  conv_lhs => lhs; rhs; rw [← hx1]
  ring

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
  have hd : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∫ t : ℝ in Ioi 0, (t : ℂ) ^ s * cexp (-t) * (w + 2 * t) ^ p) slitPlane := by
    by_cases hs : -1 < s.re
    · simp_rw [cpow_mul_cexp_neg_mul_add_two_mul_cpow, integral_const_mul]
      have h₁ : (1 : ℂ) ∈ slitPlane := by simp
      have hd := differentiableOn_integral_mul_ofReal_add_cpow
        (g := fun t ↦ (t : ℂ) ^ s * cexp (-t)) h₁
        (integrableOn_cpow_mul_cexp_neg_mul_add_cpow p hs h₁)
      exact (hd.comp (f := fun w ↦ w / 2) (by fun_prop)
        (fun w hw ↦ by simpa using div_ofReal_mem_slitPlane hw zero_lt_two)).const_mul _
    · exact (differentiableOn_const 0).congr fun w hw ↦ integral_undef
        (mt (integrableOn_cpow_mul_cexp_neg_mul_add_two_mul_cpow_iff p hw).1 hs)
  refine hf.differentiableOn.eqOn_of_frequently_ofReal_eq (Ω := {z | 0 < z.re}) (t₀ := 1)
    (hg.differentiableOn.mul
      (hd.comp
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
