/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# An exponential resolvent kernel on the real line

For real `a ≠ 0`, the symmetric exponential kernel recovers a compactly supported
twice continuously differentiable test function from its image under `a² - D²`.
The test function may take values in a real Banach space. For the related first-order
Green operator with a variable coefficient, see
`TauCeti.Analysis.ODE.GreenIntegral.Scalar`.

The positive-rate kernel gives the single-factor real-line Green identity behind
the reciprocal quadratic construction of Dixmier and Malliavin. The construction
is in §§2.1–2.2, with its later localization in Lemma 2.5.

## References

* J. Dixmier, P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. 102 (1978), 307–330.
* F. Alayont, notes on the Dixmier–Malliavin theorem, including the English text
  cited for the section numbering,
  <https://faculty.gvsu.edu/alayontf/notes/dixmier_malliavin.pdf>.
-/

open MeasureTheory Set

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem hasDerivAt_exp_mul_smul_smul_sub_deriv (c b : ℝ) {f : ℝ → V} (hf : ContDiff ℝ 2 f)
    (x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (c * (t - b)) • (c • f t - deriv f t))
      (Real.exp (c * (x - b)) • (c ^ 2 • f x - deriv (deriv f) x)) x := by
  have hd := (hf.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x).hasDerivAt
  have hdf : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hdd := (hdf.differentiable one_ne_zero x).hasDerivAt
  have he : HasDerivAt (fun t ↦ Real.exp (c * (t - b)))
      (Real.exp (c * (x - b)) * c) x := by
    simpa only [mul_one, id_eq] using (((hasDerivAt_id x).sub_const b).const_mul c).exp
  convert he.smul ((hd.const_smul c).sub hdd) using 1
  simp only [Pi.sub_apply, Pi.smul_apply, pow_two, mul_smul, smul_sub]
  abel

variable [CompleteSpace V]

/-- The kernel `exp (-a * |x - b|) / (2*a)` inverts `a² - D²` at `b` on compactly
supported twice continuously differentiable Banach-valued functions. -/
public theorem integral_exp_neg_abs_div_smul_sq_smul_sub_deriv_deriv (a b : ℝ) (ha : a ≠ 0)
    {f : ℝ → V} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (∫ x : ℝ, (Real.exp (-a * |x - b|) / (2 * a)) •
      (a ^ 2 • f x - deriv (deriv f) x)) = f b := by
  let g (x : ℝ) := Real.exp (-a * |x - b|) • (a ^ 2 • f x - deriv (deriv f) x)
  let p (c x : ℝ) := Real.exp (c * (x - b)) • (c • f x - deriv f x)
  have hdf : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hp (c : ℝ) : ContDiff ℝ 1 (p c) :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).smul
      ((contDiff_const.smul (hf.of_le (by norm_num))).sub hdf)
  have hpc (c : ℝ) : HasCompactSupport (p c) :=
    (hfc.smul_left.sub hfc.deriv).smul_left
  have hg : Integrable g :=
    ( (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_id.sub continuous_const).abs))).smul
      ((continuous_const.smul hf.continuous).sub hdf.continuous_deriv_one))
      |>.integrable_of_hasCompactSupport (hfc.smul_left.sub hfc.deriv.deriv).smul_left
  have hl : (∫ x in Iic b, g x) = p a b := by
    rw [← (hpc a).integral_Iic_deriv_eq (hp a) b]
    refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
    rw [(hasDerivAt_exp_mul_smul_smul_sub_deriv a b hf x).deriv]
    simp only [g, abs_of_nonpos (sub_nonpos.mpr hx), neg_mul_neg]
  have hr : (∫ x in Ioi b, g x) = -p (-a) b := by
    rw [← (hpc (-a)).integral_Ioi_deriv_eq (hp (-a)) b]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [(hasDerivAt_exp_mul_smul_smul_sub_deriv (-a) b hf x).deriv]
    simp [g, abs_of_nonneg (sub_nonneg.mpr hx.le)]
  have hsum : ∫ x, g x = (2 * a) • f b := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hg.integrableOn hg.integrableOn, hl, hr]
    simp only [p, sub_self, mul_zero, Real.exp_zero, one_smul, neg_smul,
      two_mul, add_smul]
    abel
  calc
    _ = (2 * a)⁻¹ • ∫ x, g x := by
      rw [← integral_smul]
      simp only [g, smul_smul, div_eq_mul_inv, mul_comm]
    _ = f b := by
      rw [hsum, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero ha), one_smul]

end TauCeti
