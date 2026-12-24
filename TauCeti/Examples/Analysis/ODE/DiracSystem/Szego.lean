/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure.Szego
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.ODE.DiracSystem.Constant
import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure.Density

/-!
# Checks for the Szegő condition of a Dirac potential

* **Free case.** For the zero potential the spectral measure is Lebesgue measure, `w = 1`, and the
  inequality `∫ log w dΠ ≥ -2π log 2` reads `0 ≥ -2π log 2`
  (`integral_log_rnDeriv_diracSpectralMeasure_zero_potential`).
* **Square-integrability is needed.** For a real constant potential `q = c ≠ 0` the Weyl
  function is `m(z) = z / (c + √(c² - z²))` (`diracWeylFunction_ofReal_const`), which is real on
  `(-|c|, |c|)`. Hence `w = 0` almost everywhere on `(-|c|, |c|)`
  (`ae_rnDeriv_diracSpectralMeasure_ofReal_const_eq_zero`), and `w` is not positive almost
  everywhere (`not_ae_pos_rnDeriv_diracSpectralMeasure_ofReal_const`).
-/

public section

open Complex Filter MeasureTheory Set
open scoped Matrix Topology

namespace TauCeti.Examples.DiracSzego

/-- For the zero potential, `w = 1` almost everywhere and `∫ log w dx / (1 + x²) = 0`. -/
theorem integral_log_rnDeriv_diracSpectralMeasure_zero_potential :
    ∫ x, Real.log ((diracSpectralMeasure 0).rnDeriv volume x).toReal
      ∂upperHalfPlanePoissonMeasure = 0 := by
  rw [diracSpectralMeasure_zero_potential]
  refine integral_eq_zero_of_ae (upperHalfPlanePoissonMeasure_absolutelyContinuous.ae_le ?_)
  filter_upwards [Measure.rnDeriv_self (volume : Measure ℝ)] with x hx
  simp [hx]

variable {c : ℝ} {z : ℂ}

/-- For `Im z > 0` the number `c² - z²` lies off the negative real axis. -/
private theorem sq_sub_sq_mem_slitPlane (c : ℝ) (hz : 0 < z.im) :
    (c : ℂ) ^ 2 - z ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases h : z.re = 0
  · left
    simp [sq, h]
    nlinarith [mul_pos hz hz, mul_self_nonneg c]
  · right
    refine fun h0 ↦ mul_ne_zero h hz.ne' ?_
    simp only [sq, sub_im, mul_im, ofReal_re, ofReal_im] at h0
    linarith

/-- **The Weyl function of a real constant potential.** For a real constant potential
`q = c` and `Im z > 0`, `m(z) = z / (c + √(c² - z²))` with the principal square root. -/
theorem diracWeylFunction_ofReal_const (c : ℝ) (hz : 0 < z.im) :
    diracWeylFunction (fun _ ↦ (c : ℂ)) z = z / (c + Complex.sqrt ((c : ℂ) ^ 2 - z ^ 2)) := by
  set κ : ℂ := Complex.sqrt ((c : ℂ) ^ 2 - z ^ 2)
  have hκre : 0 < κ.re := (sqrt_re_pos_iff _).2 (sq_sub_sq_mem_slitPlane c hz)
  have hκ0 : κ ≠ 0 := fun h ↦ by simp [h] at hκre
  have hκ2 : κ ^ 2 = (c : ℂ) ^ 2 - z ^ 2 := sq_sqrt _
  -- `(c + κ) (c - κ) = z² ≠ 0`.
  have hcκ : (c : ℂ) + κ ≠ 0 := fun h ↦ by
    have hz2 : z ^ 2 = 0 := by linear_combination (c - κ) * h + hκ2
    exact hz.ne' (by simp [pow_eq_zero_iff two_ne_zero |>.1 hz2])
  -- The vector `(z / (c + κ), 1)` spans the decaying solutions.
  have hsol (s : ℝ) : diracFundamentalMatrix (fun _ ↦ (c : ℂ)) s z *ᵥ ![z / (c + κ), 1] =
      ![z / (c + κ) * exp (-(s * κ)), exp (-(s * κ))] := by
    have he := (cosh_sub_sinh (s * κ)).symm
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, diracFundamentalMatrix_ofReal_const_apply_zero_zero hκ0 hκ2,
        diracFundamentalMatrix_ofReal_const_apply_zero_one hκ0 hκ2]
      field_simp
      linear_combination (-(z * κ)) * he
    · simp [Matrix.mulVec, dotProduct, diracFundamentalMatrix_ofReal_const_apply_one_zero hκ0 hκ2,
        diracFundamentalMatrix_ofReal_const_apply_one_one hκ0 hκ2]
      field_simp
      linear_combination sinh (s * κ) * hκ2 - (c * κ + κ ^ 2) * he
  refine ((integrableOn_norm_sq_diracFundamentalMatrix_mulVec_iff
    (locallyIntegrableOn_const _) hz).1 ?_).symm
  have h := (exp_neg_integrableOn_Ioi 0 (mul_pos two_pos hκre)).const_mul
    (‖z / (c + κ)‖ ^ 2 + 1)
  refine h.congr (.of_forall fun s ↦ ?_)
  dsimp only
  rw [hsol]
  have he : ‖exp (-(s * κ))‖ ^ 2 = Real.exp (-(2 * κ.re) * s) := by
    rw [norm_exp, ← Real.exp_natCast_mul]
    congr 1
    simp
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, mul_pow, he]
  ring

/-- For a real constant potential `q = c`, the density of the Neumann spectral measure vanishes
almost everywhere on `(-|c|, |c|)`. -/
theorem ae_rnDeriv_diracSpectralMeasure_ofReal_const_eq_zero (c : ℝ) :
    ∀ᵐ x, |x| < |c| →
      ((diracSpectralMeasure fun _ ↦ (c : ℂ)).rnDeriv volume x).toReal = 0 := by
  filter_upwards [ae_tendsto_nontangentialFilter_im_diracWeylFunction
    (q := fun _ ↦ (c : ℂ)) (locallyIntegrableOn_const _), Measure.ae_ne volume 0] with x hx hx0 hxc
  have := nontangentialFilter_neBot one_pos x
  have hpos : 0 < c ^ 2 - x ^ 2 := sub_pos.2 (sq_lt_sq.2 hxc)
  have hval : ((c : ℂ) ^ 2 - (x : ℂ) ^ 2) = ((c ^ 2 - x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hroot : Complex.sqrt ((c : ℂ) ^ 2 - (x : ℂ) ^ 2) = (√(c ^ 2 - x ^ 2) : ℝ) := by
    rw [hval, sqrt_ofReal_of_nonneg hpos.le]
  have hne : (c : ℂ) + Complex.sqrt ((c : ℂ) ^ 2 - (x : ℂ) ^ 2) ≠ 0 := by
    rw [hroot]
    norm_cast
    intro h0
    have hsq := Real.sq_sqrt hpos.le
    rw [eq_neg_of_add_eq_zero_right h0] at hsq
    exact hx0 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith [neg_sq c]))
  -- The formula for `m` is continuous at `x`, with a real value.
  have hsqrt : ContinuousAt (fun z : ℂ ↦ Complex.sqrt ((c : ℂ) ^ 2 - z ^ 2)) (x : ℂ) :=
    ContinuousAt.comp (g := Complex.sqrt)
      (continuousAt_sqrt (.inl (by rw [hval, ofReal_re]; exact hpos.le))) (by fun_prop)
  have hcont : ContinuousAt
      (fun z : ℂ ↦ (z / (c + Complex.sqrt ((c : ℂ) ^ 2 - z ^ 2))).im) (x : ℂ) :=
    continuous_im.continuousAt.comp (continuousAt_id.div (continuousAt_const.add hsqrt) hne)
  refine tendsto_nhds_unique (hx 1) ?_
  have h := hcont.tendsto.mono_left (nontangentialFilter_le_nhds 1 x)
  rw [hroot, ← ofReal_add, ← ofReal_div, ofReal_im] at h
  refine h.congr' ?_
  filter_upwards [eventually_im_pos_nontangentialFilter 1 x] with z hz
  rw [diracWeylFunction_ofReal_const c hz]

/-- For a real constant potential `q = c ≠ 0`, which is not square-integrable, the density of the
Neumann spectral measure is not positive almost everywhere: the Szegő condition fails without
square-integrability. -/
theorem not_ae_pos_rnDeriv_diracSpectralMeasure_ofReal_const (hc : c ≠ 0) :
    ¬ ∀ᵐ x, 0 < ((diracSpectralMeasure fun _ ↦ (c : ℂ)).rnDeriv volume x).toReal := fun h ↦ by
  have h0 : ∀ᵐ x : ℝ, x ∉ Ioo (-|c|) |c| := by
    filter_upwards [h, ae_rnDeriv_diracSpectralMeasure_ofReal_const_eq_zero c] with x hx hx' hxc
    exact hx.ne' (hx' (abs_lt.2 hxc))
  rw [← measure_eq_zero_iff_ae_notMem, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith [abs_pos.2 hc]

end TauCeti.Examples.DiracSzego
