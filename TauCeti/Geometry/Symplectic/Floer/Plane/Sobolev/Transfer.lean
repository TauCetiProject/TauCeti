/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Radial
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import Mathlib.MeasureTheory.Function.Floor

/-!
# Transfer between the cylinder and a PSS plane along the end lift

The linearized Floer operator of a PSS plane is realized on the Sobolev space `W^{1,2}(ℂ, V)` of
the metric that is Euclidean near the pole and cylindrical on the end
(`TauCeti.ConformalSobolev.H1 V univ ρ` for the cylindrical weight
`ρ = TauCeti.Floer.PSSPlane.cylindricalWeight`), written in the coordinate `w` of `ℂ`, while the
operator of a Floer cylinder lives on `W^{1,2}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.H1`). Gluing
a cylinder to the end of a plane splices a right inverse along the plane with one along the
cylinder, and the splicing moves `L²` functions and `W^{1,2}` sections from the strip
`ℝ × [0, 1]` to the plane along the end lift `φ(s, t) = exp (2π (s + i t))` of the positive plane.
This file shows that the end lift is a conformal band chart of the plane
(`TauCeti.Floer.PSSPlane.endLiftBandChart`), so that the transfer along conformal band charts of
`TauCeti.Analysis.Sobolev.Conformal.BandChart` applies to it, and supplies the end cutoffs of the
plane.

* **The end lift as a band chart.** The end lift is holomorphic and of period one in the angular
  coordinate. It maps the band `ℝ × [0, 1)` bijectively onto the plane with the pole removed, with
  inverse the **band coordinates** `TauCeti.Floer.PSSPlane.endBandCoord`, the end coordinates
  `(log ‖w‖ / 2π, arg w / 2π)` (`TauCeti.Floer.PSSPlane.endLiftCoord`) with the angular coordinate
  reduced to `[0, 1)`; the part `s < 0` of the band covers the unit disc. The derivative of `φ`
  at `ζ` is a rotation followed by multiplication by the **conformal scale**
  `r(ζ) = 2π exp (2π s)` (`TauCeti.Floer.PSSPlane.endLiftScale`), whose square is the Jacobian.
  The rotation is by the unit vector `(cos (2π t), sin (2π t))`
  (`TauCeti.Floer.PSSPlane.inv_scale_smul_fderiv_endLiftBandChart_chart`).
  The band coordinates read smooth sections of the cylinder as smooth maps away from the pole
  (`TauCeti.Floer.PSSPlane.contDiffAt_comp_endBandCoord`), as the transfer of `W^{1,2}` requires.
  On the end `s ≥ 0`, where `1 ≤ r √ρ ≤ 2π`, the derivative of a map in the cylindrical metric and
  its derivative in the end lift control each other
  (`norm_inv_sqrt_smul_fderiv_le_two_mul_norm_fderiv_comp_realChart_cylindricalEndLift` and
  `norm_fderiv_comp_realChart_cylindricalEndLift_le`, in the namespace `TauCeti.Floer.PSSPlane`),
  so a derivative bounded in the end lift is bounded in the cylindrical metric
  (`TauCeti.Floer.PSSPlane.exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le`).
  Limits at infinity are read in the end lift, for functions
  (`TauCeti.Floer.PSSPlane.tendsto_cocompact_of_forall_tendsto_comp_realChart`) and for derivatives
  in the cylindrical metric
  (`TauCeti.Floer.PSSPlane.tendsto_inv_sqrt_mul_norm_fderiv_cocompact`).
  The weighted conformal scale is `r √ρ = 2π / √(1 + exp (-4π s))`
  (`TauCeti.Floer.PSSPlane.endLiftBandChart_scale_mul_sqrt_cylindricalWeight`), so it tends to `2π`
  far out on the end
  (`TauCeti.Floer.PSSPlane.tendsto_endLiftBandChart_scale_mul_sqrt_cylindricalWeight`).
* **The end cutoffs.** The end cutoff at the height `T` (`TauCeti.Floer.PSSPlane.endCutoff`) is
  the radial cutoff `ψ(exp (-4π T) |w|² - 1)`, for the smooth transition function `ψ`. Read in the
  end lift it vanishes below the height `T - 1` and is one beyond the height `T + 1`. On the
  plane it vanishes near every point of the disc `|w|² < exp (4π T)`
  (`TauCeti.Floer.PSSPlane.endCutoff_eventuallyEq_zero_of_norm_sq_lt`) and is one where
  `|w|² ≥ 2 exp (4π T)` (`TauCeti.Floer.PSSPlane.endCutoff_eq_one_of_two_mul_exp_le_norm_sq`).
  The quantities `|β|`, `|w| √ρ |β|` and `|w| ‖dβ‖` are bounded uniformly in `T`
  (`TauCeti.Floer.PSSPlane.exists_endCutoff_bound`). Hence the jet coefficients of the transfers
  with the end cutoffs are bounded uniformly in `T`
  (`TauCeti.Floer.PSSPlane.exists_forall_norm_transferCoeff_endCutoff_le`), and beyond the height
  `T + 1` they are that of the cutoff `1`
  (`TauCeti.Floer.PSSPlane.transferCoeff_endCutoff_of_add_one_le`), while below the height `T - 1`
  they vanish (`TauCeti.Floer.PSSPlane.transferCoeff_endCutoff_of_le_sub_one`). The transfer with
  the end cutoff at the height `1` is a bounded operator `TauCeti.Floer.PSSPlane.farEndTransfer`
  from `W^{1,2}(ℝ × S¹, V)` to `W^{1,2}(ℂ, V)`.

These are the coordinate changes that a right inverse of the linearized operator along the
pre-glued plane `TauCeti.Floer.PSSPlane.preglueEnd x u v R`, bounded independently of `R`, is
spliced from; the splicing is in `TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing`.

## Main definitions

* `TauCeti.Floer.PSSPlane.endLiftBandChart`: the end lift of the positive plane as a conformal
  band chart of the plane.
* `TauCeti.Floer.PSSPlane.endCutoff T`: the end cutoff at the height `T`.
* `TauCeti.Floer.PSSPlane.farEndTransfer`: the transfer with the end cutoff at the height `1`, as
  a bounded operator between the `W^{1,2}` spaces.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real
open TauCeti.Complex (realChart contDiff_realChart)
open scoped ENNReal Topology Manifold

namespace TauCeti.Floer.PSSPlane

/-! ### The end lift and its band coordinates -/

/-- The **conformal scale of the end lift** `φ(s, t) = exp (2π (s + i t))` of the positive plane
at `ζ = (s, t)`: the norm `2π exp (2π s)` of its complex derivative, whose square is the Jacobian
of `φ` (`sq_endLiftScale`). -/
def endLiftScale (ζ : ℝ × ℝ) : ℝ :=
  2 * π * Real.exp (2 * π * ζ.1)

theorem endLiftScale_apply (ζ : ℝ × ℝ) : endLiftScale ζ = 2 * π * Real.exp (2 * π * ζ.1) :=
  (rfl)

theorem endLiftScale_pos (ζ : ℝ × ℝ) : 0 < endLiftScale ζ := by
  unfold endLiftScale
  positivity

theorem continuous_endLiftScale : Continuous endLiftScale := by
  unfold endLiftScale
  fun_prop

/-- The conformal scale of the end lift at `ζ` is `2π` times the norm of `φ(ζ)`. -/
theorem endLiftScale_eq_mul_norm (ζ : ℝ × ℝ) :
    endLiftScale ζ =
      2 * π * ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)‖ := by
  rw [norm_symm_realChart_cylindricalEndLift, endSign_positive, one_mul, endLiftScale_apply]

/-- Beyond the height `0` of the end lift, its weighted conformal scale `r √ρ` is at least `1`:
`r = 2π |w|` and `√ρ ≥ 1 / (1 + |w|)` with `|w| ≥ 1`. -/
theorem one_le_endLiftScale_mul_sqrt_cylindricalWeight {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    1 ≤ endLiftScale ζ * √(cylindricalWeight (realChart positive.cylindricalEndLift ζ)) := by
  have hd1 : 1 ≤ ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)‖ := by
    rw [norm_symm_realChart_cylindricalEndLift, endSign_positive, one_mul]
    exact Real.one_le_exp (by positivity)
  have hρ : 0 < √(cylindricalWeight (realChart positive.cylindricalEndLift ζ)) :=
    Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos _ (mem_univ _))
  have h₁ := inv_sqrt_cylindricalWeight_le (realChart positive.cylindricalEndLift ζ)
  rw [inv_le_iff_one_le_mul₀ hρ] at h₁
  rw [endLiftScale_eq_mul_norm]
  have hdq := mul_nonneg (sub_nonneg.2 hd1) hρ.le
  have hπ := mul_le_mul_of_nonneg_right Real.two_le_pi (mul_nonneg (zero_le_one.trans hd1) hρ.le)
  nlinarith

/-- The square of the conformal scale of the end lift is its Jacobian. -/
theorem sq_endLiftScale (ζ : ℝ × ℝ) :
    endLiftScale ζ ^ 2 = (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det := by
  rw [det_fderiv_realChart_cylindricalEndLift, endLiftScale_eq_mul_norm]

/-- The derivative of the end lift along `(0, 1)` is `dφ(ζ)(1, 0)` turned by a right angle. -/
theorem fderiv_realChart_positive_zero_one (ζ : ℝ × ℝ) :
    fderiv ℝ (realChart positive.cylindricalEndLift) ζ (0, 1) =
      (-(fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2,
        (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1) := by
  rw [TauCeti.Complex.fderiv_realChart_apply (positive.hasDerivAt_cylindricalEndLift _),
    TauCeti.Complex.fderiv_realChart_apply (positive.hasDerivAt_cylindricalEndLift _)]
  simp [Complex.equivRealProdCLM_symm_apply, Complex.equivRealProdCLM_apply]

/-- The derivative of the end lift `φ(s, t) = exp (2π (s + i t))` of the positive plane maps the
unit longitudinal vector to `r (cos (2π t), sin (2π t))`, for the conformal scale `r` of `φ`. -/
theorem fderiv_realChart_positive_one_zero (ζ : ℝ × ℝ) :
    fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0) =
      (endLiftScale ζ * Real.cos (2 * π * ζ.2), endLiftScale ζ * Real.sin (2 * π * ζ.2)) := by
  rw [TauCeti.Complex.fderiv_realChart_apply (positive.hasDerivAt_cylindricalEndLift _),
    endLiftScale_apply]
  simp [cylindricalEndLift_def, Complex.equivRealProdCLM_symm_apply, Complex.exp_re,
    Complex.exp_im, mul_assoc, mul_left_comm]

/-- The squared conformal scale of the end lift is the squared norm of `dφ(ζ)(1, 0)`. -/
theorem sq_endLiftScale_eq_sq_add_sq (ζ : ℝ × ℝ) :
    endLiftScale ζ ^ 2 =
      (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1 ^ 2 +
        (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2 ^ 2 := by
  rw [sq_endLiftScale, TauCeti.Complex.sq_add_sq_fderiv_realChart
    (positive.hasDerivAt_cylindricalEndLift _)]

/-- The **end coordinates** of a point `z` of the plane in the end lift of the positive plane:
`(log ‖w‖ / 2π, arg w / 2π)` for `w` the point `z` read in `ℂ`. Away from the pole the end lift
recovers `z` from them (`realChart_positive_endCoord`). -/
def endLiftCoord (z : ℝ × ℝ) : ℝ × ℝ :=
  ((positive.endCoord (Complex.equivRealProdCLM.symm z)).re,
    (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)

theorem endLiftCoord_apply (z : ℝ × ℝ) :
    endLiftCoord z = ((positive.endCoord (Complex.equivRealProdCLM.symm z)).re,
      (positive.endCoord (Complex.equivRealProdCLM.symm z)).im) :=
  (rfl)

theorem measurable_endLiftCoord : Measurable endLiftCoord := by
  unfold endLiftCoord
  simp_rw [re_endCoord, im_endCoord]
  fun_prop

/-- Off the disc `|w| ≤ e^{2π T}`, a point of the plane lies beyond the height `T` of the end. -/
theorem lt_fst_endLiftCoord_of_exp_lt_norm {T : ℝ} {z : ℝ × ℝ}
    (hz : exp (2 * π * T) < ‖Complex.equivRealProdCLM.symm z‖) : T < (endLiftCoord z).1 := by
  simpa only [endLiftCoord_apply, endSign_positive, one_mul] using
    positive.lt_endSign_mul_re_endCoord_of_exp_lt_norm hz

/-- **Sections of the cylinder in end coordinates are smooth away from the pole.** A `Cⁿ` map of
period one in the angular coordinate, read in the end coordinates of the positive plane, is `Cⁿ`
at every point other than the pole. -/
theorem contDiffAt_comp_endLiftCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {F : ℝ × ℝ → E} (hF : ContDiff ℝ n F) (hFp : ∀ s t, F (s, t + 1) = F (s, t))
    {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ 0) :
    ContDiffAt ℝ n (F ∘ endLiftCoord) z := by
  -- Read `F` as a function of the angular coordinate `t` and the longitudinal coordinate `s`.
  set f : ℝ → ℝ → E := fun t s ↦ F (s, t)
  have hf : Periodic f 1 := fun t ↦ funext fun s ↦ hFp s t
  have hfs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) n (uncurry f) :=
    contMDiff_prod_modelWithCornersSelf_iff.2 (hF.comp (contDiff_snd.prodMk contDiff_fst)).contMDiff
  have hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) n
      (fun w : ℝ × ℝ ↦ (Complex.equivRealProdCLM.symm w,
        (positive.endCoord (Complex.equivRealProdCLM.symm w)).re)) z :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt.prodMk
      ((positive.contDiffAt_re_endCoord hz).comp z
        Complex.equivRealProdCLM.symm.contDiff.contDiffAt).contMDiffAt
  have h := (positive.contMDiffAt_comp_im_endCoord hf hfs hz _).comp z hg
  rw [contMDiffAt_iff_contDiffAt] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by simp [f, endLiftCoord])

/-- The **band coordinates** of a point `z` of the plane: its end coordinates `(s, t)`
(`endLiftCoord`) with the angular coordinate reduced to `[0, 1)`. Away from the pole they invert
the end lift on the band `ℝ × [0, 1)` (`realChart_positive_endBandCoord`,
`endBandCoord_realChart_positive`). -/
def endBandCoord (z : ℝ × ℝ) : ℝ × ℝ :=
  ((endLiftCoord z).1, Int.fract (endLiftCoord z).2)

theorem endBandCoord_apply (z : ℝ × ℝ) :
    endBandCoord z = ((endLiftCoord z).1, Int.fract (endLiftCoord z).2) :=
  (rfl)

/-- The band coordinates lie in the band `ℝ × [0, 1)`. -/
theorem endBandCoord_mem (z : ℝ × ℝ) : endBandCoord z ∈ (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1 :=
  ⟨mem_univ _, Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem measurable_endBandCoord : Measurable endBandCoord :=
  measurable_endLiftCoord.fst.prodMk (measurable_fract.comp measurable_endLiftCoord.snd)

/-- A map of period one in the angular coordinate takes the same value at the end coordinates and
at the band coordinates of a point. -/
theorem apply_endLiftCoord_eq_apply_endBandCoord {α : Type*} {ξ : ℝ × ℝ → α}
    (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (z : ℝ × ℝ) :
    ξ (endLiftCoord z) = ξ (endBandCoord z) := by
  rw [endBandCoord_apply, Periodic.apply_fract (f := fun t ↦ ξ (_, t)) (hξp _), Prod.mk.eta]

/-- Away from the pole, the end lift inverts the band coordinates. -/
theorem realChart_positive_endBandCoord {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ 0) :
    realChart positive.cylindricalEndLift (endBandCoord z) = z := by
  rw [← apply_endLiftCoord_eq_apply_endBandCoord realChart_positive_add_one]
  exact realChart_positive_endCoord hz

/-- The band coordinates invert the end lift on the band `ℝ × [0, 1)`. -/
theorem endBandCoord_realChart_positive {ζ : ℝ × ℝ} (hζ : ζ.2 ∈ Ico (0 : ℝ) 1) :
    endBandCoord (realChart positive.cylindricalEndLift ζ) = ζ := by
  obtain ⟨s, t⟩ := ζ
  obtain ⟨k, hk₁, hk₂⟩ := exists_endCoord_realChart_positive s t
  rw [endBandCoord_apply, endLiftCoord_apply, hk₁, hk₂]
  ext
  · rfl
  · simp [Int.fract_eq_self.2 hζ]

/-- The end lift never meets the pole. -/
theorem equivRealProdCLM_symm_realChart_positive_ne_zero (ζ : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ) ≠ 0 := by
  rw [TauCeti.Complex.equivRealProdCLM_symm_realChart]
  exact positive.cylindricalEndLift_ne_zero _

/-- **Sections of the cylinder in band coordinates are smooth away from the pole.** A `Cⁿ` map
of period one in the angular coordinate, read in the band coordinates of the positive plane, is
`Cⁿ` at every point other than the pole. -/
theorem contDiffAt_comp_endBandCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {F : ℝ × ℝ → E} (hF : ContDiff ℝ n F) (hFp : ∀ s t, F (s, t + 1) = F (s, t))
    {z : ℝ × ℝ} (hz : z ≠ 0) : ContDiffAt ℝ n (F ∘ endBandCoord) z :=
  (contDiffAt_comp_endLiftCoord hF hFp (by simpa using hz)).congr_of_eventuallyEq
    (.of_forall fun y ↦ (apply_endLiftCoord_eq_apply_endBandCoord hFp y).symm)

/-- **The end lift as a conformal band chart.** The end lift `φ(s, t) = exp (2π (s + i t))` of the
positive plane is a conformal band chart of the plane, with conformal scale `endLiftScale`, band
coordinates `endBandCoord` and center the pole. -/
def endLiftBandChart : ConformalBandChart (univ : Set (ℝ × ℝ)) where
  chart := realChart positive.cylindricalEndLift
  scale := endLiftScale
  bandCoord := endBandCoord
  center := 0
  contDiff_chart := contDiff_realChart positive.contDiff_cylindricalEndLift
  chart_add_one := realChart_positive_add_one
  continuous_scale := continuous_endLiftScale
  scale_pos := endLiftScale_pos
  fderiv_chart_zero_one := fderiv_realChart_positive_zero_one
  sq_scale := sq_endLiftScale_eq_sq_add_sq
  chart_ne_center ζ h := equivRealProdCLM_symm_realChart_positive_ne_zero ζ (by simp [h])
  measurable_bandCoord := measurable_endBandCoord
  bandCoord_mem := endBandCoord_mem
  chart_bandCoord hz := realChart_positive_endBandCoord (by simpa using hz)
  bandCoord_chart := endBandCoord_realChart_positive
  bandCoord_center := by simp [endBandCoord_apply, endLiftCoord_apply, PSSPlane.endCoord_def]
  ae_mem := ae_of_all _ mem_univ

@[simp]
theorem endLiftBandChart_chart :
    endLiftBandChart.chart = realChart positive.cylindricalEndLift :=
  (rfl)

@[simp]
theorem endLiftBandChart_scale : endLiftBandChart.scale = endLiftScale :=
  (rfl)

@[simp]
theorem endLiftBandChart_bandCoord : endLiftBandChart.bandCoord = endBandCoord :=
  (rfl)

@[simp]
theorem endLiftBandChart_center : endLiftBandChart.center = 0 :=
  (rfl)

/-- The end lift of the positive plane is smooth. -/
theorem contDiff_endLiftBandChart_chart {n : WithTop ℕ∞} :
    ContDiff ℝ n endLiftBandChart.chart := by
  rw [endLiftBandChart_chart]
  exact contDiff_realChart positive.contDiff_cylindricalEndLift

/-- The derivative of the end lift `φ` of the positive plane along `∂s`, read in `ℂ`, is the complex
derivative `φ'`. -/
theorem equivRealProdCLM_symm_fderiv_endLiftBandChart_chart (s t : ℝ) :
    Complex.equivRealProdCLM.symm (fderiv ℝ endLiftBandChart.chart (s, t) (1, 0)) =
      deriv positive.cylindricalEndLift (s + t * Complex.I) := by
  rw [endLiftBandChart_chart, TauCeti.Complex.fderiv_realChart_apply
    ((positive.hasDerivAt_cylindricalEndLift _).differentiableAt.hasDerivAt)]
  simp [Complex.equivRealProdCLM_symm_apply]

/-- **The rotation part of the end lift as a band chart.** The derivative of the end lift of the
positive plane along `∂s`, divided by the conformal scale, is the unit vector
`(cos (2π t), sin (2π t))`. -/
theorem inv_scale_smul_fderiv_endLiftBandChart_chart (ζ : ℝ × ℝ) :
    (endLiftBandChart.scale ζ)⁻¹ • fderiv ℝ endLiftBandChart.chart ζ (1, 0) =
      (Real.cos (2 * π * ζ.2), Real.sin (2 * π * ζ.2)) := by
  have hr := (endLiftScale_pos ζ).ne'
  rw [endLiftBandChart_chart, endLiftBandChart_scale, fderiv_realChart_positive_one_zero,
    Prod.smul_mk, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hr, inv_mul_cancel_left₀ hr]

/-- **The end lift leaves every compact set.** Since `|φ(s, t)| = exp (2π s)`, for every compact
subset `K` of the plane there is a height beyond which the end lift misses `K`
(`TauCeti.Floer.PSSPlane.exists_forall_le_fst_realChart_positive_cylindricalEndLift_notMem`, read
through the end lift as a band chart). -/
theorem exists_forall_le_fst_endLiftBandChart_chart_notMem (K : Set (ℝ × ℝ))
    (hK : IsCompact K) : ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → endLiftBandChart.chart ζ ∉ K := by
  simpa only [endLiftBandChart_chart] using
    exists_forall_le_fst_realChart_positive_cylindricalEndLift_notMem K hK

/-- Beyond the height `0` of the end lift, its weighted conformal scale `r √ρ` is at least `1`,
read through the end lift as a band chart
(`TauCeti.Floer.PSSPlane.one_le_endLiftScale_mul_sqrt_cylindricalWeight`). -/
theorem one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    1 ≤ endLiftBandChart.scale ζ * √(cylindricalWeight (endLiftBandChart.chart ζ)) := by
  rw [endLiftBandChart_scale, endLiftBandChart_chart]
  exact one_le_endLiftScale_mul_sqrt_cylindricalWeight hζ

/-- The weighted conformal scale `r √ρ` of the end lift is at most `2π`: the area factor `ρ r²` of
the cylindrical metric read in the end lift is at most `4π²`. -/
theorem endLiftBandChart_scale_mul_sqrt_cylindricalWeight_le_two_mul_pi (ζ : ℝ × ℝ) :
    endLiftBandChart.scale ζ * √(cylindricalWeight (endLiftBandChart.chart ζ)) ≤ 2 * π := by
  refine endLiftBandChart.scale_mul_sqrt_le_of_mul_sq_le (by positivity) ?_
  rw [endLiftBandChart_scale, endLiftBandChart_chart, sq_endLiftScale]
  linarith [cylindricalWeight_mul_det_fderiv_realChart_cylindricalEndLift_le positive ζ]

/-- The weighted conformal scale of the end lift at the height `s` is `2π / √(1 + exp (-4π s))`:
the conformal scale is `2π |w|` and the weight `(1 + |w|²)⁻¹`, for `|w| = exp (2π s)`. -/
theorem endLiftBandChart_scale_mul_sqrt_cylindricalWeight (ζ : ℝ × ℝ) :
    endLiftBandChart.scale ζ * √(cylindricalWeight (endLiftBandChart.chart ζ)) =
      2 * π / √(1 + Real.exp (-(4 * π * ζ.1))) := by
  have he : Real.exp (2 * π * ζ.1) ^ 2 * Real.exp (-(4 * π * ζ.1)) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    ring_nf
  -- `√(1 + |w|²) = |w| √(1 + |w|⁻²)` for `|w| = exp (2π s)`.
  have hs : √(1 + Real.exp (2 * π * ζ.1) ^ 2) =
      Real.exp (2 * π * ζ.1) * √(1 + Real.exp (-(4 * π * ζ.1))) := by
    have h : 1 + Real.exp (2 * π * ζ.1) ^ 2 =
        (Real.exp (2 * π * ζ.1) * √(1 + Real.exp (-(4 * π * ζ.1)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linear_combination -he
    rw [h, Real.sqrt_sq (by positivity)]
  rw [endLiftBandChart_scale, endLiftBandChart_chart, endLiftScale_apply, cylindricalWeight_apply,
    norm_symm_realChart_cylindricalEndLift, endSign_positive, one_mul, Real.sqrt_inv, hs]
  field_simp

/-- **The weighted conformal scale of the end lift tends to `2π`** far out on the end, uniformly in
the angular coordinate: the metric `ρ |dw|²` of the plane is asymptotic to `4π²` times the
cylindrical metric `ds² + dt²` of the end. -/
theorem tendsto_endLiftBandChart_scale_mul_sqrt_cylindricalWeight :
    Tendsto (fun ζ ↦ endLiftBandChart.scale ζ * √(cylindricalWeight (endLiftBandChart.chart ζ)))
      (comap Prod.fst atTop) (𝓝 (2 * π)) := by
  simp only [endLiftBandChart_scale_mul_sqrt_cylindricalWeight]
  have h : Tendsto (fun s : ℝ ↦ Real.exp (-(4 * π * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 4 * π))
  have hc : Tendsto (fun s : ℝ ↦ 2 * π / √(1 + Real.exp (-(4 * π * s)))) atTop
      (𝓝 (2 * π / √(1 + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add h).sqrt (by norm_num)
  simpa [Function.comp_def] using hc.comp tendsto_comap

/-! ### The derivative in the end lift -/

section EndLiftDerivative

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The `t`-derivative in the cylindrical metric is bounded by the derivative in the end lift.**
At the point `φ(ζ)` of the end of the plane, with `ζ.1 ≥ 0`, the derivative of any map `w` in the
direction `(0, 1)`, measured in the cylindrical metric `ρ |dw|²` of the plane, is at most the
derivative of `w ∘ φ` at `ζ`. -/
theorem norm_inv_sqrt_smul_fderiv_apply_le_norm_fderiv_comp_realChart_cylindricalEndLift
    (w : ℝ × ℝ → V) {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    ‖(√(cylindricalWeight (realChart positive.cylindricalEndLift ζ)))⁻¹ •
        fderiv ℝ w (realChart positive.cylindricalEndLift ζ) (0, 1)‖ ≤
      ‖fderiv ℝ (w ∘ realChart positive.cylindricalEndLift) ζ‖ := by
  have h := endLiftBandChart.norm_inv_smul_fderiv_apply_le_norm_fderiv_comp_chart_div w ζ
    (Real.sqrt_nonneg (cylindricalWeight (endLiftBandChart.chart ζ)))
  have hρ := one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight hζ
  rw [endLiftBandChart_chart] at h hρ
  exact h.trans (div_le_self (norm_nonneg _) hρ)

/-- **The derivative in the end lift is bounded by the derivative in the cylindrical metric.** If
the derivative of `w` at the point `φ(ζ)` of the plane is at most `B` in the cylindrical metric
`ρ |dw|²`, then the derivative of `w ∘ φ` at `ζ` is at most `4π B`. -/
theorem norm_fderiv_comp_realChart_cylindricalEndLift_le {w : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w (realChart positive.cylindricalEndLift ζ)) {B : ℝ}
    (hB : ‖(√(cylindricalWeight (realChart positive.cylindricalEndLift ζ)))⁻¹ •
      fderiv ℝ w (realChart positive.cylindricalEndLift ζ)‖ ≤ B) :
    ‖fderiv ℝ (w ∘ realChart positive.cylindricalEndLift) ζ‖ ≤ 4 * π * B := by
  have hρ0 : 0 < cylindricalWeight (realChart positive.cylindricalEndLift ζ) :=
    isWeight_cylindricalWeight.pos _ (mem_univ _)
  have h := endLiftBandChart.norm_fderiv_comp_chart_le (ζ := ζ) (B := B)
    (by rwa [endLiftBandChart_chart]) (Real.sqrt_pos.2 hρ0) (by rwa [endLiftBandChart_chart])
  have hρr := endLiftBandChart_scale_mul_sqrt_cylindricalWeight_le_two_mul_pi ζ
  rw [endLiftBandChart_chart, endLiftBandChart_scale] at h hρr
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  calc _ ≤ _ := h
    _ ≤ 2 * B * (2 * π) := by gcongr
    _ = 4 * π * B := by ring

/-- **The derivative in the cylindrical metric is bounded by the derivative in the end lift.** At
the point `φ(ζ)` of the end of the plane, with `ζ.1 ≥ 0`, the derivative of `w`, measured in the
cylindrical metric `ρ |dw|²` of the plane, is at most twice the derivative of `w ∘ φ` at `ζ`. -/
theorem norm_inv_sqrt_smul_fderiv_le_two_mul_norm_fderiv_comp_realChart_cylindricalEndLift
    {w : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1)
    (hw : DifferentiableAt ℝ w (realChart positive.cylindricalEndLift ζ)) :
    ‖(√(cylindricalWeight (realChart positive.cylindricalEndLift ζ)))⁻¹ •
        fderiv ℝ w (realChart positive.cylindricalEndLift ζ)‖ ≤
      2 * ‖fderiv ℝ (w ∘ realChart positive.cylindricalEndLift) ζ‖ := by
  have h := endLiftBandChart.norm_inv_smul_fderiv_le_two_mul_norm_fderiv_comp_chart_div (w := w)
    (ζ := ζ) (by rwa [endLiftBandChart_chart])
    (Real.sqrt_nonneg (cylindricalWeight (endLiftBandChart.chart ζ)))
  have hρ := one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight hζ
  rw [endLiftBandChart_chart] at h hρ
  exact h.trans (div_le_self (by positivity) hρ)

/-- **A bounded derivative on the end is a bounded derivative in the cylindrical metric.** Let `u`
be a `C¹` map of the plane, with the derivative of its reading `u ∘ φ` in the end lift bounded on
the band `[b, ∞) × [0, 1]`. Then `ρ^(-1/2) ‖du‖` is bounded on the plane, for the cylindrical weight
`ρ`. -/
theorem exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le {u : ℝ × ℝ → V}
    (hu : ContDiff ℝ 1 u) {b C : ℝ} (hub : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) ζ‖ ≤ C) :
    ∃ C, ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ C := by
  -- On a compact disc this is continuity; beyond it, the derivative is read in the end lift.
  obtain ⟨C₀, hC₀⟩ := (isCompact_setOf_norm_equivRealProdCLM_symm_le
    (Real.exp (2 * π * max b 0))).exists_bound_of_continuousOn
    (((isWeight_cylindricalWeight.continuousOn.sqrt.inv₀ fun z hz ↦
      (Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos z hz)).ne').smul
        (hu.continuous_fderiv one_ne_zero).continuousOn).mono (subset_univ _))
  refine ⟨max C₀ (2 * C), fun z ↦ ?_⟩
  rcases le_or_gt ‖Complex.equivRealProdCLM.symm z‖ (Real.exp (2 * π * max b 0)) with hz | hz
  · exact (hC₀ z hz).trans (le_max_left _ _)
  obtain ⟨ζ, hζ, hζt, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq hz
  rw [endSign_positive, one_mul, max_lt_iff] at hζ
  refine (norm_inv_sqrt_smul_fderiv_le_two_mul_norm_fderiv_comp_realChart_cylindricalEndLift
    hζ.2.le (hu.differentiable one_ne_zero _)).trans (le_max_of_le_right ?_)
  gcongr
  exact hub ζ hζ.1.le (Ico_subset_Icc_self hζt)

end EndLiftDerivative

/-! ### Limits at infinity, read in the end lift -/

section EndLiftLimit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Limits at infinity are read in the end lift.** A function on the plane converges at infinity
if its reading in the end lift of the positive plane converges as `s → ∞` and `t → t₀`, for every
`t₀ ∈ [0, 1]`. -/
theorem tendsto_cocompact_of_forall_tendsto_comp_realChart {X : Type*} {f : ℝ × ℝ → X}
    {l : Filter X} (h : ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (f ∘ realChart positive.cylindricalEndLift) (atTop ×ˢ 𝓝 t) l) :
    Tendsto f (cocompact (ℝ × ℝ)) l := by
  refine fun S hS ↦ mem_map.2 ?_
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1
    (isCompact_Icc.mem_prod_nhdsSet_of_forall fun t ht ↦ h t ht hS)
  obtain ⟨T, hT⟩ := mem_atTop_sets.1 hA
  filter_upwards [(isCompact_setOf_norm_equivRealProdCLM_symm_le
    (Real.exp (2 * π * T))).compl_mem_cocompact] with z hz
  obtain ⟨ζ, hζ, hζ₂, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq (not_le.1 hz)
  exact hAB ⟨hT ζ.1 (by simpa using hζ.le), subset_of_mem_nhdsSet hB (Ico_subset_Icc_self hζ₂)⟩

/-- **Derivatives at infinity are read in the end lift.** If the derivative of a differentiable
function on the plane, read in the end lift of the positive plane, converges to zero as `s → ∞` and
`t → t₀`, for every `t₀ ∈ [0, 1]`, then its derivative in the cylindrical metric converges to zero
at infinity. -/
theorem tendsto_inv_sqrt_mul_norm_fderiv_cocompact {f : ℝ × ℝ → V}
    (hf : Differentiable ℝ f) (h : ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fderiv ℝ (f ∘ realChart positive.cylindricalEndLift)) (atTop ×ˢ 𝓝 t) (𝓝 0)) :
    Tendsto (fun z ↦ (√(cylindricalWeight z))⁻¹ * ‖fderiv ℝ f z‖) (cocompact (ℝ × ℝ)) (𝓝 0) := by
  refine tendsto_cocompact_of_forall_tendsto_comp_realChart fun t ht ↦ ?_
  refine squeeze_zero' (.of_forall fun ζ ↦ by rw [comp_apply]; positivity) ?_
    (by simpa using (h t ht).norm.const_mul 2)
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop 0)] with ζ hζ
  have h := norm_inv_sqrt_smul_fderiv_le_two_mul_norm_fderiv_comp_realChart_cylindricalEndLift hζ
    (hf (realChart positive.cylindricalEndLift ζ))
  rwa [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h

end EndLiftLimit

/-! ### The end cutoff -/

section EndCutoff

/-- The **end cutoff** of the plane at the height `T`: the radial cutoff
`ψ(exp (-4π T) |w|² - 1)`, for the smooth transition function `ψ`. Read in the end lift it is
`ψ(exp (4π (s - T)) - 1)`, which vanishes below the height `T - 1`
(`endCutoff_realChart_positive_eq_zero`) and is one beyond the height `T + 1`
(`endCutoff_realChart_positive_eq_one`). -/
def endCutoff (T : ℝ) (z : ℝ × ℝ) : ℝ :=
  smoothTransition (-1 + Real.exp (-(4 * π * T)) * ‖Complex.equivRealProdCLM.symm z‖ ^ 2)

theorem endCutoff_apply (T : ℝ) (z : ℝ × ℝ) :
    endCutoff T z =
      smoothTransition (-1 + Real.exp (-(4 * π * T)) * ‖Complex.equivRealProdCLM.symm z‖ ^ 2) :=
  (rfl)

/-- The end cutoffs are smooth. -/
theorem contDiff_endCutoff (T : ℝ) {n : ℕ∞} : ContDiff ℝ n (endCutoff T) := by
  have h := smoothTransition.contDiff_add_mul_norm_sub_sq_comp (n := n)
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) 0 (-1) (Real.exp (-(4 * π * T)))
  simp only [sub_zero] at h
  exact h

/-- The end cutoffs are nonnegative. -/
theorem endCutoff_nonneg (T : ℝ) (z : ℝ × ℝ) : 0 ≤ endCutoff T z :=
  smoothTransition.nonneg _

/-- The end cutoffs are at most one. -/
theorem endCutoff_le_one (T : ℝ) (z : ℝ × ℝ) : endCutoff T z ≤ 1 :=
  smoothTransition.le_one _

/-- The argument `exp (-4π T) |w|² - 1` of the end cutoff at the height `T` is
`exp (-4π T) (|w|² - exp (4π T))`, so its sign compares `|w|²` with `exp (4π T)`. -/
private theorem endCutoffArg_eq_mul_sub (T s : ℝ) :
    -1 + Real.exp (-(4 * π * T)) * s = Real.exp (-(4 * π * T)) * (s - Real.exp (4 * π * T)) := by
  rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  ring

/-- The end cutoff at the height `T` vanishes near every point of the disc
`|w|² < exp (4π T)`. -/
theorem endCutoff_eventuallyEq_zero_of_norm_sq_lt {T : ℝ} {z : ℝ × ℝ}
    (hz : ‖Complex.equivRealProdCLM.symm z‖ ^ 2 < Real.exp (4 * π * T)) :
    endCutoff T =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hc : Continuous fun z : ℝ × ℝ ↦ ‖Complex.equivRealProdCLM.symm z‖ ^ 2 := by fun_prop
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hz] with z' hz'
  rw [endCutoff_apply, endCutoffArg_eq_mul_sub]
  exact smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 hz'.le))

/-- The end cutoff at the height `T` is one where `|w|² ≥ 2 exp (4π T)`. -/
theorem endCutoff_eq_one_of_two_mul_exp_le_norm_sq {T : ℝ} {z : ℝ × ℝ}
    (hz : 2 * Real.exp (4 * π * T) ≤ ‖Complex.equivRealProdCLM.symm z‖ ^ 2) :
    endCutoff T z = 1 := by
  rw [endCutoff_apply, endCutoffArg_eq_mul_sub]
  refine smoothTransition.one_of_one_le ?_
  calc (1 : ℝ) = Real.exp (-(4 * π * T)) * Real.exp (4 * π * T) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ ≤ _ := by gcongr; linarith

/-- Read in the end lift, the argument of the end cutoff at the height `T` is
`exp (4π (s - T)) - 1`. -/
private theorem endCutoffArg_realChart_positive (T : ℝ) (ζ : ℝ × ℝ) :
    -1 + Real.exp (-(4 * π * T)) *
        ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ) - 0‖ ^ 2 =
      Real.exp (4 * π * (ζ.1 - T)) - 1 := by
  rw [sub_zero, norm_symm_realChart_cylindricalEndLift, endSign_positive, one_mul, sq,
    ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- Below the height `T - 1` of the end lift, the argument of the end cutoff is negative. -/
private theorem endCutoffArg_realChart_positive_neg {T : ℝ} {ζ : ℝ × ℝ} (h : ζ.1 ≤ T - 1) :
    -1 + Real.exp (-(4 * π * T)) *
      ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ) - 0‖ ^ 2 < 0 := by
  rw [endCutoffArg_realChart_positive]
  have : Real.exp (4 * π * (ζ.1 - T)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  linarith

/-- Beyond the height `T + 1` of the end lift, the argument of the end cutoff is at least one. -/
private theorem one_le_endCutoffArg_realChart_positive {T : ℝ} {ζ : ℝ × ℝ} (h : T + 1 ≤ ζ.1) :
    1 ≤ -1 + Real.exp (-(4 * π * T)) *
      ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ) - 0‖ ^ 2 := by
  rw [endCutoffArg_realChart_positive]
  have : 1 + 4 * π ≤ Real.exp (4 * π * (ζ.1 - T)) :=
    (Real.add_one_le_exp _).trans' (by rw [add_comm]) |>.trans
      (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))
  linarith [Real.two_le_pi]

/-- The end cutoff at the height `T` vanishes below the height `T - 1` of the end lift. -/
theorem endCutoff_realChart_positive_eq_zero {T : ℝ} {ζ : ℝ × ℝ} (h : ζ.1 ≤ T - 1) :
    endCutoff T (realChart positive.cylindricalEndLift ζ) = 0 := by
  simpa only [endCutoff_apply, sub_zero] using
    smoothTransition.zero_of_nonpos (endCutoffArg_realChart_positive_neg h).le

/-- The end cutoff at the height `T` is one beyond the height `T + 1` of the end lift. -/
theorem endCutoff_realChart_positive_eq_one {T : ℝ} {ζ : ℝ × ℝ} (h : T + 1 ≤ ζ.1) :
    endCutoff T (realChart positive.cylindricalEndLift ζ) = 1 := by
  simpa only [endCutoff_apply, sub_zero] using
    smoothTransition.one_of_one_le (one_le_endCutoffArg_realChart_positive h)

/-- The derivative of the end cutoff at the height `T` vanishes below the height `T - 1` and
beyond the height `T + 1` of the end lift. -/
theorem fderiv_endCutoff_realChart_positive_eq_zero {T : ℝ} {ζ : ℝ × ℝ}
    (h : ζ.1 ≤ T - 1 ∨ T + 1 ≤ ζ.1) :
    fderiv ℝ (endCutoff T) (realChart positive.cylindricalEndLift ζ) = 0 := by
  have h := smoothTransition.fderiv_add_mul_norm_sub_sq_comp_eq_zero
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
    (h.imp (fun h ↦ (endCutoffArg_realChart_positive_neg h).le)
      one_le_endCutoffArg_realChart_positive)
  simp only [sub_zero] at h
  exact h

/-- **Bounds on the end cutoffs.** One positive bound for the end cutoffs at every height `T`, in
the form of the bounds on the jet coefficient of the transfer along the end lift
(`exists_forall_norm_transferCoeff_endCutoff_le`). -/
theorem exists_endCutoff_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ T z, Complex.equivRealProdCLM.symm z ≠ 0 →
      |endCutoff T z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z‖ *
        (√(cylindricalWeight z) * |endCutoff T z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z‖ * ‖fderiv ℝ (endCutoff T) z‖ ≤ B := by
  obtain ⟨L, hL⟩ := smoothTransition.exists_forall_norm_deriv_le
  set Φ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hLΦ : 0 ≤ 2 * L * (1 + |(-1 : ℝ)|) * ‖Φ‖ := by positivity
  refine ⟨1 + 2 * L * (1 + |(-1 : ℝ)|) * ‖Φ‖, by positivity, fun T z _ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (smoothTransition.abs_le_one _).trans (le_add_of_nonneg_right hLΦ)
  · -- `|w| √ρ ≤ 1`, since `ρ = (1 + |w|²)⁻¹`.
    set w := Complex.equivRealProdCLM.symm z
    have hρ : ‖w‖ * √(cylindricalWeight z) ≤ 1 := by
      rw [cylindricalWeight_apply, Real.sqrt_inv, ← div_eq_mul_inv,
        div_le_one (Real.sqrt_pos.2 (by positivity))]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hβ := smoothTransition.abs_le_one
      (-1 + Real.exp (-(4 * π * T)) * ‖Complex.equivRealProdCLM.symm z‖ ^ 2)
    calc ‖w‖ * (√(cylindricalWeight z) * |endCutoff T z|)
        = ‖w‖ * √(cylindricalWeight z) * |endCutoff T z| := by ring
      _ ≤ 1 * 1 := mul_le_mul hρ hβ (abs_nonneg _) zero_le_one
      _ ≤ _ := by linarith
  · have h := smoothTransition.norm_sub_mul_norm_fderiv_add_mul_norm_sub_sq_comp_le hL Φ 0 (-1)
      (Real.exp (-(4 * π * T))) z
    simp only [sub_zero] at h
    exact h.trans (le_add_of_nonneg_left zero_le_one)

end EndCutoff

/-! ### The transfer with an end cutoff -/

section EndCutoffTransfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The jet coefficients of the transfers along the end lift with the end cutoffs are bounded,
uniformly in the height. -/
theorem exists_forall_norm_transferCoeff_endCutoff_le :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ T ζ,
      ‖endLiftBandChart.transferCoeff (V := V) cylindricalWeight (endCutoff T) ζ‖ ≤ τ := by
  obtain ⟨B, hB0, hB⟩ := exists_endCutoff_bound
  refine ⟨2 * π * B + 2 * π * B + 2 * B, by positivity, fun T ζ ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hB T _ (equivRealProdCLM_symm_realChart_positive_ne_zero ζ)
  refine (endLiftBandChart.norm_transferCoeff_le _ _ ζ).trans ?_
  rw [endLiftBandChart_chart, endLiftBandChart_scale, endLiftScale_eq_mul_norm]
  nlinarith [Real.pi_pos]

/-- Beyond the height `T + 1` of the end lift, where the end cutoff at the height `T` is `1` to
first order, the transfer with it has the jet coefficient of the transfer with the cutoff `1`. -/
theorem transferCoeff_endCutoff_of_add_one_le {T : ℝ} {ζ : ℝ × ℝ} (hζ : T + 1 ≤ ζ.1) :
    endLiftBandChart.transferCoeff (V := V) cylindricalWeight (endCutoff T) ζ =
      endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ :=
  endLiftBandChart.transferCoeff_eq_of_eq_one (endCutoff_realChart_positive_eq_one hζ)
    (fderiv_endCutoff_realChart_positive_eq_zero (Or.inr hζ))

/-- Below the height `T - 1` of the end lift, where the end cutoff at the height `T` vanishes to
first order, the jet coefficient of the transfer with it vanishes. -/
theorem transferCoeff_endCutoff_of_le_sub_one {T : ℝ} {ζ : ℝ × ℝ} (hζ : ζ.1 ≤ T - 1) :
    endLiftBandChart.transferCoeff (V := V) cylindricalWeight (endCutoff T) ζ = 0 :=
  endLiftBandChart.transferCoeff_eq_zero_of_eq_zero (endCutoff_realChart_positive_eq_zero hζ)
    (fderiv_endCutoff_realChart_positive_eq_zero (Or.inl hζ))

/-- The jet coefficient of the transfer along the end lift with an end cutoff is essentially
bounded. -/
theorem memLp_transferCoeff_endCutoff (T : ℝ) :
    MemLp (endLiftBandChart.transferCoeff (V := V) cylindricalWeight (endCutoff T)) ∞
      StripSobolev.stripMeasure :=
  memLp_top_of_bound
    (endLiftBandChart.continuous_transferCoeff (contDiff_endCutoff T)
      ((Real.continuous_sqrt.comp (continuous_cylindricalWeight.comp
        endLiftBandChart.continuous_chart)).mul
        ((contDiff_endCutoff T (n := 0)).continuous.comp endLiftBandChart.continuous_chart))
      ).aestronglyMeasurable _
    (ae_of_all _ (exists_forall_norm_transferCoeff_endCutoff_le.choose_spec.2 T))

/-- **The far-end transfer.** The transfer along the end lift with the end cutoff at the height
`1`, which vanishes below the height `0` of the end lift and is `1` beyond the height `2`, as a
bounded operator from `W^{1,2}` of the cylinder to `W^{1,2}` of the plane
(`ConformalBandChart.transfer_mem_H1`). -/
def farEndTransfer : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V univ cylindricalWeight :=
  endLiftBandChart.transferH1 (fun _ hξ hξp _ hz ↦ contDiffAt_comp_endBandCoord hξ hξp hz)
    (contDiff_endCutoff 1) (fun z _ _ ↦ mem_univ z) (memLp_transferCoeff_endCutoff 1)

/-- As an `L²` jet, the far-end transfer is the transfer along the end lift with the end cutoff at
the height `1`. -/
@[simp]
theorem coe_farEndTransfer (x : CylinderSobolev.H1 V) :
    (farEndTransfer x : Lp (V × V × V) 2 (volume.restrict (univ : Set (ℝ × ℝ)))) =
      endLiftBandChart.transfer cylindricalWeight (endCutoff 1)
        (x : Lp (V × V × V) 2 StripSobolev.stripMeasure) :=
  ConformalBandChart.coe_transferH1 _ _ _ _ _ x

end EndCutoffTransfer

end TauCeti.Floer.PSSPlane
