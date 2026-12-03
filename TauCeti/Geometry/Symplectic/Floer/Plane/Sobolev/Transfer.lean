/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Transfer between the cylinder and a PSS plane along the end lift

The linearized Floer operator of a PSS plane is realized on the Sobolev space `W^{1,2}(ℂ, V)` of
the metric that is Euclidean near the pole and cylindrical on the end
(`TauCeti.ConformalSobolev.H1 V univ ρ` for the cylindrical weight
`ρ = TauCeti.Floer.PSSPlane.cylindricalWeight`), written in the coordinate `w` of `ℂ`, while the
operator of a Floer cylinder lives on `W^{1,2}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.H1`). Gluing
a cylinder to the end of a plane splices a right inverse along the plane with one along the
cylinder, and this file supplies the change of coordinates the splicing needs: it moves `L²`
functions and `W^{1,2}` sections from the strip `ℝ × [0, 1]` to the plane along the end lift
`φ(s, t) = exp (2π (s + i t))` of the positive plane, and identifies the first-order operators on
the two sides. It is the counterpart for the PSS plane of the transfer along an end chart of the
pair of pants, `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer`.

The end lift is holomorphic, of period one in the angular coordinate, and maps the band
`ℝ × [0, 1)` bijectively onto the plane with the pole removed
(`TauCeti.Floer.PSSPlane.image_realChart_positive_univ_prod_Ico`); the part `s < 0` of the band
covers the unit disc. Its inverse on the band is given by the **band coordinates**
`TauCeti.Floer.PSSPlane.endBandCoord`, the end coordinates `(log ‖w‖ / 2π, arg w / 2π)`
(`TauCeti.Floer.PSSPlane.endLiftCoord`) with the angular coordinate reduced to `[0, 1)`. The
derivative of `φ` at `ζ` is a rotation followed by multiplication by the **conformal scale**
`r(ζ) = 2π exp (2π s)` (`TauCeti.Floer.PSSPlane.endLiftScale`), whose square is the Jacobian.

* **The `L²` isometry.** By the change of variables formula
  (`TauCeti.Floer.PSSPlane.lintegral_eq_lintegral_realChart_positive`), `h ↦ (h / r) ∘ ψ`, for the
  band coordinates `ψ`, is a linear isometric equivalence `TauCeti.Floer.PSSPlane.endLiftLp` from
  `L²` of the strip onto `L²` of the plane, with inverse `g ↦ r · (g ∘ φ)`. Since the `L²` norm of
  `D ξ` for a first-order operator `D = ∂s + J ∂t + C` is conformally invariant, this is the change
  of variables for the values of first-order operators.
* **Transfer of sections.** For a cutoff `β` on the plane, a test section `ξ` of the cylinder
  becomes the test section `β · (ξ ∘ ψ)` of the plane, set to `0` at the pole
  (`TauCeti.Floer.PSSPlane.endTransferSection`,
  `TauCeti.Floer.PSSPlane.endTransferSection_mem_testSection`). By the chain rule its conformal jet
  `(√ρ ξ', ∂s ξ', ∂t ξ')` at `φ(ζ)` is `1 / r(ζ)` times a linear image of the jet
  `(ξ, ∂s ξ, ∂t ξ)` of `ξ` at `ζ`, under the **jet coefficient of the transfer**
  `TauCeti.Floer.PSSPlane.endTransferCoeff`
  (`TauCeti.Floer.PSSPlane.jet_smul_comp_endLiftCoord_realChart_positive`). This coefficient is
  `β(φ)` times the one for the cutoff `1`, plus a term that only reads the value of a jet and
  involves the derivative of `β` (`TauCeti.Floer.PSSPlane.endTransferCoeff_apply_eq_smul_add`).
* **Transfer of `W^{1,2}`.** If `|β|`, `|w| √ρ |β|` and `|w| ‖dβ‖` are bounded, the jet coefficient
  is bounded (`TauCeti.Floer.PSSPlane.norm_endTransferCoeff_le_of_bound`), and its first-order
  operator followed by the `L²` isometry, `TauCeti.Floer.PSSPlane.endTransfer`, sends the jet of
  every test section of the cylinder to the conformal jet of its transfer
  (`TauCeti.Floer.PSSPlane.endTransfer_jetLp_ae_eq`). Hence it maps `W^{1,2}(ℝ × S¹, V)` into
  `W^{1,2}(ℂ, V)` (`TauCeti.Floer.PSSPlane.endTransfer_mem_H1`).
* **Operators along the transfer.** A first-order operator on the plane with an essentially
  bounded coefficient field `M` on conformal jets, applied after the transfer, is the `L²` isometry
  applied after the first-order operator on the strip with coefficient field
  `ζ ↦ M(φ(ζ)) ∘ endTransferCoeff β ζ` (`TauCeti.Floer.PSSPlane.jetOperator_endTransfer`).
* **The end cutoffs.** The end cutoff at the height `T` (`TauCeti.Floer.PSSPlane.endCutoff`) is
  the radial cutoff `ψ(exp (-4π T) |w|² - 1)`, for the smooth transition function `ψ`. Read in the
  end lift it vanishes below the height `T - 1` and is one beyond the height `T + 1`, and it
  satisfies the bounds of `TauCeti.Floer.PSSPlane.endTransfer_mem_H1` uniformly in `T`
  (`TauCeti.Floer.PSSPlane.exists_endCutoff_bound`). Beyond the height `T + 1` the jet coefficient
  of the transfer with it is that of the cutoff `1`
  (`TauCeti.Floer.PSSPlane.endTransferCoeff_endCutoff_of_add_one_le`). The transfer with the end
  cutoff at the height `1` is a bounded operator `TauCeti.Floer.PSSPlane.farEndTransfer` from
  `W^{1,2}(ℝ × S¹, V)` to `W^{1,2}(ℂ, V)`.

These are the coordinate changes that a right inverse of the linearized operator along the
pre-glued plane `TauCeti.Floer.PSSPlane.preglueEnd x u v R`, bounded independently of `R`, is
spliced from, as for the pair of pants in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing`; that splicing is not treated here.

## Main definitions

* `TauCeti.Floer.PSSPlane.endLiftLp`: the `L²` isometry between the strip and the plane.
* `TauCeti.Floer.PSSPlane.endTransfer β`: the transfer of `L²` jets along the end lift with the
  cutoff `β`.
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

/-- The square of the conformal scale of the end lift is its Jacobian. -/
theorem sq_endLiftScale (ζ : ℝ × ℝ) :
    endLiftScale ζ ^ 2 = (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det := by
  rw [det_fderiv_realChart_cylindricalEndLift, endLiftScale_eq_mul_norm]

/-- The complex derivative of the end lift of the positive plane at the point `ζ` of the
cylinder. -/
private theorem hasDerivAt_cylindricalEndLift_positive (ζ : ℝ × ℝ) :
    HasDerivAt positive.cylindricalEndLift
      ((2 * π * positive.endSign : ℝ) *
        positive.cylindricalEndLift (Complex.equivRealProdCLM.symm ζ))
      (Complex.equivRealProdCLM.symm ζ) :=
  positive.hasDerivAt_cylindricalEndLift _

/-- The derivative of the end lift along `(0, 1)` is `dφ(ζ)(1, 0)` turned by a right angle. -/
theorem fderiv_realChart_positive_zero_one (ζ : ℝ × ℝ) :
    fderiv ℝ (realChart positive.cylindricalEndLift) ζ (0, 1) =
      (-(fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2,
        (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1) := by
  rw [TauCeti.Complex.fderiv_realChart_apply (hasDerivAt_cylindricalEndLift_positive ζ),
    TauCeti.Complex.fderiv_realChart_apply (hasDerivAt_cylindricalEndLift_positive ζ)]
  simp [Complex.equivRealProdCLM_symm_apply, Complex.equivRealProdCLM_apply]

/-- The squared conformal scale of the end lift is the squared norm of `dφ(ζ)(1, 0)`. -/
theorem sq_endLiftScale_eq_sq_add_sq (ζ : ℝ × ℝ) :
    endLiftScale ζ ^ 2 =
      (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1 ^ 2 +
        (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2 ^ 2 := by
  rw [sq_endLiftScale, TauCeti.Complex.sq_add_sq_fderiv_realChart
    (hasDerivAt_cylindricalEndLift_positive ζ)]

/-- Each component of `dφ(ζ)(1, 0)` is at most the conformal scale in absolute value. -/
theorem abs_fst_fderiv_realChart_positive_le (ζ : ℝ × ℝ) :
    |(fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1| ≤ endLiftScale ζ :=
  abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
    (sq_endLiftScale_eq_sq_add_sq ζ).symm) (endLiftScale_pos ζ).le

/-- Each component of `dφ(ζ)(1, 0)` is at most the conformal scale in absolute value. -/
theorem abs_snd_fderiv_realChart_positive_le (ζ : ℝ × ℝ) :
    |(fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2| ≤ endLiftScale ζ :=
  abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq
    (sq_endLiftScale_eq_sq_add_sq ζ).symm) (endLiftScale_pos ζ).le

/-- The **end coordinates** of a point `z` of the plane in the end lift of the positive plane:
`(log ‖w‖ / 2π, arg w / 2π)` for `w` the point `z` read in `ℂ`. Away from the pole the end lift
recovers `z` from them (`realChart_positive_endLiftCoord`). -/
def endLiftCoord (z : ℝ × ℝ) : ℝ × ℝ :=
  ((positive.endCoord (Complex.equivRealProdCLM.symm z)).re,
    (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)

theorem endLiftCoord_apply (z : ℝ × ℝ) :
    endLiftCoord z = ((positive.endCoord (Complex.equivRealProdCLM.symm z)).re,
      (positive.endCoord (Complex.equivRealProdCLM.symm z)).im) :=
  (rfl)

/-- Away from the pole, the end lift inverts the end coordinates. -/
theorem realChart_positive_endLiftCoord {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ 0) :
    realChart positive.cylindricalEndLift (endLiftCoord z) = z :=
  realChart_positive_endCoord hz

theorem measurable_endLiftCoord : Measurable endLiftCoord := by
  unfold endLiftCoord
  simp_rw [re_endCoord, im_endCoord]
  fun_prop

/-- A map of period one in the angular coordinate, read in the end coordinates and then in the end
lift, is the map itself. -/
theorem comp_endLiftCoord_realChart_positive {α : Type*} {ξ : ℝ × ℝ → α}
    (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) :
    (ξ ∘ endLiftCoord) ∘ realChart positive.cylindricalEndLift = ξ := by
  funext ⟨s, t⟩
  obtain ⟨k, hk₁, hk₂⟩ := exists_endCoord_realChart_positive s t
  rw [comp_apply, comp_apply, endLiftCoord_apply, hk₁, hk₂]
  simpa using (periodic_zero_prodMk_iff.2 fun a b ↦ hξp a b).zsmul k (s, t)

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
  rw [← apply_endLiftCoord_eq_apply_endBandCoord realChart_positive_add_one,
    realChart_positive_endLiftCoord hz]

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

/-- The end lift maps the band `ℝ × [0, 1)` onto the plane with the pole removed. -/
theorem image_realChart_positive_univ_prod_Ico :
    realChart positive.cylindricalEndLift '' ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1) =
      {z | Complex.equivRealProdCLM.symm z ≠ 0} := Set.ext fun z ↦
  ⟨fun ⟨ζ, _, hζ⟩ ↦ hζ ▸ equivRealProdCLM_symm_realChart_positive_ne_zero ζ,
    fun hz ↦ ⟨endBandCoord z, endBandCoord_mem z, realChart_positive_endBandCoord hz⟩⟩

/-! ### The change of variables along the end lift -/

/-- Lebesgue measure on the plane is Lebesgue measure on the plane with the pole removed. -/
private theorem volume_restrict_univ_eq :
    volume.restrict (univ : Set (ℝ × ℝ)) =
      volume.restrict {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 0} := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  rw [Measure.restrict_univ]
  refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
  filter_upwards [Measure.ae_ne volume (0 : ℝ × ℝ)] with z hz h
  exact hz (by rw [← map_zero Complex.equivRealProdCLM, ← h,
    ContinuousLinearEquiv.apply_symm_apply])

/-- **Change of variables along the end lift.** The integral of a function over the plane is the
integral over the strip `ℝ × [0, 1]` of the function read in the end lift `φ`, times the Jacobian
of `φ`. -/
theorem lintegral_eq_lintegral_realChart_positive (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ z in univ, G z =
      ∫⁻ ζ, ENNReal.ofReal (endLiftScale ζ ^ 2) * G (realChart positive.cylindricalEndLift ζ)
        ∂StripSobolev.stripMeasure := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hφ : ContDiff ℝ 1 (realChart positive.cylindricalEndLift) :=
    contDiff_realChart positive.contDiff_cylindricalEndLift
  rw [volume_restrict_univ_eq, ← image_realChart_positive_univ_prod_Ico,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (MeasurableSet.univ.prod measurableSet_Ico)
      (fun ζ _ ↦ (hφ.differentiable one_ne_zero ζ).hasFDerivAt.hasFDerivWithinAt)
      (by simpa using positive.injOn_realChart_cylindricalEndLift 0),
    StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico]
  refine lintegral_congr fun ζ ↦ ?_
  rw [sq_endLiftScale, abs_of_pos (det_fderiv_realChart_cylindricalEndLift_pos positive ζ)]

/-- The end lift is quasi-measure-preserving from the strip to the plane. -/
theorem quasiMeasurePreserving_realChart_positive :
    QuasiMeasurePreserving (realChart positive.cylindricalEndLift) StripSobolev.stripMeasure
      (volume.restrict univ) := by
  have hm : Measurable (realChart positive.cylindricalEndLift) :=
    (contDiff_realChart (n := 0) positive.contDiff_cylindricalEndLift).continuous.measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_⟩
  rw [Measure.map_apply hm hA]
  have h := lintegral_eq_lintegral_realChart_positive (A.indicator 1)
  rw [lintegral_indicator_one hA, h0] at h
  have hmeas : Measurable fun ζ ↦
      ENNReal.ofReal (endLiftScale ζ ^ 2) *
        A.indicator 1 (realChart positive.cylindricalEndLift ζ) :=
    (ENNReal.measurable_ofReal.comp (continuous_endLiftScale.pow 2).measurable).mul
      ((measurable_one.indicator hA).comp hm)
  have hae := (lintegral_eq_zero_iff hmeas).1 h.symm
  refine measure_eq_zero_iff_ae_notMem.2 (hae.mono fun ζ hζ hζA ↦ ?_)
  rw [Pi.zero_apply, mul_eq_zero, ENNReal.ofReal_eq_zero,
    indicator_of_mem (mem_preimage.1 hζA), Pi.one_apply] at hζ
  rcases hζ with h | h
  · exact (pow_pos (endLiftScale_pos ζ) 2).not_ge h
  · exact one_ne_zero h

/-- The band coordinates are quasi-measure-preserving from the plane to the strip. -/
theorem quasiMeasurePreserving_endBandCoord :
    QuasiMeasurePreserving endBandCoord (volume.restrict univ) StripSobolev.stripMeasure := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  refine ⟨measurable_endBandCoord.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_⟩
  rw [Measure.map_apply measurable_endBandCoord hA, Measure.restrict_univ]
  set B : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1
  have hAB : volume (A ∩ B) = 0 := by
    rw [StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico, Measure.restrict_apply hA] at h0
    exact h0
  have hpole : volume ({(0 : ℝ × ℝ)} : Set (ℝ × ℝ)) = 0 := measure_singleton _
  have himage : volume (realChart positive.cylindricalEndLift '' (A ∩ B)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun ζ _ ↦ ((contDiff_realChart (n := 1)
        positive.contDiff_cylindricalEndLift).differentiable one_ne_zero
          ζ).differentiableWithinAt) hAB
  refine measure_mono_null (t := realChart positive.cylindricalEndLift '' (A ∩ B) ∪ {0})
    (fun z hz ↦ ?_) (measure_union_null himage hpole)
  by_cases hz0 : Complex.equivRealProdCLM.symm z = 0
  · right
    rw [mem_singleton_iff, ← map_zero Complex.equivRealProdCLM, ← hz0,
      ContinuousLinearEquiv.apply_symm_apply]
  · exact Or.inl ⟨endBandCoord z, ⟨hz, endBandCoord_mem z⟩, realChart_positive_endBandCoord hz0⟩

/-- Almost every point of the plane is not the pole. -/
private theorem ae_equivRealProdCLM_symm_ne_zero :
    ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), Complex.equivRealProdCLM.symm z ≠ 0 := by
  rw [volume_restrict_univ_eq]
  exact ae_restrict_mem
    (isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const).measurableSet

/-! ### The `L²` isometry between the strip and the plane -/


section Lp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Reading a function on the plane in the end lift and multiplying by the conformal scale
preserves its `L²` norm. -/
theorem eLpNorm_smul_comp_realChart_positive {g : ℝ × ℝ → W}
    (hg : AEStronglyMeasurable g (volume.restrict (univ : Set (ℝ × ℝ)))) :
    eLpNorm (fun ζ ↦ endLiftScale ζ • g (realChart positive.cylindricalEndLift ζ)) 2
        StripSobolev.stripMeasure = eLpNorm g 2 (volume.restrict (univ : Set (ℝ × ℝ))) := by
  have hm : AEStronglyMeasurable
      (fun ζ ↦ endLiftScale ζ • g (realChart positive.cylindricalEndLift ζ))
      StripSobolev.stripMeasure :=
    continuous_endLiftScale.aestronglyMeasurable.smul
      (hg.comp_quasiMeasurePreserving quasiMeasurePreserving_realChart_positive)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    lintegral_eq_lintegral_realChart_positive]
  congr 1
  refine lintegral_congr fun ζ ↦ ?_
  simp [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (endLiftScale_pos ζ).le,
    ENNReal.ofReal_pow (endLiftScale_pos ζ).le]

/-- Reading a function on the strip in the band coordinates and dividing by the conformal scale
preserves its `L²` norm. -/
theorem eLpNorm_inv_smul_comp_endBandCoord {h : ℝ × ℝ → W}
    (hh : AEStronglyMeasurable h StripSobolev.stripMeasure) :
    eLpNorm (fun z ↦ (endLiftScale (endBandCoord z))⁻¹ • h (endBandCoord z)) 2
        (volume.restrict (univ : Set (ℝ × ℝ))) = eLpNorm h 2 StripSobolev.stripMeasure := by
  have hm : AEStronglyMeasurable
      (fun z ↦ (endLiftScale (endBandCoord z))⁻¹ • h (endBandCoord z))
      (volume.restrict (univ : Set (ℝ × ℝ))) :=
    (continuous_endLiftScale.measurable.comp
      measurable_endBandCoord).inv.aestronglyMeasurable.smul
      (hh.comp_quasiMeasurePreserving quasiMeasurePreserving_endBandCoord)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh,
    lintegral_eq_lintegral_realChart_positive]
  congr 1
  rw [StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico]
  refine setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ico) fun ζ hζ ↦ ?_
  have hpos := endLiftScale_pos ζ
  simp [endBandCoord_realChart_positive hζ.2, eNorm_smul, mul_pow, ← mul_assoc,
    Real.eNorm_eq_ofReal (inv_pos.2 hpos).le, ← ENNReal.ofReal_pow, ← ENNReal.ofReal_mul,
    hpos.le, hpos.ne']

/-- Reading an `L²` function on the plane in the end lift and multiplying by the conformal scale
gives an `L²` function on the strip. -/
theorem memLp_smul_comp_realChart_positive {g : ℝ × ℝ → W}
    (hg : MemLp g 2 (volume.restrict (univ : Set (ℝ × ℝ)))) :
    MemLp (fun ζ ↦ endLiftScale ζ • g (realChart positive.cylindricalEndLift ζ)) 2
      StripSobolev.stripMeasure := by
  rw [memLp_iff, eLpNorm_smul_comp_realChart_positive hg.aestronglyMeasurable]
  exact hg

/-- Reading an `L²` function on the strip in the band coordinates and dividing by the conformal
scale gives an `L²` function on the plane. -/
theorem memLp_inv_smul_comp_endBandCoord {h : ℝ × ℝ → W}
    (hh : MemLp h 2 StripSobolev.stripMeasure) :
    MemLp (fun z ↦ (endLiftScale (endBandCoord z))⁻¹ • h (endBandCoord z)) 2
      (volume.restrict (univ : Set (ℝ × ℝ))) := by
  rw [memLp_iff, eLpNorm_inv_smul_comp_endBandCoord hh.aestronglyMeasurable]
  exact hh

/-- Reading an `L²` function on the plane in the end lift, multiplied by the conformal scale,
as a linear isometry into `L²` of the strip. Its inverse is `endLiftLp`. -/
private def endLiftLpPull :
    Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →ₗᵢ[ℝ] Lp W 2 StripSobolev.stripMeasure where
  toFun g := (memLp_smul_comp_realChart_positive (Lp.memLp g)).toLp _
  map_add' g h := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_smul_comp_realChart_positive (Lp.memLp (g + h))),
      Lp.coeFn_add ((memLp_smul_comp_realChart_positive (Lp.memLp g)).toLp _)
        ((memLp_smul_comp_realChart_positive (Lp.memLp h)).toLp _),
      MemLp.coeFn_toLp (memLp_smul_comp_realChart_positive (Lp.memLp g)),
      MemLp.coeFn_toLp (memLp_smul_comp_realChart_positive (Lp.memLp h)),
      quasiMeasurePreserving_realChart_positive.ae (Lp.coeFn_add g h)] with ζ h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅, Pi.add_apply, smul_add]
  map_smul' c g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_smul_comp_realChart_positive (Lp.memLp (c • g))),
      Lp.coeFn_smul c ((memLp_smul_comp_realChart_positive (Lp.memLp g)).toLp _),
      MemLp.coeFn_toLp (memLp_smul_comp_realChart_positive (Lp.memLp g)),
      quasiMeasurePreserving_realChart_positive.ae (Lp.coeFn_smul c g)] with ζ h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₂, h₁, Pi.smul_apply, h₃, h₄, Pi.smul_apply, smul_comm]
  norm_map' g := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
      eLpNorm_smul_comp_realChart_positive (Lp.aestronglyMeasurable g), Lp.norm_def]

private theorem coeFn_endLiftLpPull
    (g : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))) :
    endLiftLpPull g =ᵐ[StripSobolev.stripMeasure]
      fun ζ ↦ endLiftScale ζ • g (realChart positive.cylindricalEndLift ζ) :=
  MemLp.coeFn_toLp (memLp_smul_comp_realChart_positive (Lp.memLp g))

private theorem endLiftLpPull_toLp (h : Lp W 2 StripSobolev.stripMeasure) :
    endLiftLpPull ((memLp_inv_smul_comp_endBandCoord (Lp.memLp h)).toLp _) = h := by
  refine Lp.ext ?_
  filter_upwards
    [coeFn_endLiftLpPull ((memLp_inv_smul_comp_endBandCoord (Lp.memLp h)).toLp _),
    quasiMeasurePreserving_realChart_positive.ae
      (MemLp.coeFn_toLp (memLp_inv_smul_comp_endBandCoord (Lp.memLp h))),
    StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico ▸
      ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ico)] with ζ h₁ h₂ hζ
  rw [h₁, h₂, endBandCoord_realChart_positive hζ.2, smul_inv_smul₀
    (endLiftScale_pos ζ).ne']

/-- **The `L²` isometry along the end lift.** The end lift `φ` of the positive plane identifies
`L²` of the strip `ℝ × [0, 1]` isometrically with `L²` of the plane: a function `h` on the strip
goes to `z ↦ h(ζ) / |dφ(ζ)|` for the band coordinates `ζ` of `z` (`coeFn_endLiftLp`), and the
inverse multiplies a function on the plane read in the end lift by the conformal scale `|dφ|`
(`coeFn_endLiftLp_symm`). This is the change of variables for the
values of first-order operators, whose `L²` norm is conformally invariant. -/
def endLiftLp :
    Lp W 2 StripSobolev.stripMeasure ≃ₗᵢ[ℝ] Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) :=
  (LinearIsometryEquiv.ofSurjective endLiftLpPull fun h ↦
    ⟨_, endLiftLpPull_toLp h⟩).symm

/-- The inverse of the `L²` isometry along the end lift reads a function on the plane in the end
lift and multiplies it by the conformal scale. -/
theorem coeFn_endLiftLp_symm
    (g : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))) :
    endLiftLp.symm g =ᵐ[StripSobolev.stripMeasure]
      fun ζ ↦ endLiftScale ζ • g (realChart positive.cylindricalEndLift ζ) := by
  rw [endLiftLp, LinearIsometryEquiv.symm_symm]
  exact coeFn_endLiftLpPull g

/-- The `L²` isometry along the end lift reads a function on the strip in the band coordinates and
divides it by the conformal scale. -/
theorem coeFn_endLiftLp (h : Lp W 2 StripSobolev.stripMeasure) :
    endLiftLp h =ᵐ[volume.restrict (univ : Set (ℝ × ℝ))]
      fun z ↦ (endLiftScale (endBandCoord z))⁻¹ • h (endBandCoord z) := by
  have heq : endLiftLp h = (memLp_inv_smul_comp_endBandCoord (Lp.memLp h)).toLp _ := by
    refine endLiftLp.symm.injective ?_
    rw [LinearIsometryEquiv.symm_apply_apply, endLiftLp, LinearIsometryEquiv.symm_symm]
    exact (endLiftLpPull_toLp h).symm
  rw [heq]
  exact MemLp.coeFn_toLp _

/-- Multiplication by a function `β` on the plane is, through the `L²` isometry along the end lift,
multiplication by `β` read in the end lift. -/
theorem endLiftLp_ae_eq_smul {β : ℝ × ℝ → ℝ}
    (g : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))))
    {f : Lp W 2 StripSobolev.stripMeasure} (hf : f =ᵐ[StripSobolev.stripMeasure]
      fun ζ ↦ β (realChart positive.cylindricalEndLift ζ) • endLiftLp.symm g ζ) :
    endLiftLp f =ᵐ[volume.restrict (univ : Set (ℝ × ℝ))] fun z ↦ β z • g z := by
  filter_upwards [coeFn_endLiftLp f, quasiMeasurePreserving_endBandCoord.ae hf,
    quasiMeasurePreserving_endBandCoord.ae (coeFn_endLiftLp_symm g),
    ae_equivRealProdCLM_symm_ne_zero] with z h₁ h₂ h₃ hz
  rw [h₁, h₂, h₃, realChart_positive_endBandCoord hz, smul_comm,
    inv_smul_smul₀ (endLiftScale_pos _).ne']

end Lp

/-! ### Jets read along the end lift -/

section Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **jet coefficient of the transfer along the end lift.** For a cutoff `β` on the plane and a
point `ζ` of the cylinder, with `w = φ(ζ)`, conformal scale `r = |dφ(ζ)|` and
`(a, b) = dφ(ζ)(1, 0)`, it sends the jet `(x, y, z) = (ξ, ∂s ξ, ∂t ξ)` of a section `ξ` of the
cylinder at `ζ` to `r` times the conformal jet `(√ρ ξ', ∂s ξ', ∂t ξ')` at `w` of `ξ' = β · (ξ ∘ ψ)`,
for the end coordinates `ψ` (`jet_smul_comp_endLiftCoord_realChart_positive`):

`(r √ρ(w) β(w) x, r ∂sβ(w) x + β(w) (a y - b z) / r, r ∂tβ(w) x + β(w) (b y + a z) / r)`. -/
def endTransferCoeff (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) :
    V × V × V →L[ℝ] V × V × V :=
  let w := realChart positive.cylindricalEndLift ζ
  let r := endLiftScale ζ
  let a := (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1
  let b := (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2
  let P₀ := ContinuousLinearMap.fst ℝ V (V × V)
  let P₁ := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let P₂ := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let I₀ := ContinuousLinearMap.inl ℝ V (V × V)
  let I₁ := (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inl ℝ V V)
  let I₂ := (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inr ℝ V V)
  (r * (√(cylindricalWeight w) * β w)) • I₀.comp P₀ +
    ((r * fderiv ℝ β w (1, 0)) • I₁.comp P₀ + (β w * a / r) • I₁.comp P₁ -
      (β w * b / r) • I₁.comp P₂) +
    ((r * fderiv ℝ β w (0, 1)) • I₂.comp P₀ + (β w * b / r) • I₂.comp P₁ +
      (β w * a / r) • I₂.comp P₂)

theorem endTransferCoeff_apply (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) (v : V × V × V) :
    endTransferCoeff β ζ v =
      ((endLiftScale ζ * (√(cylindricalWeight (realChart positive.cylindricalEndLift ζ)) *
          β (realChart positive.cylindricalEndLift ζ))) • v.1,
        (endLiftScale ζ * fderiv ℝ β (realChart positive.cylindricalEndLift ζ) (1, 0)) • v.1 +
          (β (realChart positive.cylindricalEndLift ζ) *
            (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1 /
              endLiftScale ζ) • v.2.1 -
          (β (realChart positive.cylindricalEndLift ζ) *
            (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2 /
              endLiftScale ζ) • v.2.2,
        (endLiftScale ζ * fderiv ℝ β (realChart positive.cylindricalEndLift ζ) (0, 1)) • v.1 +
          (β (realChart positive.cylindricalEndLift ζ) *
            (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2 /
              endLiftScale ζ) • v.2.1 +
          (β (realChart positive.cylindricalEndLift ζ) *
            (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1 /
              endLiftScale ζ) • v.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [endTransferCoeff]

/-- **The jet coefficient of the transfer splits off the cutoff.** The jet coefficient of the
transfer along the end lift with a cutoff `β` is `β(w)` times the jet coefficient of the transfer
with the cutoff `1`, plus a term which only reads the value of the jet: at `w = φ(ζ)` with
conformal scale `r`, the jet `(x, y, z)` goes to `(0, r ∂sβ(w) x, r ∂tβ(w) x)`. -/
theorem endTransferCoeff_apply_eq_smul_add (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ)
    (v : V × V × V) :
    endTransferCoeff β ζ v =
      β (realChart positive.cylindricalEndLift ζ) • endTransferCoeff (fun _ ↦ 1) ζ v +
        (0, (endLiftScale ζ * fderiv ℝ β (realChart positive.cylindricalEndLift ζ) (1, 0)) • v.1,
          (endLiftScale ζ * fderiv ℝ β (realChart positive.cylindricalEndLift ζ) (0, 1)) •
            v.1) := by
  simp only [endTransferCoeff_apply, fderiv_const_apply, zero_apply,
    mul_zero, zero_smul, zero_add, mul_one]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, add_zero] <;> module

/-- A `C¹` section of the cylinder of period one in the angular coordinate, read in the end
coordinates, is differentiable at every point of the image of the end lift. -/
theorem differentiableAt_comp_endLiftCoord_realChart_positive {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ 1 ξ) (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (ζ : ℝ × ℝ) :
    DifferentiableAt ℝ (ξ ∘ endLiftCoord) (realChart positive.cylindricalEndLift ζ) :=
  (contDiffAt_comp_endLiftCoord hξ hξp
    (equivRealProdCLM_symm_realChart_positive_ne_zero ζ)).differentiableAt one_ne_zero

/-- **Derivatives along the end lift.** Let `ξ` be a `C¹` section of the cylinder, of period one in
the angular coordinate, read in the end coordinates `ψ`. At `w = φ(ζ)`,
with conformal scale `r` and `(a, b) = dφ(ζ)(1, 0)`, the partial derivatives of `ξ ∘ ψ` are
`(a ∂s ξ - b ∂t ξ) / r²` and `(b ∂s ξ + a ∂t ξ) / r²`, the derivatives of `ξ` at `ζ` read through
the inverse of the rotation and dilation `dφ(ζ)`. -/
theorem fderiv_comp_endLiftCoord_realChart_positive {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ 1 ξ) (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (ζ : ℝ × ℝ) :
    fderiv ℝ (ξ ∘ endLiftCoord) (realChart positive.cylindricalEndLift ζ) (1, 0) =
        (endLiftScale ζ ^ 2)⁻¹ •
          ((fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1 • fderiv ℝ ξ ζ (1, 0) -
            (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2 • fderiv ℝ ξ ζ (0, 1)) ∧
      fderiv ℝ (ξ ∘ endLiftCoord) (realChart positive.cylindricalEndLift ζ) (0, 1) =
        (endLiftScale ζ ^ 2)⁻¹ •
          ((fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2 • fderiv ℝ ξ ζ (1, 0) +
            (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1 •
              fderiv ℝ ξ ζ (0, 1)) := by
  set L := fderiv ℝ (ξ ∘ endLiftCoord) (realChart positive.cylindricalEndLift ζ)
  have hFd := differentiableAt_comp_endLiftCoord_realChart_positive hξ hξp ζ
  -- The chain rule for `(ξ ∘ ψ) ∘ φ = ξ` expresses the derivatives of `ξ` through `L`.
  have hchain (v : ℝ × ℝ) :
      fderiv ℝ ξ ζ v = L (fderiv ℝ (realChart positive.cylindricalEndLift) ζ v) := by
    have h := fderiv_comp ζ hFd ((contDiff_realChart (n := 1)
      positive.contDiff_cylindricalEndLift).differentiable one_ne_zero ζ)
    rw [comp_endLiftCoord_realChart_positive hξp] at h
    rw [h, ContinuousLinearMap.comp_apply]
  set a := (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1
  set b := (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2
  have hab : fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0) = (a, b) := Prod.mk.eta.symm
  have hr2 : endLiftScale ζ ^ 2 = a ^ 2 + b ^ 2 :=
    sq_endLiftScale_eq_sq_add_sq ζ
  have h2 : a ^ 2 + b ^ 2 ≠ 0 := hr2 ▸ pow_ne_zero 2 (endLiftScale_pos ζ).ne'
  have hlin (c d : ℝ) : L (c, d) = c • L (1, 0) + d • L (0, 1) := by
    rw [show ((c, d) : ℝ × ℝ) = c • (1, 0) + d • (0, 1) by ext <;> simp, map_add, map_smul,
      map_smul]
  have hs : fderiv ℝ ξ ζ (1, 0) = a • L (1, 0) + b • L (0, 1) := by
    rw [hchain, hab, hlin]
  have ht : fderiv ℝ ξ ζ (0, 1) = -b • L (1, 0) + a • L (0, 1) := by
    rw [hchain, fderiv_realChart_positive_zero_one, hlin]
  rw [hs, ht, hr2]
  constructor <;> rw [eq_inv_smul_iff₀ h2] <;> module

/-- **Jets along the end lift.** Let `ξ` be a `C¹` section of the cylinder, of period one in the
angular coordinate, and `β` a function differentiable at `w = φ(ζ)`. Then the conformal jet of
`β · (ξ ∘ ψ)` at `w`, for the end coordinates `ψ`, is the image of the jet
of `ξ` at `ζ` under the jet coefficient of the transfer, divided by the conformal scale. -/
theorem jet_smul_comp_endLiftCoord_realChart_positive {β : ℝ × ℝ → ℝ}
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (ζ : ℝ × ℝ)
    (hβ : DifferentiableAt ℝ β (realChart positive.cylindricalEndLift ζ)) :
    ConformalSobolev.jet cylindricalWeight (fun z ↦ β z • ξ (endLiftCoord z))
        (realChart positive.cylindricalEndLift ζ) =
      (endLiftScale ζ)⁻¹ • endTransferCoeff β ζ (StripSobolev.jet ξ ζ) := by
  have hFd := differentiableAt_comp_endLiftCoord_realChart_positive hξ hξp ζ
  have hFw : ξ (endLiftCoord (realChart positive.cylindricalEndLift ζ)) = ξ ζ :=
    congrFun (comp_endLiftCoord_realChart_positive hξp) ζ
  -- The Leibniz rule for `β · (ξ ∘ ψ)`.
  have hβF (v : ℝ × ℝ) :
      fderiv ℝ (fun z ↦ β z • ξ (endLiftCoord z)) (realChart positive.cylindricalEndLift ζ) v =
      fderiv ℝ β (realChart positive.cylindricalEndLift ζ) v • ξ ζ +
        β (realChart positive.cylindricalEndLift ζ) •
          fderiv ℝ (ξ ∘ endLiftCoord) (realChart positive.cylindricalEndLift ζ) v := by
    rw [fderiv_fun_smul (f := fun z ↦ ξ (endLiftCoord z)) hβ hFd, ← hFw]
    simp [add_comm, Function.comp_def]
  obtain ⟨hX, hY⟩ := fderiv_comp_endLiftCoord_realChart_positive hξ hξp ζ
  have hr : endLiftScale ζ ≠ 0 := (endLiftScale_pos ζ).ne'
  rw [ConformalSobolev.jet_apply, StripSobolev.jet_apply, endTransferCoeff_apply, hβF, hβF, hX, hY,
    hFw]
  simp only [Prod.smul_mk, smul_add, smul_sub, smul_smul, inv_mul_cancel_left₀ hr]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> module

/-- A bound on the jet coefficient of the transfer along the end lift, at `w = φ(ζ)` with
conformal scale `r`: `r √ρ(w) |β(w)| + r ‖dβ(w)‖ + 2 |β(w)|`. -/
theorem norm_endTransferCoeff_le (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) :
    ‖endTransferCoeff (V := V) β ζ‖ ≤
      endLiftScale ζ * (√(cylindricalWeight (realChart positive.cylindricalEndLift ζ)) *
          |β (realChart positive.cylindricalEndLift ζ)|) +
        endLiftScale ζ * ‖fderiv ℝ β (realChart positive.cylindricalEndLift ζ)‖ +
        2 * |β (realChart positive.cylindricalEndLift ζ)| := by
  set w := realChart positive.cylindricalEndLift ζ with hw_def
  set r := endLiftScale ζ with hr_def
  have hr : 0 < r := endLiftScale_pos ζ
  have hd (v : ℝ × ℝ) (hv : ‖v‖ = 1) : |r * fderiv ℝ β w v| ≤ r * ‖fderiv ℝ β w‖ := by
    rw [abs_mul, abs_of_pos hr]
    gcongr
    simpa [hv] using (fderiv ℝ β w).le_opNorm v
  have hcoef (c : ℝ) (hc : |c| ≤ r) : |β w * c / r| ≤ |β w| := by
    rw [abs_div, abs_mul, abs_of_pos hr, div_le_iff₀ hr]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have hβa := hcoef _ (abs_fst_fderiv_realChart_positive_le ζ)
  have hβb := hcoef _ (abs_snd_fderiv_realChart_positive_le ζ)
  have hκ : 0 ≤ r * (√(cylindricalWeight w) * |β w|) := by positivity
  have hdβ : 0 ≤ r * ‖fderiv ℝ β w‖ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h₁ : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h₂ : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have h₃ : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  -- The last two components combine the components of `v` with coefficients bounded by
  -- `r ‖dβ(w)‖`, `|β(w)|` and `|β(w)|`.
  have hcomb (c₁ c₂ c₃ : ℝ) (x y z : V) (hc₁ : |c₁| ≤ r * ‖fderiv ℝ β w‖) (hc₂ : |c₂| ≤ |β w|)
      (hc₃ : |c₃| ≤ |β w|) (hx : ‖x‖ ≤ ‖v‖) (hy : ‖y‖ ≤ ‖v‖) (hz : ‖z‖ ≤ ‖v‖) :
      ‖c₁ • x‖ + ‖c₂ • y‖ + ‖c₃ • z‖ ≤
        (r * (√(cylindricalWeight w) * |β w|) + r * ‖fderiv ℝ β w‖ + 2 * |β w|) * ‖v‖ := by
    simp only [norm_smul, Real.norm_eq_abs]
    calc |c₁| * ‖x‖ + |c₂| * ‖y‖ + |c₃| * ‖z‖
        ≤ r * ‖fderiv ℝ β w‖ * ‖v‖ + |β w| * ‖v‖ + |β w| * ‖v‖ := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hκ (norm_nonneg v)]
  rw [endTransferCoeff_apply, Prod.norm_def, Prod.norm_def, ← hw_def, ← hr_def]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left h₁ hκ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    linarith [abs_nonneg (β w)]
  · exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
      (hcomb _ _ _ _ _ _ (hd (1, 0) (by simp [Prod.norm_def])) hβa hβb h₁ h₂ h₃))
  · exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
      (hcomb _ _ _ _ _ _ (hd (0, 1) (by simp [Prod.norm_def])) hβb hβa h₁ h₂ h₃))

/-- The jet coefficient of the transfer along the end lift is continuous, for a `C¹` cutoff. -/
theorem continuous_endTransferCoeff {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 1 β) :
    Continuous (endTransferCoeff (V := V) β) := by
  have hφ := (contDiff_realChart (n := 1) positive.contDiff_cylindricalEndLift).continuous
  have hr := continuous_endLiftScale
  have hr0 (ζ : ℝ × ℝ) : endLiftScale ζ ≠ 0 := (endLiftScale_pos ζ).ne'
  have hdφ : Continuous fun ζ ↦ fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0) :=
    ((contDiff_realChart (n := 1) positive.contDiff_cylindricalEndLift).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  -- `√ρ β` read in the end lift enters as one coefficient.
  obtain ⟨κ, hκeq, hκc⟩ : ∃ κ : ℝ × ℝ → ℝ,
      (∀ ζ, √(cylindricalWeight (realChart positive.cylindricalEndLift ζ)) *
        β (realChart positive.cylindricalEndLift ζ) = κ ζ) ∧ Continuous κ :=
    ⟨_, fun _ ↦ rfl, (Real.continuous_sqrt.comp (continuous_cylindricalWeight.comp hφ)).mul
      (hβ.continuous.comp hφ)⟩
  unfold endTransferCoeff
  simp only [hκeq]
  fun_prop (disch := first | exact hr0 | exact hr0 _)

end Jet

/-! ### Transfer of sections and jets -/

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **transfer of a section along the end lift**: a section `ξ` of the cylinder read in the
end coordinates and cut off by `β`, as a section of the plane. It is `0` at the pole, where the
end coordinates are not defined. -/
def endTransferSection (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  open Classical in
  if Complex.equivRealProdCLM.symm z = 0 then 0 else β z • ξ (endLiftCoord z)

/-- The transferred section vanishes at the pole. -/
theorem endTransferSection_of_eq (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z = 0) : endTransferSection β ξ z = 0 := by
  simp [endTransferSection, hz]

/-- Away from the pole, the transferred section is `β · (ξ ∘ ψ)`. -/
theorem endTransferSection_of_ne (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ 0) :
    endTransferSection β ξ z = β z • ξ (endLiftCoord z) := by
  simp [endTransferSection, hz]

/-- Away from the pole, the transferred section is `β · (ξ ∘ ψ)` near every point. -/
theorem endTransferSection_eventuallyEq (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V)
    {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ 0) :
    endTransferSection β ξ =ᶠ[𝓝 z] fun z ↦ β z • ξ (endLiftCoord z) := by
  filter_upwards [(isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const).mem_nhds
    hz] with y hy
  exact endTransferSection_of_ne β ξ hy

/-- The transferred section of a section vanishing for `|s| ≥ R` vanishes outside the image of
`[-R, R] × [0, 1]` under the end lift. -/
theorem endTransferSection_eq_zero_of_notMem (β : ℝ × ℝ → ℝ) {ξ : ℝ × ℝ → V}
    (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) {R : ℝ} (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0)
    {z : ℝ × ℝ} (hz : z ∉ realChart positive.cylindricalEndLift '' (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)) :
    endTransferSection β ξ z = 0 := by
  by_cases hzc : Complex.equivRealProdCLM.symm z = 0
  · exact endTransferSection_of_eq β ξ hzc
  rw [endTransferSection_of_ne β ξ hzc, apply_endLiftCoord_eq_apply_endBandCoord hξp]
  by_cases hs : R ≤ |(endBandCoord z).1|
  · rw [← Prod.mk.eta (p := endBandCoord z), hR _ _ hs, smul_zero]
  · refine absurd ⟨endBandCoord z, ⟨abs_le.1 (not_le.1 hs).le, Ico_subset_Icc_self
      (endBandCoord_mem z).2⟩, realChart_positive_endBandCoord hzc⟩ hz

/-- **Transferred test sections.** For a `C²` cutoff `β`, the transfer along the end lift of a test
section of the cylinder is a test section of the plane. No condition at the pole is needed: a test
section of the cylinder vanishes for `|s|` large, so its transfer vanishes near the pole. -/
theorem endTransferSection_mem_testSection {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    {ξ : ℝ × ℝ → V} (hξ : ξ ∈ CylinderSobolev.testSection V) :
    endTransferSection β ξ ∈ ConformalSobolev.testSection V univ := by
  obtain ⟨hξ2, hξp, R, hR⟩ := CylinderSobolev.mem_testSection_iff.1 hξ
  set K := realChart positive.cylindricalEndLift '' (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image
      (contDiff_realChart (n := 0) positive.contDiff_cylindricalEndLift).continuous
  have hKc (z : ℝ × ℝ) (hz : z ∈ K) : Complex.equivRealProdCLM.symm z ≠ 0 := by
    obtain ⟨ζ, -, rfl⟩ := hz
    exact equivRealProdCLM_symm_realChart_positive_ne_zero ζ
  have hsuppK : tsupport (endTransferSection β ξ) ⊆ K :=
    closure_minimal (fun z hz ↦ by_contra fun h ↦ hz
      (endTransferSection_eq_zero_of_notMem β hξp hR h)) hK.isClosed
  refine ConformalSobolev.mem_testSection_iff.2 ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_,
    hK.of_isClosed_subset (isClosed_tsupport _) hsuppK,
    fun _ _ ↦ mem_univ _⟩
  by_cases hzc : Complex.equivRealProdCLM.symm z = 0
  · -- Near the pole the transferred section vanishes.
    have hzK : z ∉ K := fun h ↦ hKc z h hzc
    refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
    exact endTransferSection_eq_zero_of_notMem β hξp hR hy
  · exact (hβ.contDiffAt.smul
      (contDiffAt_comp_endLiftCoord hξ2
        hξp hzc)).congr_of_eventuallyEq
      (endTransferSection_eventuallyEq β ξ hzc)

/-- The jet coefficient of the transfer along the end lift is bounded by `2πB + 2πB + 2B` if
`|β|`, `|w| √ρ |β|` and `|w| ‖dβ‖` are bounded by `B` away from the pole. -/
theorem norm_endTransferCoeff_le_of_bound {β : ℝ × ℝ → ℝ} {B : ℝ}
    (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ 0 →
      |β z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z‖ *
        (√(cylindricalWeight z) * |β z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z‖ * ‖fderiv ℝ β z‖ ≤ B) (ζ : ℝ × ℝ) :
    ‖endTransferCoeff (V := V) β ζ‖ ≤ 2 * π * B + 2 * π * B + 2 * B := by
  obtain ⟨h₁, h₂, h₃⟩ := hB _ (equivRealProdCLM_symm_realChart_positive_ne_zero ζ)
  refine (norm_endTransferCoeff_le β ζ).trans ?_
  rw [endLiftScale_eq_mul_norm]
  nlinarith [Real.pi_pos]

/-- The jet coefficient of the transfer along the end lift is essentially bounded, for a `C¹`
cutoff `β` such that `|β|`, `|w| √ρ |β|` and `|w| ‖dβ‖` are bounded by `B` away from the pole. -/
theorem memLp_endTransferCoeff {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    {B : ℝ} (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ 0 →
      |β z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z‖ *
        (√(cylindricalWeight z) * |β z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z‖ * ‖fderiv ℝ β z‖ ≤ B) :
    MemLp (endTransferCoeff (V := V) β) ∞ StripSobolev.stripMeasure :=
  memLp_top_of_bound (continuous_endTransferCoeff hβ).aestronglyMeasurable _
    (ae_of_all _ (norm_endTransferCoeff_le_of_bound hB))

/-- The **transfer of `L²` jets along the end lift**: a jet `(ξ, ∂s ξ, ∂t ξ)` on the strip is sent
by the jet coefficient of the transfer (`endTransferCoeff`) and then by the `L²` isometry
(`endLiftLp`) to the plane. For a cutoff `β` satisfying the hypotheses of `endTransfer_mem_H1`,
it sends the jet of a test section `ξ` of the cylinder to the conformal jet of the transferred
section (`endTransfer_jetLp_ae_eq`), so it maps `W^{1,2}` of the cylinder into `W^{1,2}` of the
plane (`endTransfer_mem_H1`). -/
def endTransfer (β : ℝ × ℝ → ℝ) :
    Lp (V × V × V) 2 StripSobolev.stripMeasure →L[ℝ]
      Lp (V × V × V) 2 (volume.restrict (univ : Set (ℝ × ℝ))) :=
  (endLiftLp (W := V × V × V)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (jetOperator 2 StripSobolev.stripMeasure (endTransferCoeff β))

theorem endTransfer_apply (β : ℝ × ℝ → ℝ)
    (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    endTransfer β f =
      endLiftLp (jetOperator 2 StripSobolev.stripMeasure (endTransferCoeff β) f) :=
  (rfl)

/-- The transfer of an `L²` jet along the end lift reads it in the band coordinates. -/
theorem coeFn_endTransfer {β : ℝ × ℝ → ℝ}
    (hN : MemLp (endTransferCoeff (V := V) β) ∞ StripSobolev.stripMeasure)
    (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    endTransfer β f =ᵐ[volume.restrict (univ : Set (ℝ × ℝ))]
      fun z ↦ (endLiftScale (endBandCoord z))⁻¹ •
        endTransferCoeff β (endBandCoord z) (f (endBandCoord z)) := by
  filter_upwards [coeFn_endLiftLp (jetOperator 2 StripSobolev.stripMeasure
      (endTransferCoeff β) f),
    (quasiMeasurePreserving_endBandCoord).ae (coeFn_jetOperator hN f)] with z h₁ h₂
  rw [endTransfer_apply, h₁, h₂]

/-- **The transfer of the jet of a test section** is the conformal jet of the transferred
section. -/
theorem endTransfer_jetLp_ae_eq {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hN : MemLp (endTransferCoeff (V := V) β) ∞ StripSobolev.stripMeasure)
    (ξ : CylinderSobolev.testSection V) :
    endTransfer β (StripSobolev.jetLp 2 (CylinderSobolev.testSection V) ξ)
      =ᵐ[volume.restrict (univ : Set (ℝ × ℝ))]
        ConformalSobolev.jet cylindricalWeight (endTransferSection β ξ) := by
  obtain ⟨hξ2, hξp, -⟩ := CylinderSobolev.mem_testSection_iff.1 ξ.property
  filter_upwards [coeFn_endTransfer hN _,
    (quasiMeasurePreserving_endBandCoord).ae (StripSobolev.coeFn_jetLp 2 ξ),
    ae_equivRealProdCLM_symm_ne_zero] with z h₁ h₂ hzc
  set ζ := endBandCoord z
  have hφ : realChart positive.cylindricalEndLift ζ = z := realChart_positive_endBandCoord hzc
  -- The jet of the transferred section only depends on the section near `z`.
  have hjet : ConformalSobolev.jet cylindricalWeight (endTransferSection β ξ) z =
      ConformalSobolev.jet cylindricalWeight (fun z ↦ β z • (ξ : ℝ × ℝ → V) (endLiftCoord z))
        z := by
    have he := endTransferSection_eventuallyEq β (ξ : ℝ × ℝ → V) hzc
    rw [ConformalSobolev.jet_apply, ConformalSobolev.jet_apply, he.eq_of_nhds, he.fderiv_eq]
  rw [h₁, h₂, hjet, ← hφ, jet_smul_comp_endLiftCoord_realChart_positive
    (hξ2.of_le one_le_two) hξp ζ (hβ.differentiable one_ne_zero _)]

/-- **The transfer along the end lift maps `W^{1,2}` of the cylinder into `W^{1,2}` of the
plane.** For a `C²` cutoff `β` with `|β|`, `|w| √ρ |β|` and `|w| ‖dβ‖` bounded away from the pole,
the transfer of an element of `W^{1,2}(ℝ × S¹, V)` lies in `W^{1,2}(ℂ, V)` for the cylindrical
weight of the plane. -/
theorem endTransfer_mem_H1 {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    {B : ℝ} (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ 0 →
      |β z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z‖ *
        (√(cylindricalWeight z) * |β z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z‖ * ‖fderiv ℝ β z‖ ≤ B)
    {f : Lp (V × V × V) 2 StripSobolev.stripMeasure} (hf : f ∈ CylinderSobolev.H1 V) :
    endTransfer β f ∈ ConformalSobolev.H1 V univ cylindricalWeight := by
  have hN := memLp_endTransferCoeff (V := V) (hβ.of_le one_le_two) hB
  refine StripSobolev.jetClosure_subset_of_isClosed
    (s := endTransfer β ⁻¹' (ConformalSobolev.H1 V univ cylindricalWeight :
      Set (Lp (V × V × V) 2 (volume.restrict (univ : Set (ℝ × ℝ))))))
    (ConformalSobolev.isClosed_H1.preimage (endTransfer β).continuous) ?_ hf
  rintro _ ⟨ξ, rfl⟩
  exact ConformalSobolev.jetSubmodule_le_H1 (ConformalSobolev.mem_jetSubmodule_iff.2
    ⟨_, endTransferSection_mem_testSection hβ ξ.property,
      endTransfer_jetLp_ae_eq (hβ.of_le one_le_two) hN ξ⟩)

/-- **First-order operators read along the end lift.** A first-order operator on the plane with an
essentially bounded coefficient field `M` on conformal jets, applied to the transfer of an `L²` jet
`f` along the end lift, is the transfer, by the `L²` isometry, of the first-order operator on the
strip whose coefficient field at `ζ` is `M(φ(ζ))` composed with the jet coefficient of the
transfer. -/
theorem jetOperator_endTransfer {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {β : ℝ × ℝ → ℝ}
    (hN : MemLp (endTransferCoeff (V := V) β) ∞ StripSobolev.stripMeasure)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M (endTransfer β f) =
      endLiftLp (jetOperator 2 StripSobolev.stripMeasure
        (fun ζ ↦ (M (realChart positive.cylindricalEndLift ζ)).comp (endTransferCoeff β ζ)) f) := by
  have hMφ : MemLp
      (fun ζ ↦ (M (realChart positive.cylindricalEndLift ζ)).comp (endTransferCoeff β ζ)) ∞
      StripSobolev.stripMeasure :=
    (hM.comp_quasiMeasurePreserving_top (quasiMeasurePreserving_realChart_positive)).clm_comp ∞ hN
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator hM (endTransfer β f), coeFn_endTransfer hN f,
    coeFn_endLiftLp (jetOperator 2 StripSobolev.stripMeasure
      (fun ζ ↦ (M (realChart positive.cylindricalEndLift ζ)).comp (endTransferCoeff β ζ)) f),
    (quasiMeasurePreserving_endBandCoord).ae (coeFn_jetOperator hMφ f),
    ae_equivRealProdCLM_symm_ne_zero] with z h₁ h₂ h₃ h₄ hz
  rw [h₁, h₂, h₃, h₄, map_smul, ContinuousLinearMap.comp_apply,
    realChart_positive_endBandCoord hz]

end Transfer

/-! ### The end cutoff -/

section EndCutoff

/-- The **end cutoff** of the plane at the height `T`: the radial cutoff
`ψ(exp (-4π T) |w|² - 1)`, for the smooth transition function `ψ`. Read in the end lift it is
`ψ(exp (4π (s - T)) - 1)`, which vanishes below the height `T - 1`
(`endCutoff_realChart_positive_eq_zero`) and is one beyond the height `T + 1`
(`endCutoff_realChart_positive_eq_one`). -/
def endCutoff (T : ℝ) (z : ℝ × ℝ) : ℝ :=
  smoothTransition (-1 + Real.exp (-(4 * π * T)) * ‖Complex.equivRealProdCLM.symm z‖ ^ 2)

/-- The end cutoff is a radial cutoff on `ℂ` read in real coordinates. -/
private theorem endCutoff_eq_comp (T : ℝ) :
    endCutoff T = (fun w : ℂ ↦
      smoothTransition (-1 + Real.exp (-(4 * π * T)) * ‖w - 0‖ ^ 2)) ∘
        Complex.equivRealProdCLM.symm := by
  funext z
  simp [endCutoff]

/-- The end cutoffs are smooth. -/
theorem contDiff_endCutoff (T : ℝ) {n : ℕ∞} : ContDiff ℝ n (endCutoff T) := by
  rw [endCutoff_eq_comp]
  exact (smoothTransition.contDiff_add_mul_norm_sub_sq _ _ _).comp
    Complex.equivRealProdCLM.symm.contDiff

/-- The end cutoffs are nonnegative. -/
theorem endCutoff_nonneg (T : ℝ) (z : ℝ × ℝ) : 0 ≤ endCutoff T z :=
  smoothTransition.nonneg _

/-- The end cutoffs are at most one. -/
theorem endCutoff_le_one (T : ℝ) (z : ℝ × ℝ) : endCutoff T z ≤ 1 :=
  smoothTransition.le_one _

/-- The derivative of the end cutoff is that of the radial cutoff on `ℂ`, composed with
`Complex.equivRealProdCLM.symm`. -/
private theorem fderiv_endCutoff (T : ℝ) (z : ℝ × ℝ) :
    fderiv ℝ (endCutoff T) z =
      (fderiv ℝ (fun w : ℂ ↦ smoothTransition (-1 + Real.exp (-(4 * π * T)) * ‖w - 0‖ ^ 2))
        (Complex.equivRealProdCLM.symm z)).comp
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) := by
  rw [endCutoff_eq_comp]
  exact ((smoothTransition.hasFDerivAt_add_mul_norm_sub_sq _ _ _ _).differentiableAt.hasFDerivAt
    |>.comp z (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt).fderiv

/-- Read in the end lift, the argument of the end cutoff at the height `T` is
`exp (4π (s - T)) - 1`. -/
private theorem endCutoffArg_realChart_positive (T : ℝ) (ζ : ℝ × ℝ) :
    -1 + Real.exp (-(4 * π * T)) *
        ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ) - 0‖ ^ 2 =
      Real.exp (4 * π * (ζ.1 - T)) - 1 := by
  rw [sub_zero, norm_symm_realChart_cylindricalEndLift, endSign_positive, one_mul, sq,
    ← Real.exp_add, ← Real.exp_add]
  ring_nf

private theorem two_lt_exp_four_pi : 2 < Real.exp (4 * π) := by
  nlinarith [Real.add_one_le_exp (4 * π), Real.two_le_pi]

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
  have : Real.exp (4 * π) ≤ Real.exp (4 * π * (ζ.1 - T)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  linarith [two_lt_exp_four_pi]

/-- The end cutoff at the height `T` vanishes below the height `T - 1` of the end lift. -/
theorem endCutoff_realChart_positive_eq_zero {T : ℝ} {ζ : ℝ × ℝ} (h : ζ.1 ≤ T - 1) :
    endCutoff T (realChart positive.cylindricalEndLift ζ) = 0 := by
  rw [endCutoff_eq_comp, comp_apply]
  exact smoothTransition.zero_of_nonpos (endCutoffArg_realChart_positive_neg h).le

/-- The end cutoff at the height `T` is one beyond the height `T + 1` of the end lift. -/
theorem endCutoff_realChart_positive_eq_one {T : ℝ} {ζ : ℝ × ℝ} (h : T + 1 ≤ ζ.1) :
    endCutoff T (realChart positive.cylindricalEndLift ζ) = 1 := by
  rw [endCutoff_eq_comp, comp_apply]
  exact smoothTransition.one_of_one_le (one_le_endCutoffArg_realChart_positive h)

/-- The derivative of the end cutoff at the height `T` vanishes below the height `T - 1` and
beyond the height `T + 1` of the end lift. -/
theorem fderiv_endCutoff_realChart_positive_eq_zero {T : ℝ} {ζ : ℝ × ℝ}
    (h : ζ.1 ≤ T - 1 ∨ T + 1 ≤ ζ.1) :
    fderiv ℝ (endCutoff T) (realChart positive.cylindricalEndLift ζ) = 0 := by
  rw [fderiv_endCutoff, smoothTransition.fderiv_add_mul_norm_sub_sq_eq_zero
    (h.imp (fun h ↦ (endCutoffArg_realChart_positive_neg h).le)
      one_le_endCutoffArg_realChart_positive), ContinuousLinearMap.zero_comp]

/-- **Bounds on the end cutoffs.** One positive bound for the end cutoffs at every height `T`, in
the form required by the transfer along the end lift (`endTransfer_mem_H1`). -/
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
  · have h := smoothTransition.norm_sub_mul_norm_fderiv_add_mul_norm_sub_sq_le hL (0 : ℂ) (-1)
      (Real.exp (-(4 * π * T))) (Complex.equivRealProdCLM.symm z)
    rw [sub_zero] at h
    rw [fderiv_endCutoff]
    calc ‖Complex.equivRealProdCLM.symm z‖ * ‖(fderiv ℝ (fun w : ℂ ↦ smoothTransition
            (-1 + Real.exp (-(4 * π * T)) * ‖w - 0‖ ^ 2)) (Complex.equivRealProdCLM.symm z)).comp
              Φ‖
        ≤ ‖Complex.equivRealProdCLM.symm z‖ * (‖fderiv ℝ (fun w : ℂ ↦ smoothTransition
            (-1 + Real.exp (-(4 * π * T)) * ‖w - 0‖ ^ 2)) (Complex.equivRealProdCLM.symm z)‖ *
              ‖Φ‖) := by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * L * (1 + |(-1 : ℝ)|) * ‖Φ‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ ≤ _ := by linarith

end EndCutoff

/-! ### The transfer with an end cutoff -/

section EndCutoffTransfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The jet coefficients of the transfers along the end lift with the end cutoffs are bounded,
uniformly in the height. -/
theorem exists_forall_norm_endTransferCoeff_endCutoff_le :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ T ζ, ‖endTransferCoeff (V := V) (endCutoff T) ζ‖ ≤ τ := by
  obtain ⟨B, hB0, hB⟩ := exists_endCutoff_bound
  exact ⟨_, by positivity, fun T ↦ norm_endTransferCoeff_le_of_bound (hB T)⟩

/-- Beyond the height `T + 1` of the end lift, where the end cutoff at the height `T` is `1` to
first order, the transfer with it has the jet coefficient of the transfer with the cutoff `1`. -/
theorem endTransferCoeff_endCutoff_of_add_one_le {T : ℝ} {ζ : ℝ × ℝ} (hζ : T + 1 ≤ ζ.1) :
    endTransferCoeff (V := V) (endCutoff T) ζ = endTransferCoeff (fun _ ↦ 1) ζ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [endTransferCoeff_apply_eq_smul_add, endCutoff_realChart_positive_eq_one hζ,
    fderiv_endCutoff_realChart_positive_eq_zero (Or.inr hζ)]
  simp

/-- The jet coefficient of the transfer with an end cutoff is essentially bounded. -/
theorem memLp_endTransferCoeff_endCutoff (T : ℝ) :
    MemLp (endTransferCoeff (V := V) (endCutoff T)) ∞ StripSobolev.stripMeasure :=
  memLp_endTransferCoeff (contDiff_endCutoff T) (exists_endCutoff_bound.choose_spec.2 T)

/-- **The far-end transfer.** The transfer along the end lift with the end cutoff at the height
`1`, which vanishes below the height `0` of the end lift and is `1` beyond the height `2`, as a
bounded operator from `W^{1,2}` of the cylinder to `W^{1,2}` of the plane
(`endTransfer_mem_H1`). -/
def farEndTransfer : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V univ cylindricalWeight :=
  ((endTransfer (endCutoff 1)).comp (CylinderSobolev.H1 V).subtypeL).codRestrict _
    fun x ↦ endTransfer_mem_H1 (contDiff_endCutoff 1)
      (exists_endCutoff_bound.choose_spec.2 1) x.property

/-- As an `L²` jet, the far-end transfer is the transfer with the end cutoff at the height `1`. -/
@[simp]
theorem coe_farEndTransfer (x : CylinderSobolev.H1 V) :
    (farEndTransfer x : Lp (V × V × V) 2 (volume.restrict (univ : Set (ℝ × ℝ)))) =
      endTransfer (endCutoff 1) (x : Lp (V × V × V) 2 StripSobolev.stripMeasure) :=
  (rfl)

/-- The far-end transfer is bounded by any bound of the jet coefficient of the transfer. -/
theorem norm_farEndTransfer_apply_le {τ : ℝ}
    (hτ : ∀ ζ, ‖endTransferCoeff (V := V) (endCutoff 1) ζ‖ ≤ τ) (x : CylinderSobolev.H1 V) :
    ‖farEndTransfer x‖ ≤ τ * ‖x‖ := by
  rw [← Submodule.norm_coe (farEndTransfer x), ← Submodule.norm_coe x, coe_farEndTransfer,
    endTransfer_apply, LinearIsometryEquiv.norm_map]
  exact norm_jetOperator_apply_le (memLp_endTransferCoeff_endCutoff 1) (ae_of_all _ hτ) _

end EndCutoffTransfer

end TauCeti.Floer.PSSPlane
