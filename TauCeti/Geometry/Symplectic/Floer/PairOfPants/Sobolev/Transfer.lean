/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Analysis.Sobolev.Conformal
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Transfer between the cylinder and the pair of pants along an end chart

The linearized Floer operator on the pair of pants `S = ℂ ∖ {0, 1}` is realized on the Sobolev space
`W^{1,2}_0(S, V)` of the cylindrical metric (`TauCeti.ConformalSobolev.H1 V S ρ` for the cylindrical
weight `ρ = TauCeti.Floer.cylindricalWeight`), written in the coordinate `w` of `ℂ`, while the model
operators of its ends, the linearized operators at the stationary cylinders over the asymptotic
orbits, live on `W^{1,2}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.H1`). A parametrix of the operator
on `S` is spliced from inverses of the end models, and this file supplies the change of
coordinates it needs: it moves `L²` functions and `W^{1,2}` sections between the strip
`ℝ × [0, 1]` and `S` along the positive end chart `φ'_q` of an end `q`
(`TauCeti.Floer.positiveEndChart`), and identifies the first-order operators on the two sides.

The positive end chart is holomorphic, of period one in the angular coordinate, and maps the band
`ℝ × [0, 1)` bijectively onto the plane with the center `c_q` of the end removed
(`TauCeti.Floer.image_positiveEndChart_univ_prod_Ico`); for `c_q = 0` this is the whole cylinder,
including the part `s < 0` that covers the rest of `S` up to one point. Its inverse on the band is
given by the **band coordinates** `TauCeti.Floer.endBandCoord`, the positive end coordinates with
the angular coordinate reduced to `[0, 1)`. The derivative of `φ'_q` at `ζ` is a rotation followed
by multiplication by the **conformal scale** `r(ζ) = 2π |φ'_q(ζ) - c_q|`
(`TauCeti.Floer.positiveEndChartScale`), whose square is the Jacobian.

* **The `L²` isometry.** By the change of variables formula
  (`TauCeti.Floer.setLIntegral_thricePuncturedSphereReal_eq_lintegral_positiveEndChart`),
  `h ↦ (h / r) ∘ ψ`, for the band coordinates `ψ`, is a linear isometric equivalence
  `TauCeti.Floer.positiveEndChartLp` from `L²` of the strip onto `L²(S)`, with inverse
  `g ↦ r · (g ∘ φ'_q)`. Since the `L²` norm of `D ξ` for a first-order operator
  `D = ∂s + J ∂t + C` is conformally invariant, this is the change of variables for the values of
  first-order operators.
* **Transfer of sections.** For a cutoff `β` on the plane vanishing near every point outside `S`
  other than `c_q`, a test section `ξ` of the cylinder becomes the test section
  `β · (ξ ∘ ψ)` of `S` (`TauCeti.Floer.endTransferSection`,
  `TauCeti.Floer.endTransferSection_mem_testSection`). By the chain rule its conformal jet
  `(√ρ ξ', ∂s ξ', ∂t ξ')` at `φ'_q(ζ)` is `1 / r(ζ)` times a linear image of the jet
  `(ξ, ∂s ξ, ∂t ξ)` of `ξ` at `ζ`, under the **jet coefficient of the transfer**
  `TauCeti.Floer.endTransferCoeff` (`jet_smul_comp_positiveEndCoord_positiveEndChart`). This
  coefficient is `β(φ'_q)` times the one for the cutoff `1`, plus a term that only reads the value
  of a jet and involves the derivative of `β` (`TauCeti.Floer.endTransferCoeff_apply_eq_smul_add`).
* **Transfer of `W^{1,2}`.** If `|β|`, `|w - c_q| √ρ |β|` and `|w - c_q| ‖dβ‖` are bounded, the jet
  coefficient is bounded (`TauCeti.Floer.norm_endTransferCoeff_le_of_bound`), hence essentially
  bounded (`TauCeti.Floer.memLp_endTransferCoeff`), and its first-order
  operator followed by the `L²` isometry, `TauCeti.Floer.endTransfer`, sends the jet of every test
  section of the cylinder to the conformal jet of its transfer
  (`TauCeti.Floer.endTransfer_jetLp_ae_eq`). Hence it maps `W^{1,2}(ℝ × S¹, V)` into
  `W^{1,2}_0(S, V)` (`TauCeti.Floer.endTransfer_mem_H1`).
* **Cutoffs near the punctures.** The cutoff of the end `q` at the height `T`
  (`TauCeti.Floer.endCutoff`) is `ψ(a + b |w - c_q|²)`, radial around the center `c_q` of the end,
  for the smooth transition function `ψ`, with values in `[0, 1]` (`TauCeti.Floer.endCutoff_nonneg`,
  `TauCeti.Floer.endCutoff_le_one`). Read in the end chart it vanishes below the height
  `T - 1` and is one beyond the height `T + 1`, for `T ≥ 1` it satisfies the bounds of
  `TauCeti.Floer.endTransfer_mem_H1` uniformly in `T` (`TauCeti.Floer.exists_endCutoff_bound`),
  and the three end cutoffs sum to one outside the truncation `S_{T+1}`
  (`TauCeti.Floer.sum_endCutoff_eq_one`). The jet coefficients of the transfers with the end
  cutoffs at the heights `T ≥ 1` are bounded uniformly in `T`
  (`TauCeti.Floer.exists_forall_norm_endTransferCoeff_endCutoff_le`), and beyond the height
  `T + 1` they are that of the cutoff `1`
  (`TauCeti.Floer.endTransferCoeff_endCutoff_of_add_one_le`). The transfer with the end cutoff at
  the height `1` is a bounded operator `TauCeti.Floer.farEndTransfer` from `W^{1,2}(ℝ × S¹, V)` to
  `W^{1,2}_0(S, V)`.
* **Operators along the transfer.** A first-order operator on `S` with an essentially bounded
  coefficient field `M` on conformal jets, applied after the transfer, is the `L²` isometry applied
  after the first-order operator on the strip with coefficient field
  `ζ ↦ M(φ'_q(ζ)) ∘ endTransferCoeff q β ζ` (`TauCeti.Floer.jetOperator_endTransfer`). This holds
  for every `L²` jet, so the operator on `S` read along an end chart is a first-order operator on
  the strip with an essentially bounded coefficient field. Conversely, the operator on `S` applied
  to an `L²` jet and read back along the chart by the inverse isometry is the operator of
  `M ∘ φ'_q` on the read jet (`TauCeti.Floer.positiveEndChartLp_symm_jetOperator`). For the
  linearized Floer operator of a pair of pants, this coefficient field and its convergence to a
  model built from the stationary cylinder operator at the asymptotic orbit are in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Model`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants operator through its cylindrical
  ends.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Topology

namespace TauCeti.Floer

/-! ### The change of variables along an end chart -/

/-- Lebesgue measure on `S` is Lebesgue measure on the plane with the center of an end removed:
the two sets differ by at most one point. -/
theorem volume_restrict_thricePuncturedSphereReal_eq (q : Puncture) :
    volume.restrict thricePuncturedSphereReal =
      volume.restrict {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ q.endCenter} := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  refine (Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal).trans
    (Measure.restrict_eq_self_of_ae_mem ?_).symm
  filter_upwards [Measure.ae_ne volume (Complex.equivRealProdCLM q.endCenter)] with z hz h
  exact hz (by rw [← h, ContinuousLinearEquiv.apply_symm_apply])

/-- **Change of variables along an end chart.** The integral of a function over `S` is the
integral over the strip `ℝ × [0, 1]` of the function read in the positive end chart `φ'_q`, times
the Jacobian of `φ'_q`. -/
theorem setLIntegral_thricePuncturedSphereReal_eq_lintegral_positiveEndChart (q : Puncture)
    (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ z in thricePuncturedSphereReal, G z =
      ∫⁻ ζ, ENNReal.ofReal (positiveEndChartScale q ζ ^ 2) * G (positiveEndChart q ζ)
        ∂StripSobolev.stripMeasure := by
  rw [volume_restrict_thricePuncturedSphereReal_eq q, ← image_positiveEndChart_univ_prod_Ico,
    lintegral_image_positiveEndChart q MeasurableSet.univ,
    StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico]
  refine lintegral_congr fun ζ ↦ ?_
  rw [sq_positiveEndChartScale, abs_of_pos (det_fderiv_positiveEndChart_pos q ζ)]

/-- The positive end chart is quasi-measure-preserving from the strip to `S`. -/
theorem quasiMeasurePreserving_positiveEndChart (q : Puncture) :
    QuasiMeasurePreserving (positiveEndChart q) StripSobolev.stripMeasure
      (volume.restrict thricePuncturedSphereReal) := by
  have hm : Measurable (positiveEndChart q) := (contDiff_positiveEndChart q 0).continuous.measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_⟩
  rw [Measure.map_apply hm hA]
  have h := setLIntegral_thricePuncturedSphereReal_eq_lintegral_positiveEndChart q (A.indicator 1)
  rw [lintegral_indicator_one hA, h0] at h
  have hmeas : Measurable fun ζ ↦
      ENNReal.ofReal (positiveEndChartScale q ζ ^ 2) * A.indicator 1 (positiveEndChart q ζ) :=
    (ENNReal.measurable_ofReal.comp ((continuous_positiveEndChartScale q).pow 2).measurable).mul
      ((measurable_one.indicator hA).comp hm)
  have hae := (lintegral_eq_zero_iff hmeas).1 h.symm
  refine measure_eq_zero_iff_ae_notMem.2 (hae.mono fun ζ hζ hζA ↦ ?_)
  rw [Pi.zero_apply, mul_eq_zero, ENNReal.ofReal_eq_zero,
    indicator_of_mem (mem_preimage.1 hζA), Pi.one_apply] at hζ
  rcases hζ with h | h
  · exact (pow_pos (positiveEndChartScale_pos q ζ) 2).not_ge h
  · exact one_ne_zero h

/-- The band coordinates of an end are quasi-measure-preserving from `S` to the strip. -/
theorem quasiMeasurePreserving_endBandCoord (q : Puncture) :
    QuasiMeasurePreserving (endBandCoord q) (volume.restrict thricePuncturedSphereReal)
      StripSobolev.stripMeasure := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  refine ⟨(measurable_endBandCoord q).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_⟩
  rw [Measure.map_apply (measurable_endBandCoord q) hA, Measure.restrict_apply'
    isOpen_thricePuncturedSphereReal.measurableSet]
  set B : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1
  have hAB : volume (A ∩ B) = 0 := by
    rw [StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico, Measure.restrict_apply hA] at h0
    exact h0
  refine measure_mono_null (t := positiveEndChart q '' (A ∩ B)) (fun z hz ↦
    ⟨endBandCoord q z, ⟨hz.1, endBandCoord_mem q z⟩,
      positiveEndChart_endBandCoord q (ne_endCenter hz.2 q)⟩)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun ζ _ ↦ ((contDiff_positiveEndChart q 1).differentiable one_ne_zero
        ζ).differentiableWithinAt) hAB)


/-! ### The `L²` isometry between the strip and `S` -/

section Lp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Reading a function on `S` in the positive end chart and multiplying by the conformal scale
preserves its `L²` norm. -/
theorem eLpNorm_smul_comp_positiveEndChart (q : Puncture) {g : ℝ × ℝ → W}
    (hg : AEStronglyMeasurable g (volume.restrict thricePuncturedSphereReal)) :
    eLpNorm (fun ζ ↦ positiveEndChartScale q ζ • g (positiveEndChart q ζ)) 2
        StripSobolev.stripMeasure = eLpNorm g 2 (volume.restrict thricePuncturedSphereReal) := by
  have hm : AEStronglyMeasurable (fun ζ ↦ positiveEndChartScale q ζ • g (positiveEndChart q ζ))
      StripSobolev.stripMeasure :=
    (continuous_positiveEndChartScale q).aestronglyMeasurable.smul
      (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_positiveEndChart q))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    setLIntegral_thricePuncturedSphereReal_eq_lintegral_positiveEndChart q]
  congr 1
  refine lintegral_congr fun ζ ↦ ?_
  simp [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (positiveEndChartScale_pos q ζ).le,
    ENNReal.ofReal_pow (positiveEndChartScale_pos q ζ).le]

/-- Reading a function on the strip in the band coordinates of an end and dividing by the
conformal scale preserves its `L²` norm. -/
theorem eLpNorm_inv_smul_comp_endBandCoord (q : Puncture) {h : ℝ × ℝ → W}
    (hh : AEStronglyMeasurable h StripSobolev.stripMeasure) :
    eLpNorm (fun z ↦ (positiveEndChartScale q (endBandCoord q z))⁻¹ • h (endBandCoord q z)) 2
        (volume.restrict thricePuncturedSphereReal) = eLpNorm h 2 StripSobolev.stripMeasure := by
  have hm : AEStronglyMeasurable
      (fun z ↦ (positiveEndChartScale q (endBandCoord q z))⁻¹ • h (endBandCoord q z))
      (volume.restrict thricePuncturedSphereReal) :=
    ((continuous_positiveEndChartScale q).measurable.comp
      (measurable_endBandCoord q)).inv.aestronglyMeasurable.smul
      (hh.comp_quasiMeasurePreserving (quasiMeasurePreserving_endBandCoord q))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh,
    setLIntegral_thricePuncturedSphereReal_eq_lintegral_positiveEndChart q]
  congr 1
  rw [StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico]
  refine setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ico) fun ζ hζ ↦ ?_
  have hpos := positiveEndChartScale_pos q ζ
  simp [endBandCoord_positiveEndChart q hζ.2, eNorm_smul, mul_pow, ← mul_assoc,
    Real.eNorm_eq_ofReal (inv_pos.2 hpos).le, ← ENNReal.ofReal_pow, ← ENNReal.ofReal_mul,
    hpos.le, hpos.ne']

/-- Reading an `L²` function on `S` in the positive end chart and multiplying by the conformal scale
gives an `L²` function on the strip. -/
theorem memLp_smul_comp_positiveEndChart (q : Puncture) {g : ℝ × ℝ → W}
    (hg : MemLp g 2 (volume.restrict thricePuncturedSphereReal)) :
    MemLp (fun ζ ↦ positiveEndChartScale q ζ • g (positiveEndChart q ζ)) 2
      StripSobolev.stripMeasure := by
  rw [memLp_iff, eLpNorm_smul_comp_positiveEndChart q hg.aestronglyMeasurable]
  exact hg

/-- Reading an `L²` function on the strip in the band coordinates of an end and dividing by the
conformal scale gives an `L²` function on `S`. -/
theorem memLp_inv_smul_comp_endBandCoord (q : Puncture) {h : ℝ × ℝ → W}
    (hh : MemLp h 2 StripSobolev.stripMeasure) :
    MemLp (fun z ↦ (positiveEndChartScale q (endBandCoord q z))⁻¹ • h (endBandCoord q z)) 2
      (volume.restrict thricePuncturedSphereReal) := by
  rw [memLp_iff, eLpNorm_inv_smul_comp_endBandCoord q hh.aestronglyMeasurable]
  exact hh

/-- Reading an `L²` function on `S` in the positive end chart, multiplied by the conformal scale,
as a linear isometry into `L²` of the strip. Its inverse is `positiveEndChartLp`. -/
private def positiveEndChartLpPull (q : Puncture) :
    Lp W 2 (volume.restrict thricePuncturedSphereReal) →ₗᵢ[ℝ] Lp W 2 StripSobolev.stripMeasure where
  toFun g := (memLp_smul_comp_positiveEndChart q (Lp.memLp g)).toLp _
  map_add' g h := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_smul_comp_positiveEndChart q (Lp.memLp (g + h))),
      Lp.coeFn_add ((memLp_smul_comp_positiveEndChart q (Lp.memLp g)).toLp _)
        ((memLp_smul_comp_positiveEndChart q (Lp.memLp h)).toLp _),
      MemLp.coeFn_toLp (memLp_smul_comp_positiveEndChart q (Lp.memLp g)),
      MemLp.coeFn_toLp (memLp_smul_comp_positiveEndChart q (Lp.memLp h)),
      (quasiMeasurePreserving_positiveEndChart q).ae (Lp.coeFn_add g h)] with ζ h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅, Pi.add_apply, smul_add]
  map_smul' c g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_smul_comp_positiveEndChart q (Lp.memLp (c • g))),
      Lp.coeFn_smul c ((memLp_smul_comp_positiveEndChart q (Lp.memLp g)).toLp _),
      MemLp.coeFn_toLp (memLp_smul_comp_positiveEndChart q (Lp.memLp g)),
      (quasiMeasurePreserving_positiveEndChart q).ae (Lp.coeFn_smul c g)] with ζ h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₂, h₁, Pi.smul_apply, h₃, h₄, Pi.smul_apply, smul_comm]
  norm_map' g := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
      eLpNorm_smul_comp_positiveEndChart q (Lp.aestronglyMeasurable g), Lp.norm_def]

private theorem coeFn_positiveEndChartLpPull (q : Puncture)
    (g : Lp W 2 (volume.restrict thricePuncturedSphereReal)) :
    positiveEndChartLpPull q g =ᵐ[StripSobolev.stripMeasure]
      fun ζ ↦ positiveEndChartScale q ζ • g (positiveEndChart q ζ) :=
  MemLp.coeFn_toLp (memLp_smul_comp_positiveEndChart q (Lp.memLp g))

private theorem positiveEndChartLpPull_toLp (q : Puncture) (h : Lp W 2 StripSobolev.stripMeasure) :
    positiveEndChartLpPull q ((memLp_inv_smul_comp_endBandCoord q (Lp.memLp h)).toLp _) = h := by
  refine Lp.ext ?_
  filter_upwards
    [coeFn_positiveEndChartLpPull q ((memLp_inv_smul_comp_endBandCoord q (Lp.memLp h)).toLp _),
    (quasiMeasurePreserving_positiveEndChart q).ae
      (MemLp.coeFn_toLp (memLp_inv_smul_comp_endBandCoord q (Lp.memLp h))),
    StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico ▸
      ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ico)] with ζ h₁ h₂ hζ
  rw [h₁, h₂, endBandCoord_positiveEndChart q hζ.2, smul_inv_smul₀
    (positiveEndChartScale_pos q ζ).ne']

/-- **The `L²` isometry along an end chart.** The positive end chart `φ'_q` of the end `q`
identifies `L²` of the strip `ℝ × [0, 1]` isometrically with `L²(S)`: a function `h` on the strip
goes to `z ↦ h(ζ) / |dφ'_q(ζ)|` for the band coordinates `ζ` of `z`
(`coeFn_positiveEndChartLp`), and the inverse multiplies a function on `S` read in the chart by the
conformal scale `|dφ'_q|` (`coeFn_positiveEndChartLp_symm`). This is the change of variables for the
values of first-order operators, whose `L²` norm is conformally invariant. -/
def positiveEndChartLp (q : Puncture) :
    Lp W 2 StripSobolev.stripMeasure ≃ₗᵢ[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal) :=
  (LinearIsometryEquiv.ofSurjective (positiveEndChartLpPull q) fun h ↦
    ⟨_, positiveEndChartLpPull_toLp q h⟩).symm

/-- The inverse of the `L²` isometry along an end chart reads a function on `S` in the positive end
chart and multiplies it by the conformal scale. -/
theorem coeFn_positiveEndChartLp_symm (q : Puncture)
    (g : Lp W 2 (volume.restrict thricePuncturedSphereReal)) :
    (positiveEndChartLp q).symm g =ᵐ[StripSobolev.stripMeasure]
      fun ζ ↦ positiveEndChartScale q ζ • g (positiveEndChart q ζ) := by
  rw [positiveEndChartLp, LinearIsometryEquiv.symm_symm]
  exact coeFn_positiveEndChartLpPull q g

/-- The `L²` isometry along an end chart reads a function on the strip in the band coordinates and
divides it by the conformal scale. -/
theorem coeFn_positiveEndChartLp (q : Puncture) (h : Lp W 2 StripSobolev.stripMeasure) :
    positiveEndChartLp q h =ᵐ[volume.restrict thricePuncturedSphereReal]
      fun z ↦ (positiveEndChartScale q (endBandCoord q z))⁻¹ • h (endBandCoord q z) := by
  have heq : positiveEndChartLp q h = (memLp_inv_smul_comp_endBandCoord q (Lp.memLp h)).toLp _ := by
    refine (positiveEndChartLp q).symm.injective ?_
    rw [LinearIsometryEquiv.symm_apply_apply, positiveEndChartLp, LinearIsometryEquiv.symm_symm]
    exact (positiveEndChartLpPull_toLp q h).symm
  rw [heq]
  exact MemLp.coeFn_toLp _

/-- Multiplication by a function `β` on `S` is, through the `L²` isometry along an end chart,
multiplication by `β` read in the chart. -/
theorem positiveEndChartLp_ae_eq_smul (q : Puncture) {β : ℝ × ℝ → ℝ}
    (g : Lp W 2 (volume.restrict thricePuncturedSphereReal))
    {f : Lp W 2 StripSobolev.stripMeasure} (hf : f =ᵐ[StripSobolev.stripMeasure]
      fun ζ ↦ β (positiveEndChart q ζ) • (positiveEndChartLp q).symm g ζ) :
    positiveEndChartLp q f =ᵐ[volume.restrict thricePuncturedSphereReal] fun z ↦ β z • g z := by
  filter_upwards [coeFn_positiveEndChartLp q f, (quasiMeasurePreserving_endBandCoord q).ae hf,
    (quasiMeasurePreserving_endBandCoord q).ae (coeFn_positiveEndChartLp_symm q g),
    ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet] with z h₁ h₂ h₃ hz
  have hφ := positiveEndChart_endBandCoord q
    (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)
  rw [h₁, h₂, h₃, hφ, smul_comm, inv_smul_smul₀ (positiveEndChartScale_pos q _).ne']

/-- The part of `S` beyond the height `R` of the end `q`, the points whose longitudinal coordinate
in the positive end coordinates of `q` is at least `R`, is measurable. -/
theorem measurableSet_le_positiveEndCoord (q : Puncture) (R : ℝ) :
    MeasurableSet {z : ℝ × ℝ | R ≤ (positiveEndCoord q z).1} :=
  measurableSet_le measurable_const (measurable_positiveEndCoord q).fst

/-- Cutting a strip section off to the part beyond the height `a` and reading it along the end
chart of `q` is cutting its reading along the chart off to the part of the end beyond `a`. -/
theorem positiveEndChartLp_indicatorMultiplication (q : Puncture) (a : ℝ)
    (f : Lp W 2 StripSobolev.stripMeasure) :
    positiveEndChartLp q (Lp.indicatorMultiplication ℝ 2
        (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | a ≤ z.1})
        f) =
      Lp.indicatorMultiplication ℝ 2 (measurableSet_le_positiveEndCoord q a)
        (positiveEndChartLp q f) := by
  have hpull := positiveEndChartLp_ae_eq_smul q
    (β := {z : ℝ × ℝ | a ≤ (positiveEndCoord q z).1}.indicator 1) (positiveEndChartLp q f) (by
      rw [LinearIsometryEquiv.symm_apply_apply]
      filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ)
        (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | a ≤ z.1})
        f] with ζ hζ
      rw [hζ]
      by_cases hζa : a ≤ ζ.1
      · rw [indicator_of_mem (show ζ ∈ {z : ℝ × ℝ | a ≤ z.1} from hζa),
          indicator_of_mem (show positiveEndChart q ζ ∈
            {z : ℝ × ℝ | a ≤ (positiveEndCoord q z).1} by simpa using hζa), Pi.one_apply,
          one_smul]
      · rw [indicator_of_notMem (show ζ ∉ {z : ℝ × ℝ | a ≤ z.1} from hζa),
          indicator_of_notMem (show positiveEndChart q ζ ∉
            {z : ℝ × ℝ | a ≤ (positiveEndCoord q z).1} by simpa using hζa), zero_smul])
  refine Lp.ext ?_
  filter_upwards [hpull, Lp.indicatorMultiplication_ae (𝕜 := ℝ)
    (measurableSet_le_positiveEndCoord q a) (positiveEndChartLp q f)] with z h₁ h₂
  rw [h₁, h₂]
  by_cases hz : z ∈ {z : ℝ × ℝ | a ≤ (positiveEndCoord q z).1}
  · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, one_smul]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_smul]

/-- **Reading a neck function back on `S`.** Let `Φ` be continuous on the neck
`N = [R - 1, R + 1] × [0, 1]` of the strip and bounded there by `c`. If a function `g` on `S` is
almost everywhere `λ⁻¹ 1_N Φ` read in the band coordinates of the end `q`, then `g` lies in `L²(S)`
with `‖g‖_{L²(S)} ≤ 2 c`. -/
theorem memLp_and_eLpNorm_le_of_ae_eq_inv_smul_indicator (q : Puncture) {Φ : ℝ × ℝ → W}
    {R c : ℝ} (hΦ : ContinuousOn Φ (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1))
    (hc : ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1, ‖Φ ζ‖ ≤ c) {g : ℝ × ℝ → W}
    (hg : g =ᵐ[volume.restrict thricePuncturedSphereReal] fun z ↦
      (positiveEndChartScale q (endBandCoord q z))⁻¹ •
        (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator Φ (endBandCoord q z)) :
    MemLp g 2 (volume.restrict thricePuncturedSphereReal) ∧
      (eLpNorm g 2 (volume.restrict thricePuncturedSphereReal)).toReal ≤ 2 * c := by
  set N := Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  have hN : MeasurableSet N := measurableSet_Icc.prod measurableSet_Icc
  have hc0 : 0 ≤ c :=
    (norm_nonneg _).trans (hc (R, 0) ⟨⟨by linarith, by linarith⟩, le_rfl, zero_le_one⟩)
  have hGm : AEStronglyMeasurable (N.indicator Φ) StripSobolev.stripMeasure :=
    (aestronglyMeasurable_indicator_iff hN).2 (hΦ.aestronglyMeasurable hN)
  have hGc (ζ : ℝ × ℝ) : ‖N.indicator Φ ζ‖ ≤ c := by
    rw [norm_indicator_eq_indicator_norm]
    exact indicator_le' hc (fun _ _ ↦ hc0) ζ
  have hG : MemLp (N.indicator Φ) 2 StripSobolev.stripMeasure :=
    StripSobolev.memLp_stripMeasure_of_bound_of_eq_zero hGm (R := |R| + 1) (fun ζ _ ↦ hGc ζ)
      (fun ζ hζ ↦ indicator_of_notMem (fun h ↦ (not_lt.2 (abs_le.2
        ⟨by linarith [h.1.1, neg_abs_le R], by linarith [h.1.2, le_abs_self R]⟩)) hζ) Φ) 2
  -- The neck has area `2`.
  have hGn : eLpNorm (N.indicator Φ) 2 StripSobolev.stripMeasure ≤ 2 * ENNReal.ofReal c :=
    StripSobolev.eLpNorm_le_of_ae_bound_of_ae_eq_zero_off_window one_le_two hGm
      (.of_forall fun _ hζ ↦ indicator_of_notMem hζ _) (.of_forall hGc)
  refine ⟨(memLp_congr_ae hg).2 (memLp_inv_smul_comp_endBandCoord q hG), ?_⟩
  rw [eLpNorm_congr_ae hg, eLpNorm_inv_smul_comp_endBandCoord q hGm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hGn.trans_eq ?_)
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

end Lp

/-! ### Jets read along an end chart -/

section Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **jet coefficient of the transfer along an end chart.** For a cutoff `β` on the plane and a
point `ζ` of the cylinder, with `w = φ'_q(ζ)`, conformal scale `r = |dφ'_q(ζ)|` and
`(a, b) = dφ'_q(ζ)(1, 0)`, it sends the jet `(x, y, z) = (ξ, ∂s ξ, ∂t ξ)` of a section `ξ` of the
cylinder at `ζ` to `r` times the conformal jet `(√ρ ξ', ∂s ξ', ∂t ξ')` at `w` of `ξ' = β · (ξ ∘ ψ)`,
for the inverse `ψ` of the chart (`jet_smul_comp_positiveEndCoord_positiveEndChart`):

`(r √ρ(w) β(w) x, r ∂sβ(w) x + β(w) (a y - b z) / r, r ∂tβ(w) x + β(w) (b y + a z) / r)`. -/
def endTransferCoeff (q : Puncture) (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) :
    V × V × V →L[ℝ] V × V × V :=
  let w := positiveEndChart q ζ
  let r := positiveEndChartScale q ζ
  let a := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1
  let b := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2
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

theorem endTransferCoeff_apply (q : Puncture) (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) (v : V × V × V) :
    endTransferCoeff q β ζ v =
      ((positiveEndChartScale q ζ *
          (√(cylindricalWeight (positiveEndChart q ζ)) * β (positiveEndChart q ζ))) • v.1,
        (positiveEndChartScale q ζ * fderiv ℝ β (positiveEndChart q ζ) (1, 0)) • v.1 +
          (β (positiveEndChart q ζ) * (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 /
            positiveEndChartScale q ζ) • v.2.1 -
          (β (positiveEndChart q ζ) * (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 /
            positiveEndChartScale q ζ) • v.2.2,
        (positiveEndChartScale q ζ * fderiv ℝ β (positiveEndChart q ζ) (0, 1)) • v.1 +
          (β (positiveEndChart q ζ) * (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 /
            positiveEndChartScale q ζ) • v.2.1 +
          (β (positiveEndChart q ζ) * (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 /
            positiveEndChartScale q ζ) • v.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [endTransferCoeff]

/-- **The jet coefficient of the transfer splits off the cutoff.** The jet coefficient of the
transfer along an end chart with a cutoff `β` is `β(w)` times the jet coefficient of the transfer
with the cutoff `1`, plus a term which only reads the value of the jet: at `w = φ'_q(ζ)` with
conformal scale `r`, the jet `(x, y, z)` goes to `(0, r ∂sβ(w) x, r ∂tβ(w) x)`. -/
theorem endTransferCoeff_apply_eq_smul_add (q : Puncture) (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ)
    (v : V × V × V) :
    endTransferCoeff q β ζ v =
      β (positiveEndChart q ζ) • endTransferCoeff q (fun _ ↦ 1) ζ v +
        (0, (positiveEndChartScale q ζ * fderiv ℝ β (positiveEndChart q ζ) (1, 0)) • v.1,
          (positiveEndChartScale q ζ * fderiv ℝ β (positiveEndChart q ζ) (0, 1)) • v.1) := by
  simp only [endTransferCoeff_apply, fderiv_const_apply, zero_apply,
    mul_zero, zero_smul, zero_add, mul_one]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, add_zero] <;> module

/-- A `C¹` section of the cylinder of period one in the angular coordinate, read in the positive
end coordinates of an end, is differentiable at every point of the image of the positive end
chart. -/
theorem differentiableAt_comp_positiveEndCoord_positiveEndChart (q : Puncture) {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ 1 ξ) (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (ζ : ℝ × ℝ) :
    DifferentiableAt ℝ (ξ ∘ positiveEndCoord q) (positiveEndChart q ζ) :=
  (contDiffAt_comp_positiveEndCoord q hξ (periodic_zero_prodMk_iff.2 hξp)
    (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ)).differentiableAt one_ne_zero

/-- **Derivatives along an end chart.** Let `ξ` be a `C¹` section of the cylinder, of period one in
the angular coordinate, read in the positive end coordinates `ψ` of the end `q`. At `w = φ'_q(ζ)`,
with conformal scale `r` and `(a, b) = dφ'_q(ζ)(1, 0)`, the partial derivatives of `ξ ∘ ψ` are
`(a ∂s ξ - b ∂t ξ) / r²` and `(b ∂s ξ + a ∂t ξ) / r²`, the derivatives of `ξ` at `ζ` read through
the inverse of the rotation and dilation `dφ'_q(ζ)`. -/
theorem fderiv_comp_positiveEndCoord_positiveEndChart (q : Puncture) {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ 1 ξ) (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (ζ : ℝ × ℝ) :
    fderiv ℝ (ξ ∘ positiveEndCoord q) (positiveEndChart q ζ) (1, 0) =
        (positiveEndChartScale q ζ ^ 2)⁻¹ •
          ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • fderiv ℝ ξ ζ (1, 0) -
            (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 • fderiv ℝ ξ ζ (0, 1)) ∧
      fderiv ℝ (ξ ∘ positiveEndCoord q) (positiveEndChart q ζ) (0, 1) =
        (positiveEndChartScale q ζ ^ 2)⁻¹ •
          ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 • fderiv ℝ ξ ζ (1, 0) +
            (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 • fderiv ℝ ξ ζ (0, 1)) := by
  set L := fderiv ℝ (ξ ∘ positiveEndCoord q) (positiveEndChart q ζ)
  have hFd := differentiableAt_comp_positiveEndCoord_positiveEndChart q hξ hξp ζ
  -- The chain rule for `(ξ ∘ ψ) ∘ φ'_q = ξ` expresses the derivatives of `ξ` through `L`.
  have hchain (v : ℝ × ℝ) : fderiv ℝ ξ ζ v = L (fderiv ℝ (positiveEndChart q) ζ v) := by
    have h := fderiv_comp ζ hFd ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
    rw [comp_positiveEndCoord_positiveEndChart hξp q] at h
    rw [h, ContinuousLinearMap.comp_apply]
  set a := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1
  set b := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2
  have hab : fderiv ℝ (positiveEndChart q) ζ (1, 0) = (a, b) := Prod.mk.eta.symm
  have hr2 : positiveEndChartScale q ζ ^ 2 = a ^ 2 + b ^ 2 :=
    sq_positiveEndChartScale_eq_sq_add_sq q ζ
  have h2 : a ^ 2 + b ^ 2 ≠ 0 := hr2 ▸ pow_ne_zero 2 (positiveEndChartScale_pos q ζ).ne'
  have hlin (c d : ℝ) : L (c, d) = c • L (1, 0) + d • L (0, 1) := by
    rw [show ((c, d) : ℝ × ℝ) = c • (1, 0) + d • (0, 1) by ext <;> simp, map_add, map_smul,
      map_smul]
  have hs : fderiv ℝ ξ ζ (1, 0) = a • L (1, 0) + b • L (0, 1) := by
    rw [hchain, hab, hlin]
  have ht : fderiv ℝ ξ ζ (0, 1) = -b • L (1, 0) + a • L (0, 1) := by
    rw [hchain, fderiv_positiveEndChart_apply_zero_one, hlin]
  rw [hs, ht, hr2]
  constructor <;> rw [eq_inv_smul_iff₀ h2] <;> module

/-- **Jets along an end chart.** Let `ξ` be a `C¹` section of the cylinder, of period one in the
angular coordinate, and `β` a function differentiable at `w = φ'_q(ζ)`. Then the conformal jet of
`β · (ξ ∘ ψ)` at `w`, for the positive end coordinates `ψ` of the end `q`, is the image of the jet
of `ξ` at `ζ` under the jet coefficient of the transfer, divided by the conformal scale. -/
theorem jet_smul_comp_positiveEndCoord_positiveEndChart (q : Puncture) {β : ℝ × ℝ → ℝ}
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (ζ : ℝ × ℝ)
    (hβ : DifferentiableAt ℝ β (positiveEndChart q ζ)) :
    ConformalSobolev.jet cylindricalWeight (fun z ↦ β z • ξ (positiveEndCoord q z))
        (positiveEndChart q ζ) =
      (positiveEndChartScale q ζ)⁻¹ • endTransferCoeff q β ζ (StripSobolev.jet ξ ζ) := by
  have hFd := differentiableAt_comp_positiveEndCoord_positiveEndChart q hξ hξp ζ
  have hFw : ξ (positiveEndCoord q (positiveEndChart q ζ)) = ξ ζ :=
    congrFun (comp_positiveEndCoord_positiveEndChart hξp q) ζ
  -- The Leibniz rule for `β · (ξ ∘ ψ)`.
  have hβF (v : ℝ × ℝ) :
      fderiv ℝ (fun z ↦ β z • ξ (positiveEndCoord q z)) (positiveEndChart q ζ) v =
      fderiv ℝ β (positiveEndChart q ζ) v • ξ ζ +
        β (positiveEndChart q ζ) • fderiv ℝ (ξ ∘ positiveEndCoord q) (positiveEndChart q ζ) v := by
    rw [fderiv_fun_smul (f := fun z ↦ ξ (positiveEndCoord q z)) hβ hFd, ← hFw]
    simp [add_comm, Function.comp_def]
  obtain ⟨hX, hY⟩ := fderiv_comp_positiveEndCoord_positiveEndChart q hξ hξp ζ
  have hr : positiveEndChartScale q ζ ≠ 0 := (positiveEndChartScale_pos q ζ).ne'
  rw [ConformalSobolev.jet_apply, StripSobolev.jet_apply, endTransferCoeff_apply, hβF, hβF, hX, hY,
    hFw]
  simp only [Prod.smul_mk, smul_add, smul_sub, smul_smul, inv_mul_cancel_left₀ hr]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> module

/-- A bound on the jet coefficient of the transfer along an end chart, at `w = φ'_q(ζ)` with
conformal scale `r`: `r √ρ(w) |β(w)| + r ‖dβ(w)‖ + 2 |β(w)|`. -/
theorem norm_endTransferCoeff_le (q : Puncture) (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) :
    ‖endTransferCoeff (V := V) q β ζ‖ ≤
      positiveEndChartScale q ζ * (√(cylindricalWeight (positiveEndChart q ζ)) *
          |β (positiveEndChart q ζ)|) +
        positiveEndChartScale q ζ * ‖fderiv ℝ β (positiveEndChart q ζ)‖ +
        2 * |β (positiveEndChart q ζ)| := by
  set w := positiveEndChart q ζ with hw_def
  set r := positiveEndChartScale q ζ with hr_def
  have hr : 0 < r := positiveEndChartScale_pos q ζ
  have hd (v : ℝ × ℝ) (hv : ‖v‖ = 1) : |r * fderiv ℝ β w v| ≤ r * ‖fderiv ℝ β w‖ := by
    rw [abs_mul, abs_of_pos hr]
    gcongr
    simpa [hv] using (fderiv ℝ β w).le_opNorm v
  have hcoef (c : ℝ) (hc : |c| ≤ r) : |β w * c / r| ≤ |β w| := by
    rw [abs_div, abs_mul, abs_of_pos hr, div_le_iff₀ hr]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have hβa := hcoef _ (abs_fst_fderiv_positiveEndChart_le q ζ)
  have hβb := hcoef _ (abs_snd_fderiv_positiveEndChart_le q ζ)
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

/-- **The jet coefficient of the transfer with the cutoff `1` is bounded below**: it loses at most a
factor `2`. At `w = φ'_q(ζ)` with conformal scale `r`, the value component is multiplied by
`r √ρ(w) ≥ 2π`, since `r = 2π |w - c_q|` and `√ρ(w) ≥ |w - c_q|⁻¹`, and the two derivative
components are rotated by the unit tangent of the chart, which the inverse rotation undoes up to a
factor `2` in the sup norm. -/
theorem norm_le_two_mul_norm_endTransferCoeff_one (q : Puncture) (ζ : ℝ × ℝ) (v : V × V × V) :
    ‖v‖ ≤ 2 * ‖endTransferCoeff q (fun _ ↦ 1) ζ v‖ := by
  set r := positiveEndChartScale q ζ with hr_def
  set a := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 with ha_def
  set b := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 with hb_def
  set c := endTransferCoeff q (fun _ ↦ 1) ζ v with hc_def
  have hr : 0 < r := positiveEndChartScale_pos q ζ
  have hab : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← sq_positiveEndChartScale_eq_sq_add_sq]
    exact div_self (by positivity)
  have ha : |a / r| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (b / r)])
  have hb : |b / r| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (a / r)])
  -- The value component is multiplied by `r √ρ(w) ≥ 1`.
  have hρ : 1 ≤ r * √(cylindricalWeight (positiveEndChart q ζ)) := by
    have hρ0 := sqrt_cylindricalWeight_positiveEndChart_pos q ζ
    have h := (inv_le_iff_one_le_mul₀ hρ0).1 (inv_sqrt_cylindricalWeight_le_norm_sub_endCenter q
      (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ))
    rw [hr_def, positiveEndChartScale_apply]
    nlinarith [Real.two_le_pi]
  have hc : c = ((r * √(cylindricalWeight (positiveEndChart q ζ))) • v.1,
      (a / r) • v.2.1 - (b / r) • v.2.2, (b / r) • v.2.1 + (a / r) • v.2.2) := by
    simp only [hc_def, endTransferCoeff_apply, fderiv_const_apply, zero_apply, mul_zero, zero_smul,
      zero_add, mul_one, one_mul, ← hr_def, ← ha_def, ← hb_def]
  have hc1 : ‖c.1‖ ≤ ‖c‖ := norm_fst_le c
  have hc2 : ‖c.2.1‖ ≤ ‖c‖ := (norm_fst_le c.2).trans (norm_snd_le c)
  have hc3 : ‖c.2.2‖ ≤ ‖c‖ := (norm_snd_le c.2).trans (norm_snd_le c)
  -- The inverse rotation recovers the derivative components.
  have hy : v.2.1 = (a / r) • c.2.1 + (b / r) • c.2.2 := by
    rw [hc]
    calc v.2.1 = ((a / r) ^ 2 + (b / r) ^ 2) • v.2.1 := by rw [hab, one_smul]
      _ = _ := by module
  have hz : v.2.2 = -(b / r) • c.2.1 + (a / r) • c.2.2 := by
    rw [hc]
    calc v.2.2 = ((a / r) ^ 2 + (b / r) ^ 2) • v.2.2 := by rw [hab, one_smul]
      _ = _ := by module
  have hrot (u w : ℝ) (hu : |u| ≤ 1) (hw : |w| ≤ 1) : ‖u • c.2.1 + w • c.2.2‖ ≤ 2 * ‖c‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg u, abs_nonneg w, norm_nonneg c.2.1, norm_nonneg c.2.2]
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨hy ▸ hrot _ _ ha hb,
    hz ▸ hrot _ _ (by rwa [abs_neg]) ha⟩⟩
  have h1 : ‖c.1‖ = r * √(cylindricalWeight (positiveEndChart q ζ)) * ‖v.1‖ := by
    rw [hc, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  nlinarith [norm_nonneg v.1, norm_nonneg c]

/-- If a continuous function `β` vanishes near every point of the plane outside `S` other than the
center of the end `q`, then `√ρ β` is continuous away from that center. -/
theorem continuousAt_sqrt_cylindricalWeight_mul {q : Puncture} {β : ℝ × ℝ → ℝ}
    (hβ : Continuous β)
    (hβS : ∀ z ∈ tsupport β, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      z ∈ thricePuncturedSphereReal)
    {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ContinuousAt (fun z ↦ √(cylindricalWeight z) * β z) z := by
  by_cases hzS : z ∈ thricePuncturedSphereReal
  · exact (Real.continuous_sqrt.continuousAt.comp
      (isWeight_cylindricalWeight.continuousOn.continuousAt
        (isOpen_thricePuncturedSphereReal.mem_nhds hzS))).mul hβ.continuousAt
  · have hzβ : z ∉ tsupport β := fun h ↦ hzS (hβS z h hz)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hzβ] with y hy
    simp [hy]

/-- The jet coefficient of the transfer along an end chart is continuous, for a `C¹` cutoff
vanishing near the points of the plane outside `S` other than the center of the end. -/
theorem continuous_endTransferCoeff {q : Puncture} {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβS : ∀ z ∈ tsupport β, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      z ∈ thricePuncturedSphereReal) :
    Continuous (endTransferCoeff (V := V) q β) := by
  have hφ := (contDiff_positiveEndChart q 1).continuous
  have hr := continuous_positiveEndChartScale q
  have hr0 (ζ : ℝ × ℝ) : positiveEndChartScale q ζ ≠ 0 := (positiveEndChartScale_pos q ζ).ne'
  have hκ : Continuous fun ζ ↦ √(cylindricalWeight (positiveEndChart q ζ)) *
      β (positiveEndChart q ζ) :=
    continuous_iff_continuousAt.2 fun ζ ↦
      (continuousAt_sqrt_cylindricalWeight_mul hβ.continuous hβS
        (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ)).comp hφ.continuousAt
  have hdφ : Continuous fun ζ ↦ fderiv ℝ (positiveEndChart q) ζ (1, 0) :=
    ((contDiff_positiveEndChart q 1).continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- The weight `ρ` alone is not continuous, so `√ρ β` read in the chart enters as one coefficient.
  obtain ⟨κ, hκeq, hκc⟩ : ∃ κ : ℝ × ℝ → ℝ, (∀ ζ, √(cylindricalWeight (positiveEndChart q ζ)) *
      β (positiveEndChart q ζ) = κ ζ) ∧ Continuous κ := ⟨_, fun _ ↦ rfl, hκ⟩
  unfold endTransferCoeff
  simp only [hκeq]
  fun_prop (disch := first | exact hr0 | exact hr0 _)

end Jet

/-! ### Transfer of sections and jets -/

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **transfer of a section along an end chart**: a section `ξ` of the cylinder read in the
positive end coordinates of the end `q` and cut off by `β`, as a section of the plane. It is `0` at
the center of the end, where the end coordinates are not defined. -/
def endTransferSection (q : Puncture) (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  open Classical in
  if Complex.equivRealProdCLM.symm z = q.endCenter then 0 else β z • ξ (positiveEndCoord q z)

/-- The transferred section vanishes at the center of the end. -/
theorem endTransferSection_of_eq (q : Puncture) (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z = q.endCenter) : endTransferSection q β ξ z = 0 := by
  simp [endTransferSection, hz]

/-- Away from the center of the end, the transferred section is `β · (ξ ∘ ψ)`. -/
theorem endTransferSection_of_ne (q : Puncture) (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    endTransferSection q β ξ z = β z • ξ (positiveEndCoord q z) := by
  simp [endTransferSection, hz]

/-- Away from the center of the end, the transferred section is `β · (ξ ∘ ψ)` near every point. -/
theorem endTransferSection_eventuallyEq (q : Puncture) (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V)
    {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    endTransferSection q β ξ =ᶠ[𝓝 z] fun z ↦ β z • ξ (positiveEndCoord q z) := by
  filter_upwards [(isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const).mem_nhds
    hz] with y hy
  exact endTransferSection_of_ne q β ξ hy

/-- The transferred section of a section vanishing for `|s| ≥ R` vanishes outside the image of
`[-R, R] × [0, 1]` under the positive end chart. -/
theorem endTransferSection_eq_zero_of_notMem (q : Puncture) (β : ℝ × ℝ → ℝ) {ξ : ℝ × ℝ → V}
    (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) {R : ℝ} (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0)
    {z : ℝ × ℝ} (hz : z ∉ positiveEndChart q '' (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)) :
    endTransferSection q β ξ z = 0 := by
  by_cases hzc : Complex.equivRealProdCLM.symm z = q.endCenter
  · exact endTransferSection_of_eq q β ξ hzc
  rw [endTransferSection_of_ne q β ξ hzc, apply_positiveEndCoord_eq_apply_endBandCoord hξp]
  by_cases hs : R ≤ |(endBandCoord q z).1|
  · rw [← Prod.mk.eta (p := endBandCoord q z), hR _ _ hs, smul_zero]
  · refine absurd ⟨endBandCoord q z, ⟨abs_le.1 (not_le.1 hs).le, Ico_subset_Icc_self
      (endBandCoord_mem q z).2⟩, positiveEndChart_endBandCoord q hzc⟩ hz

/-- **Transferred test sections.** Let `β` be a `C²` cutoff vanishing near every point of the plane
outside `S` other than the center of the end `q`. The transfer along the end chart of `q` of a test
section of the cylinder is a test section of `S`. -/
theorem endTransferSection_mem_testSection (q : Puncture) {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβS : ∀ z ∈ tsupport β, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      z ∈ thricePuncturedSphereReal)
    {ξ : ℝ × ℝ → V} (hξ : ξ ∈ CylinderSobolev.testSection V) :
    endTransferSection q β ξ ∈ ConformalSobolev.testSection V thricePuncturedSphereReal := by
  obtain ⟨hξ2, hξp, R, hR⟩ := CylinderSobolev.mem_testSection_iff.1 hξ
  set K := positiveEndChart q '' (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image (contDiff_positiveEndChart q 0).continuous
  have hKc (z : ℝ × ℝ) (hz : z ∈ K) : Complex.equivRealProdCLM.symm z ≠ q.endCenter := by
    obtain ⟨ζ, -, rfl⟩ := hz
    exact equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ
  have hsuppK : tsupport (endTransferSection q β ξ) ⊆ K :=
    closure_minimal (fun z hz ↦ by_contra fun h ↦ hz
      (endTransferSection_eq_zero_of_notMem q β hξp hR h)) hK.isClosed
  have hsuppβ : tsupport (endTransferSection q β ξ) ⊆ tsupport β :=
    closure_mono fun z hz ↦ by
      by_contra h
      refine hz ?_
      by_cases hzc : Complex.equivRealProdCLM.symm z = q.endCenter
      · exact endTransferSection_of_eq q β ξ hzc
      · rw [endTransferSection_of_ne q β ξ hzc, Function.notMem_support.1 h, zero_smul]
  refine ConformalSobolev.mem_testSection_iff.2 ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_,
    hK.of_isClosed_subset (isClosed_tsupport _) hsuppK,
    fun z hz ↦ hβS z (hsuppβ hz) (hKc z (hsuppK hz))⟩
  by_cases hzc : Complex.equivRealProdCLM.symm z = q.endCenter
  · -- Near the center the transferred section vanishes.
    have hzK : z ∉ K := fun h ↦ hKc z h hzc
    refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
    exact endTransferSection_eq_zero_of_notMem q β hξp hR hy
  · exact (hβ.contDiffAt.smul
      (contDiffAt_comp_positiveEndCoord q hξ2
        (periodic_zero_prodMk_iff.2 hξp) hzc)).congr_of_eventuallyEq
      (endTransferSection_eventuallyEq q β ξ hzc)

/-- Read along the end chart, a continuous cutoff `β` with `|β| ≤ B` away from the center `c_q` of
the end is essentially bounded on the strip. -/
theorem memLp_comp_positiveEndChart (q : Puncture) {β : ℝ × ℝ → ℝ} (hβ : Continuous β)
    {B : ℝ} (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ q.endCenter → |β z| ≤ B) :
    MemLp (fun ζ ↦ β (positiveEndChart q ζ)) ∞ StripSobolev.stripMeasure :=
  memLp_top_of_bound (hβ.comp (contDiff_positiveEndChart q 0).continuous
    |>.aestronglyMeasurable) B (ae_of_all _ fun ζ ↦ by
      simpa using hB _ (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ))

/-- The jet coefficient of the transfer along an end chart is bounded by `2πB + 2πB + 2B` if
`|β|`, `|w - c_q| √ρ |β|` and `|w - c_q| ‖dβ‖` are bounded by `B` away from the center `c_q` of the
end. -/
theorem norm_endTransferCoeff_le_of_bound (q : Puncture) {β : ℝ × ℝ → ℝ} {B : ℝ}
    (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      |β z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
        (√(cylindricalWeight z) * |β z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * ‖fderiv ℝ β z‖ ≤ B) (ζ : ℝ × ℝ) :
    ‖endTransferCoeff (V := V) q β ζ‖ ≤ 2 * π * B + 2 * π * B + 2 * B := by
  obtain ⟨h₁, h₂, h₃⟩ := hB _ (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ)
  refine (norm_endTransferCoeff_le q β ζ).trans ?_
  rw [positiveEndChartScale_apply]
  nlinarith [Real.pi_pos]

/-- The jet coefficient of the transfer along an end chart is essentially bounded, for a `C¹` cutoff
`β` vanishing near every point of the plane outside `S` other than the center `c_q` of the end, if
`|β|`, `|w - c_q| √ρ |β|` and `|w - c_q| ‖dβ‖` are bounded by `B` away from `c_q`. -/
theorem memLp_endTransferCoeff (q : Puncture) {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβS : ∀ z ∈ tsupport β, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      z ∈ thricePuncturedSphereReal)
    {B : ℝ} (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      |β z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
        (√(cylindricalWeight z) * |β z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * ‖fderiv ℝ β z‖ ≤ B) :
    MemLp (endTransferCoeff (V := V) q β) ∞ StripSobolev.stripMeasure :=
  memLp_top_of_bound (continuous_endTransferCoeff hβ hβS).aestronglyMeasurable _
    (ae_of_all _ (norm_endTransferCoeff_le_of_bound q hB))

/-- The **transfer of `L²` jets along an end chart**: a jet `(ξ, ∂s ξ, ∂t ξ)` on the strip is sent
by the jet coefficient of the transfer (`endTransferCoeff`) and then by the `L²` isometry
(`positiveEndChartLp`) to `S`. For a cutoff `β` satisfying the hypotheses of `endTransfer_mem_H1`,
it sends the jet of a test section `ξ` of the cylinder to the conformal jet of the transferred
section (`endTransfer_jetLp_ae_eq`), so it maps `W^{1,2}` of the cylinder into `W^{1,2}_0(S)`
(`endTransfer_mem_H1`). -/
def endTransfer (q : Puncture) (β : ℝ × ℝ → ℝ) :
    Lp (V × V × V) 2 StripSobolev.stripMeasure →L[ℝ]
      Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal) :=
  (positiveEndChartLp (W := V × V × V) q).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (jetOperator 2 StripSobolev.stripMeasure (endTransferCoeff q β))

theorem endTransfer_apply (q : Puncture) (β : ℝ × ℝ → ℝ)
    (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    endTransfer q β f =
      positiveEndChartLp q (jetOperator 2 StripSobolev.stripMeasure (endTransferCoeff q β) f) :=
  (rfl)

/-- The transfer of an `L²` jet along an end chart reads it in the band coordinates. -/
theorem coeFn_endTransfer (q : Puncture) {β : ℝ × ℝ → ℝ}
    (hN : MemLp (endTransferCoeff (V := V) q β) ∞ StripSobolev.stripMeasure)
    (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    endTransfer q β f =ᵐ[volume.restrict thricePuncturedSphereReal]
      fun z ↦ (positiveEndChartScale q (endBandCoord q z))⁻¹ •
        endTransferCoeff q β (endBandCoord q z) (f (endBandCoord q z)) := by
  filter_upwards [coeFn_positiveEndChartLp q (jetOperator 2 StripSobolev.stripMeasure
      (endTransferCoeff q β) f),
    (quasiMeasurePreserving_endBandCoord q).ae (coeFn_jetOperator hN f)] with z h₁ h₂
  rw [endTransfer_apply, h₁, h₂]

/-- **The transfer of the jet of a test section** is the conformal jet of the transferred
section. -/
theorem endTransfer_jetLp_ae_eq (q : Puncture) {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hN : MemLp (endTransferCoeff (V := V) q β) ∞ StripSobolev.stripMeasure)
    (ξ : CylinderSobolev.testSection V) :
    endTransfer q β (StripSobolev.jetLp 2 (CylinderSobolev.testSection V) ξ)
      =ᵐ[volume.restrict thricePuncturedSphereReal]
        ConformalSobolev.jet cylindricalWeight (endTransferSection q β ξ) := by
  obtain ⟨hξ2, hξp, -⟩ := CylinderSobolev.mem_testSection_iff.1 ξ.property
  filter_upwards [coeFn_endTransfer q hN _,
    (quasiMeasurePreserving_endBandCoord q).ae (StripSobolev.coeFn_jetLp 2 ξ),
    ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet] with z h₁ h₂ hz
  have hzc := ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q
  set ζ := endBandCoord q z
  have hφ : positiveEndChart q ζ = z := positiveEndChart_endBandCoord q hzc
  -- The jet of the transferred section only depends on the section near `z`.
  have hjet : ConformalSobolev.jet cylindricalWeight (endTransferSection q β ξ) z =
      ConformalSobolev.jet cylindricalWeight (fun z ↦ β z • (ξ : ℝ × ℝ → V) (positiveEndCoord q z))
        z := by
    have he := endTransferSection_eventuallyEq q β (ξ : ℝ × ℝ → V) hzc
    rw [ConformalSobolev.jet_apply, ConformalSobolev.jet_apply, he.eq_of_nhds, he.fderiv_eq]
  rw [h₁, h₂, hjet, ← hφ, jet_smul_comp_positiveEndCoord_positiveEndChart q
    (hξ2.of_le one_le_two) hξp ζ (hβ.differentiable one_ne_zero _)]

/-- **The transfer along an end chart maps `W^{1,2}` of the cylinder into `W^{1,2}_0(S)`.** For a
`C²` cutoff `β` vanishing near every point of the plane outside `S` other than the center `c_q` of
the end, with `|β|`, `|w - c_q| √ρ |β|` and `|w - c_q| ‖dβ‖` bounded away from `c_q`, the transfer
of an element of `W^{1,2}(ℝ × S¹, V)` lies in `W^{1,2}_0(S, V)` for the cylindrical weight. -/
theorem endTransfer_mem_H1 (q : Puncture) {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβS : ∀ z ∈ tsupport β, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      z ∈ thricePuncturedSphereReal)
    {B : ℝ} (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      |β z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
        (√(cylindricalWeight z) * |β z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * ‖fderiv ℝ β z‖ ≤ B)
    {f : Lp (V × V × V) 2 StripSobolev.stripMeasure} (hf : f ∈ CylinderSobolev.H1 V) :
    endTransfer q β f ∈ ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight := by
  have hN := memLp_endTransferCoeff (V := V) q (hβ.of_le one_le_two) hβS hB
  refine StripSobolev.jetClosure_subset_of_isClosed
    (s := endTransfer q β ⁻¹' (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight :
      Set (Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal))))
    (ConformalSobolev.isClosed_H1.preimage (endTransfer q β).continuous) ?_ hf
  rintro _ ⟨ξ, rfl⟩
  exact ConformalSobolev.jetSubmodule_le_H1 (ConformalSobolev.mem_jetSubmodule_iff.2
    ⟨_, endTransferSection_mem_testSection q hβ hβS ξ.property,
      endTransfer_jetLp_ae_eq q (hβ.of_le one_le_two) hN ξ⟩)

/-- **First-order operators read along an end chart.** A first-order operator on `S` with an
essentially bounded coefficient field `M` on conformal jets, applied to the transfer of an `L²` jet
`f` along the end chart of `q`, is the transfer, by the `L²` isometry, of the first-order operator
on the strip whose coefficient field at `ζ` is `M(φ'_q(ζ))` composed with the jet coefficient of the
transfer. -/
theorem jetOperator_endTransfer {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (q : Puncture) {β : ℝ × ℝ → ℝ}
    (hN : MemLp (endTransferCoeff (V := V) q β) ∞ StripSobolev.stripMeasure)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    jetOperator 2 (volume.restrict thricePuncturedSphereReal) M (endTransfer q β f) =
      positiveEndChartLp q (jetOperator 2 StripSobolev.stripMeasure
        (fun ζ ↦ (M (positiveEndChart q ζ)).comp (endTransferCoeff q β ζ)) f) := by
  have hMφ : MemLp (fun ζ ↦ (M (positiveEndChart q ζ)).comp (endTransferCoeff q β ζ)) ∞
      StripSobolev.stripMeasure :=
    (hM.comp_quasiMeasurePreserving_top (quasiMeasurePreserving_positiveEndChart q)).clm_comp ∞ hN
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator hM (endTransfer q β f), coeFn_endTransfer q hN f,
    coeFn_positiveEndChartLp q (jetOperator 2 StripSobolev.stripMeasure
      (fun ζ ↦ (M (positiveEndChart q ζ)).comp (endTransferCoeff q β ζ)) f),
    (quasiMeasurePreserving_endBandCoord q).ae (coeFn_jetOperator hMφ f),
    ae_restrict_mem isOpen_thricePuncturedSphereReal.measurableSet] with z h₁ h₂ h₃ h₄ hz
  rw [h₁, h₂, h₃, h₄, map_smul, ContinuousLinearMap.comp_apply,
    positiveEndChart_endBandCoord q (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)]

/-- **First-order operators read along an end chart.** The value of a first-order operator on `S`
with an essentially bounded coefficient field `M` on conformal jets, read along the positive end
chart of `q` (`(TauCeti.Floer.positiveEndChartLp q).symm`), is the first-order operator on the
strip with the coefficient field `M ∘ φ'_q` applied to the jet read along the chart. -/
theorem positiveEndChartLp_symm_jetOperator {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (q : Puncture) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    (f : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) :
    (positiveEndChartLp q).symm (jetOperator 2 (volume.restrict thricePuncturedSphereReal) M f) =
      jetOperator 2 StripSobolev.stripMeasure (fun ζ ↦ M (positiveEndChart q ζ))
        ((positiveEndChartLp q).symm f) := by
  have hMφ : MemLp (fun ζ ↦ M (positiveEndChart q ζ)) ∞ StripSobolev.stripMeasure :=
    hM.comp_quasiMeasurePreserving_top (quasiMeasurePreserving_positiveEndChart q)
  refine Lp.ext ?_
  filter_upwards [coeFn_positiveEndChartLp_symm q
      (jetOperator 2 (volume.restrict thricePuncturedSphereReal) M f),
    coeFn_jetOperator hMφ ((positiveEndChartLp q).symm f), coeFn_positiveEndChartLp_symm q f,
    (quasiMeasurePreserving_positiveEndChart q).ae (coeFn_jetOperator hM f)] with ζ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_smul]

end Transfer

/-! ### Cutoffs near the punctures -/

section EndCutoff

private theorem two_lt_exp_four_pi : 2 < exp (4 * π) := by
  nlinarith [Real.add_one_le_exp (4 * π), Real.two_le_pi]

/-- The constant term of the cutoff of the end `q`. -/
private def endA (q : Puncture) : ℝ := if q = inf then -1 else 2

/-- The coefficient of the squared distance to the center in the cutoff of the end `q` at the
height `T`. -/
private def endB (q : Puncture) (T : ℝ) : ℝ :=
  if q = inf then exp (-(4 * π * T)) / 4 else -(4 * exp (4 * π * T))

/-- The cutoff of the end `q` at the height `T`, the radial cutoff
`ψ(a + b |w - c_q|²)` around the center of the end read through `Complex.equivRealProdCLM`: it
vanishes below the height `T - 1` of the end and is one beyond the height `T + 1`. -/
def endCutoff (q : Puncture) (T : ℝ) (z : ℝ × ℝ) : ℝ :=
  smoothTransition (endA q + endB q T * ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2)

/-- The end cutoffs are smooth. -/
theorem contDiff_endCutoff (q : Puncture) (T : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (endCutoff q T) :=
  (smoothTransition.contDiff_add_mul_norm_sub_sq _ _ _).comp
    Complex.equivRealProdCLM.symm.contDiff

/-- The end cutoffs are nonnegative. -/
theorem endCutoff_nonneg (q : Puncture) (T : ℝ) (z : ℝ × ℝ) : 0 ≤ endCutoff q T z :=
  smoothTransition.nonneg _

/-- The end cutoffs are at most one. -/
theorem endCutoff_le_one (q : Puncture) (T : ℝ) (z : ℝ × ℝ) : endCutoff q T z ≤ 1 :=
  smoothTransition.le_one _

/-- The derivative of the end cutoff is that of the radial cutoff on `ℂ`, composed with
`Complex.equivRealProdCLM.symm`. -/
private theorem fderiv_endCutoff (q : Puncture) (T : ℝ) (z : ℝ × ℝ) :
    fderiv ℝ (endCutoff q T) z =
      (fderiv ℝ (fun w : ℂ ↦ smoothTransition (endA q + endB q T * ‖w - q.endCenter‖ ^ 2))
        (Complex.equivRealProdCLM.symm z)).comp
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :=
  ((smoothTransition.hasFDerivAt_add_mul_norm_sub_sq _ _ _ _).differentiableAt.hasFDerivAt.comp z
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt).fderiv

private theorem abs_endA_le (q : Puncture) : |endA q| ≤ 2 := by
  unfold endA
  split_ifs <;> norm_num

/-- Read in the positive end chart of an input end, the argument of the end cutoff is
`2 - exp (4π (T - s))`. -/
private theorem endArg_positiveEndChart_of_ne_inf {q : Puncture} (hq : q ≠ inf) (T : ℝ)
    (ζ : ℝ × ℝ) :
    endA q + endB q T *
        ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ ^ 2 =
      2 - exp (4 * π * (T - ζ.1)) := by
  have hexp : exp (4 * π * T) * exp (-(2 * π * ζ.1)) ^ 2 = exp (4 * π * (T - ζ.1)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter]
  cases q
  · simp only [endA, endB, reduceCtorEq, ite_false, endSign_zero, endScale_zero, one_mul]
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linear_combination (-1 : ℝ) * hexp
  · simp only [endA, endB, reduceCtorEq, ite_false, endSign_one, endScale_one, one_mul]
    rw [show ‖-(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linear_combination (-1 : ℝ) * hexp
  · exact absurd rfl hq

/-- Read in the positive end chart of the output end, the argument of the end cutoff is
`exp (4π (s - T)) - 1`. -/
private theorem endArg_positiveEndChart_inf (T : ℝ) (ζ : ℝ × ℝ) :
    endA inf + endB inf T *
        ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) - inf.endCenter‖ ^ 2 =
      exp (4 * π * (ζ.1 - T)) - 1 := by
  have hexp : exp (-(4 * π * T)) * exp (-(2 * π * (-1 * ζ.1))) ^ 2 =
      exp (4 * π * (ζ.1 - T)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter]
  simp only [endA, endB, ite_true, endSign_inf, endScale_inf]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  linear_combination hexp

/-- Below the height `T - 1` of the end, the argument of the end cutoff is negative. -/
private theorem endArg_positiveEndChart_neg (q : Puncture) {T : ℝ} {ζ : ℝ × ℝ}
    (h : ζ.1 ≤ T - 1) :
    endA q + endB q T *
      ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ ^ 2 < 0 := by
  have h4 := two_lt_exp_four_pi
  by_cases hq : q = inf
  · subst hq
    rw [endArg_positiveEndChart_inf]
    have : exp (4 * π * (ζ.1 - T)) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    linarith
  · rw [endArg_positiveEndChart_of_ne_inf hq]
    have : exp (4 * π) ≤ exp (4 * π * (T - ζ.1)) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    linarith

/-- Beyond the height `T + 1` of the end, the argument of the end cutoff is at least one. -/
private theorem one_le_endArg_positiveEndChart (q : Puncture) {T : ℝ} {ζ : ℝ × ℝ}
    (h : T + 1 ≤ ζ.1) :
    1 ≤ endA q + endB q T *
      ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ ^ 2 := by
  have h4 := two_lt_exp_four_pi
  by_cases hq : q = inf
  · subst hq
    rw [endArg_positiveEndChart_inf]
    have : exp (4 * π) ≤ exp (4 * π * (ζ.1 - T)) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    linarith
  · rw [endArg_positiveEndChart_of_ne_inf hq]
    have : exp (4 * π * (T - ζ.1)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    linarith

/-- The end cutoff of `q` at the height `T` vanishes below the height `T - 1` of the end. -/
theorem endCutoff_positiveEndChart_eq_zero (q : Puncture) {T : ℝ} {ζ : ℝ × ℝ}
    (h : ζ.1 ≤ T - 1) : endCutoff q T (positiveEndChart q ζ) = 0 :=
  smoothTransition.zero_of_nonpos (endArg_positiveEndChart_neg q h).le

/-- The end cutoff of `q` at the height `T` is one beyond the height `T + 1` of the end. -/
theorem endCutoff_positiveEndChart_eq_one (q : Puncture) {T : ℝ} {ζ : ℝ × ℝ}
    (h : T + 1 ≤ ζ.1) : endCutoff q T (positiveEndChart q ζ) = 1 :=
  smoothTransition.one_of_one_le (one_le_endArg_positiveEndChart q h)

/-- The derivative of the end cutoff of `q` at the height `T` vanishes below the height `T - 1` and
beyond the height `T + 1` of the end. -/
theorem fderiv_endCutoff_positiveEndChart_eq_zero (q : Puncture) {T : ℝ} {ζ : ℝ × ℝ}
    (h : ζ.1 ≤ T - 1 ∨ T + 1 ≤ ζ.1) : fderiv ℝ (endCutoff q T) (positiveEndChart q ζ) = 0 :=
  by rw [fderiv_endCutoff, smoothTransition.fderiv_add_mul_norm_sub_sq_eq_zero
    (h.imp (fun h ↦ (endArg_positiveEndChart_neg q h).le) (one_le_endArg_positiveEndChart q)),
    ContinuousLinearMap.zero_comp]

/-- The end cutoff of `q` at the height `T` lives beyond the height `T - 1` of the end. -/
private theorem sub_one_lt_fst_positiveEndCoord_of_mem_tsupport (q : Puncture) {T : ℝ}
    {z : ℝ × ℝ} (hz : z ∈ tsupport (endCutoff q T))
    (hc : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    T - 1 < (positiveEndCoord q z).1 := by
  have h := smoothTransition.tsupport_add_mul_norm_sub_sq_subset _ _ _
    (tsupport_comp_subset_preimage _ Complex.equivRealProdCLM.symm.continuous hz)
  rw [mem_ofPred_eq, ← positiveEndChart_positiveEndCoord q hc] at h
  by_contra hs
  exact (endArg_positiveEndChart_neg q (not_lt.1 hs)).not_ge h

/-- For `T ≥ 1`, the end cutoff is supported in `S` away from the center of its end. -/
theorem mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff (q : Puncture) {T : ℝ}
    (hT : 1 ≤ T) {z : ℝ × ℝ} (hz : z ∈ tsupport (endCutoff q T))
    (hc : Complex.equivRealProdCLM.symm z ≠ q.endCenter) : z ∈ thricePuncturedSphereReal := by
  rw [← positiveEndChart_positiveEndCoord q hc]
  exact positiveEndChart_mem_thricePuncturedSphereReal
    (by linarith [sub_one_lt_fst_positiveEndCoord_of_mem_tsupport q hz hc])

/-- The bounds on the end cutoffs required by the transfer along the end chart, uniformly in the
height `T ≥ 1`, with an explicit constant. -/
private theorem endCutoff_bound {L : ℝ} (hL : ∀ x, ‖deriv smoothTransition x‖ ≤ L) (q : Puncture)
    {T : ℝ} (hT : 1 ≤ T) {z : ℝ × ℝ} (hc : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    |endCutoff q T z| ≤ 3 + L * (2 * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ * 3) ∧
      ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
          (√(cylindricalWeight z) * |endCutoff q T z|) ≤
        3 + L * (2 * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ * 3) ∧
      ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * ‖fderiv ℝ (endCutoff q T) z‖ ≤
        3 + L * (2 * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ * 3) := by
  set Φ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hLΦ : 0 ≤ L * (2 * ‖Φ‖ * 3) := by positivity
  have h1 := smoothTransition.abs_le_one
    (endA q + endB q T * ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2)
  refine ⟨by unfold endCutoff; linarith, ?_, ?_⟩
  · by_cases h0 : endCutoff q T z = 0
    · rw [h0, abs_zero, mul_zero, mul_zero]
      positivity
    -- On its support the cutoff lives on the part `s ≥ 0` of the end, where `|w - c_q|² ρ ≤ 5`.
    have hzt : z ∈ tsupport (endCutoff q T) := subset_tsupport _ h0
    have hs := sub_one_lt_fst_positiveEndCoord_of_mem_tsupport q hzt hc
    have hρ := norm_sub_endCenter_sq_mul_cylindricalWeight_le q
      (mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff q hT hzt hc) (by linarith)
    have hsq : ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * √(cylindricalWeight z) ≤ 3 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    calc ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
          (√(cylindricalWeight z) * |endCutoff q T z|)
        = ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * √(cylindricalWeight z) *
            |endCutoff q T z| := by ring
      _ ≤ 3 * 1 := mul_le_mul hsq (by unfold endCutoff; exact h1) (abs_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  · have hw := smoothTransition.norm_sub_mul_norm_fderiv_add_mul_norm_sub_sq_le hL q.endCenter
      (endA q) (endB q T) (Φ z)
    have := abs_endA_le q
    have : 2 * L * (1 + |endA q|) * ‖Φ‖ ≤ L * (2 * ‖Φ‖ * 3) := by
      nlinarith [norm_nonneg Φ, mul_nonneg hL0 (norm_nonneg Φ)]
    rw [fderiv_endCutoff]
    calc ‖Φ z - q.endCenter‖ * ‖(fderiv ℝ (fun w : ℂ ↦
            smoothTransition (endA q + endB q T * ‖w - q.endCenter‖ ^ 2)) (Φ z)).comp Φ‖
        ≤ ‖Φ z - q.endCenter‖ * (‖fderiv ℝ (fun w : ℂ ↦
            smoothTransition (endA q + endB q T * ‖w - q.endCenter‖ ^ 2)) (Φ z)‖ * ‖Φ‖) := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * L * (1 + |endA q|) * ‖Φ‖ := by
          rw [← mul_assoc]
          gcongr
      _ ≤ _ := by linarith

/-- Outside the truncation `S_{T+1}`, one end cutoff at the height `T ≥ 1` is one and the others
vanish, so the end cutoffs sum to one. -/
theorem sum_endCutoff_eq_one {T : ℝ} (hT : 1 ≤ T) {z : ℝ × ℝ}
    (hz : z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation (T + 1)) :
    ∑ q, endCutoff q T z = 1 := by
  set w := Complex.equivRealProdCLM.symm z
  set X := exp (-(4 * π * T))
  set E := exp (4 * π * T)
  have hE : 2 ≤ E := two_lt_exp_four_pi.le.trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))
  have hXE : X * E = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hX : 0 < X := Real.exp_pos _
  have hX2 : X ≤ 1 / 2 := by nlinarith
  have hw₀ := norm_nonneg w
  have hw₁ := norm_nonneg (w - 1)
  have ht₁ : ‖w‖ - 1 ≤ ‖w - 1‖ := by simpa using norm_sub_norm_le w 1
  have ht₂ : 1 - ‖w‖ ≤ ‖w - 1‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le (1 : ℂ) w
  -- The squared radii of the truncation `S_{T+1}`, against `exp (∓4πT)`.
  have ha : exp (-(2 * π * (T + 1))) ^ 2 ≤ X := by
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by push_cast; nlinarith [Real.pi_pos])
  have hb : 2 * E ≤ exp (2 * π * (T + 1)) ^ 2 := by
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (2 * π * (T + 1)) = 4 * π * T + 4 * π by
      push_cast; ring, Real.exp_add]
    nlinarith [Real.exp_pos (4 * π * T), two_lt_exp_four_pi]
  have ha₀ := Real.exp_pos (-(2 * π * (T + 1)))
  have hb₀ := Real.exp_pos (2 * π * (T + 1))
  rw [Puncture.sum_univ]
  simp only [endCutoff, endA, endB, reduceCtorEq, ite_false, ite_true, endCenter_zero,
    endCenter_one, endCenter_inf, sub_zero]
  rw [mem_preimage, truncation_eq] at hz
  simp only [mem_inter_iff, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, not_and_or,
    not_le] at hz
  rcases hz with (h | h) | h
  · -- Near `0`: the cutoff of the end at `0` is one.
    have h : ‖w‖ ^ 2 < X / 4 := by nlinarith
    have hw : ‖w‖ < 1 / 2 := by nlinarith
    rw [smoothTransition.one_of_one_le (by nlinarith),
      smoothTransition.zero_of_nonpos (by nlinarith),
      smoothTransition.zero_of_nonpos (by nlinarith)]
    norm_num
  · -- Near `1`: the cutoff of the end at `1` is one.
    have h : ‖w - 1‖ ^ 2 < X / 4 := by nlinarith
    have hw : ‖w - 1‖ < 1 / 2 := by nlinarith
    rw [smoothTransition.zero_of_nonpos (by nlinarith),
      smoothTransition.one_of_one_le (by nlinarith),
      smoothTransition.zero_of_nonpos (by nlinarith)]
    norm_num
  · -- Far out: the cutoff of the end at `∞` is one.
    have h : 8 * E < ‖w‖ ^ 2 := by nlinarith
    have hw : 3 < ‖w‖ := by nlinarith
    rw [smoothTransition.zero_of_nonpos (by nlinarith),
      smoothTransition.zero_of_nonpos (by nlinarith),
      smoothTransition.one_of_one_le (by nlinarith)]
    norm_num

end EndCutoff

/-! ### The transfer with an end cutoff -/

section EndCutoffTransfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Bounds on the end cutoffs.** One positive bound for the end cutoffs at every height
`T ≥ 1`, in the form required by the transfer along the end chart (`endTransfer_mem_H1`). -/
theorem exists_endCutoff_bound (q : Puncture) :
    ∃ B : ℝ, 0 < B ∧ ∀ T, 1 ≤ T → ∀ z, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      |endCutoff q T z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
        (√(cylindricalWeight z) * |endCutoff q T z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * ‖fderiv ℝ (endCutoff q T) z‖ ≤ B := by
  obtain ⟨L, hL⟩ := smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  exact ⟨_, by positivity, fun _ hT _ hc ↦ endCutoff_bound hL q hT hc⟩

/-- The jet coefficients of the transfers along an end chart with the end cutoffs at the heights
`T ≥ 1` are bounded, uniformly in `T`. -/
theorem exists_forall_norm_endTransferCoeff_endCutoff_le (q : Puncture) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ T, 1 ≤ T → ∀ ζ, ‖endTransferCoeff (V := V) q (endCutoff q T) ζ‖ ≤ τ := by
  obtain ⟨B, hB0, hB⟩ := exists_endCutoff_bound q
  exact ⟨_, by positivity, fun T hT ↦ norm_endTransferCoeff_le_of_bound q (hB T hT)⟩

/-- Beyond the height `T + 1` of the positive end chart, where the end cutoff at the height `T` is
`1` to first order, the transfer with it has the jet coefficient of the transfer with the cutoff
`1`. -/
theorem endTransferCoeff_endCutoff_of_add_one_le {q : Puncture} {T : ℝ} {ζ : ℝ × ℝ}
    (hζ : T + 1 ≤ ζ.1) :
    endTransferCoeff (V := V) q (endCutoff q T) ζ = endTransferCoeff q (fun _ ↦ 1) ζ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [endTransferCoeff_apply_eq_smul_add, endCutoff_positiveEndChart_eq_one q hζ,
    fderiv_endCutoff_positiveEndChart_eq_zero q (Or.inr hζ)]
  simp

/-- The jet coefficient of the transfer with the end cutoff at a height `T ≥ 1` is essentially
bounded. -/
theorem memLp_endTransferCoeff_endCutoff (q : Puncture) {T : ℝ} (hT : 1 ≤ T) :
    MemLp (endTransferCoeff (V := V) q (endCutoff q T)) ∞ StripSobolev.stripMeasure :=
  memLp_endTransferCoeff q (contDiff_endCutoff q T)
    (fun _ hz hc ↦ mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff q hT hz hc)
    ((exists_endCutoff_bound q).choose_spec.2 T hT)

/-- **The far-end transfer.** The transfer along the end chart of `q` with the end cutoff at the
height `1`, which vanishes below the height `0` of the end chart and is `1` beyond the height `2`,
as a bounded operator from `W^{1,2}` of the cylinder to `W^{1,2}_0(S)` (`endTransfer_mem_H1`). -/
def farEndTransfer (q : Puncture) :
    CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight :=
  ((endTransfer q (endCutoff q 1)).comp (CylinderSobolev.H1 V).subtypeL).codRestrict _
    fun x ↦ endTransfer_mem_H1 q (contDiff_endCutoff q 1)
      (fun _ hz hc ↦ mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff q le_rfl hz hc)
      ((exists_endCutoff_bound q).choose_spec.2 1 le_rfl) x.property

/-- As an `L²` jet, the far-end transfer is the transfer with the end cutoff at the height `1`. -/
@[simp]
theorem coe_farEndTransfer (q : Puncture) (x : CylinderSobolev.H1 V) :
    (farEndTransfer q x : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) =
      endTransfer q (endCutoff q 1) (x : Lp (V × V × V) 2 StripSobolev.stripMeasure) :=
  (rfl)

/-- The far-end transfer is bounded by any bound of the jet coefficient of the transfer. -/
theorem norm_farEndTransfer_apply_le {q : Puncture} {τ : ℝ}
    (hτ : ∀ ζ, ‖endTransferCoeff (V := V) q (endCutoff q 1) ζ‖ ≤ τ) (x : CylinderSobolev.H1 V) :
    ‖farEndTransfer q x‖ ≤ τ * ‖x‖ := by
  rw [← Submodule.norm_coe (farEndTransfer q x), ← Submodule.norm_coe x, coe_farEndTransfer,
    endTransfer_apply, LinearIsometryEquiv.norm_map]
  exact norm_jetOperator_apply_le (memLp_endTransferCoeff_endCutoff q le_rfl) (ae_of_all _ hτ) _

/-- Cutting the far-end transfer of a cylinder section off to the part of the end `q` beyond the
height `a` is transferring the part beyond `a` of its image under the jet coefficient of the
transfer. -/
theorem indicatorMultiplication_farEndTransfer (q : Puncture) (a : ℝ)
    (y : CylinderSobolev.H1 V) :
    Lp.indicatorMultiplication ℝ 2 (measurableSet_le_positiveEndCoord q a)
        (farEndTransfer q y : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) =
      positiveEndChartLp q (Lp.indicatorMultiplication ℝ 2
        (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | a ≤ z.1})
        (jetOperator 2 StripSobolev.stripMeasure (endTransferCoeff q (endCutoff q 1))
          (y : Lp (V × V × V) 2 StripSobolev.stripMeasure))) := by
  rw [positiveEndChartLp_indicatorMultiplication, coe_farEndTransfer, endTransfer_apply]

end EndCutoffTransfer

end TauCeti.Floer
