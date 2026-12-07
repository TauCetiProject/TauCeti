/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.AreaMeasure
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Transfer of `W^{1,p}` between the cylinder and a planar domain along a conformal band chart

Let `Φ` be a conformal band chart of a domain `U ⊆ ℝ × ℝ` (`TauCeti.ConformalBandChart`), with
chart `φ`, band coordinates `ψ` and conformal scale `r`, and let `ρ` be a conformal weight on `U`
(`TauCeti.ConformalSobolev.IsWeight`). The nonlinear Floer operator on a surface with cylindrical
ends lives on `W^{1,p}`, `p > 2`, of the metric `ρ (ds² + dt²)`
(`TauCeti.ConformalSobolev.W1p`), normed by the `Lᵖ` norm of the orthonormal jet
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` for the area measure `ρ ds dt`. This file is the `W^{1,p}`
counterpart of the `W^{1,2}` transfer of `TauCeti.Analysis.Sobolev.Conformal.BandChart`, which uses
Lebesgue measure on `U` and the conformal invariance of the `L²` norm of a one-form; for `p ≠ 2`
that invariance fails and the conformal factor `c = r √ρ` of the metric read in the chart enters
with the power `2 / p`.

* **The `Lᵖ` isometry.** Along the chart, the area measure `ρ ds dt` is `c² ds dt`, for
  `c² = ρ(φ) r²` (`TauCeti.ConformalBandChart.lintegral_areaMeasure_eq`). So with the **area scale**
  `a = c ^ (2 / p)` (`TauCeti.ConformalBandChart.areaScale`), whose `p`-th power is `c²`
  (`TauCeti.ConformalBandChart.areaScale_rpow`), `h ↦ (h / a) ∘ ψ` is a linear isometric
  equivalence `TauCeti.ConformalBandChart.areaLpEquiv` from `Lᵖ` of the strip `ℝ × [0, 1]` onto
  `Lᵖ(U, ρ ds dt)` for `1 ≤ p < ∞`, with inverse `g ↦ a · (g ∘ φ)`.
* **The jet coefficient.** The orthonormal jet of the transferred section `β · (ξ ∘ ψ)`
  (`TauCeti.ConformalBandChart.transferSection`) at `φ(ζ)` is `1 / c` times the image of the jet
  `(ξ, ∂s ξ, ∂t ξ)` of `ξ` at `ζ` under the jet coefficient of the transfer
  `TauCeti.ConformalBandChart.transferCoeff`. Splitting `1 / c = c ^ (2 / p - 1) / a`, the factor
  `1 / a` is absorbed by the isometry, and the **`W^{1,p}` jet coefficient**
  `c ^ (2 / p - 1) · transferCoeff` (`TauCeti.ConformalBandChart.areaTransferCoeff`) is what the
  transfer applies on the strip
  (`TauCeti.ConformalBandChart.orthonormalJet_transferSection_chart`). For `p = 2` it is the jet
  coefficient of the `W^{1,2}` transfer (`TauCeti.ConformalBandChart.areaTransferCoeff_two`), and
  it is bounded in terms of `c`, `β` and `r dβ`
  (`TauCeti.ConformalBandChart.norm_areaTransferCoeff_le`). For `p ≥ 2` the power of `c` is
  nonpositive, so where `c ≥ m > 0` the `W^{1,p}` jet coefficient is at most `m ^ (2 / p - 1)`
  times the jet coefficient of the `W^{1,2}` transfer
  (`TauCeti.ConformalBandChart.norm_areaTransferCoeff_le_mul_norm_transferCoeff`), and it is
  essentially bounded when that one is
  (`TauCeti.ConformalBandChart.memLp_areaTransferCoeff_of_le`). On the end charts of the pair of
  pants `c ≥ 2π`.
* **Transfer of `W^{1,p}`.** For an essentially bounded `W^{1,p}` jet coefficient, the first-order
  operator of that coefficient followed by the isometry,
  `TauCeti.ConformalBandChart.areaTransfer`, sends the jet of every test section of the cylinder to
  the orthonormal jet of its transfer (`TauCeti.ConformalBandChart.areaTransfer_jetLp_ae_eq`), so it
  maps `W^{1,p}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.W1p`) into `W^{1,p}_0(U, V)`
  (`TauCeti.ConformalBandChart.areaTransfer_mem_W1p`), as the bounded operator
  `TauCeti.ConformalBandChart.transferW1p`.
* **Operators along the transfer.** A first-order operator on `U` with an essentially bounded
  coefficient field `M` on orthonormal jets, such as the `W^{1,p}` realization
  `TauCeti.SymplecticForm.floerConformalW1pOperator` of the linearized Floer operator, applied
  after the transfer, is the isometry applied after the first-order operator on the strip with
  coefficient field `ζ ↦ M(φ(ζ)) ∘ areaTransferCoeff ζ`
  (`TauCeti.ConformalBandChart.jetOperator_areaTransfer`); conversely, read back along the chart it
  is the operator of `M ∘ φ` (`TauCeti.ConformalBandChart.areaLpEquiv_symm_jetOperator`).

These are the changes of variables that splice inverses of cylinder operators into operators on
`W^{1,p}_0` of a surface with cylindrical ends, as for the parametrices and the uniformly bounded
right inverses of linear gluing, in the Sobolev setting of the Newton iteration
(`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`).

## Main definitions

* `TauCeti.ConformalBandChart.areaScale`: the area scale `(r √ρ) ^ (2 / p)` of the chart.
* `TauCeti.ConformalBandChart.areaLpEquiv`: the `Lᵖ` isometry between the strip and `U` with its
  area measure.
* `TauCeti.ConformalBandChart.areaTransferCoeff`: the `W^{1,p}` jet coefficient of the transfer.
* `TauCeti.ConformalBandChart.areaTransfer`: the transfer of `Lᵖ` jets along the chart.
* `TauCeti.ConformalBandChart.transferW1p`: the transfer as an operator from `W^{1,p}` of the
  cylinder to `W^{1,p}_0(U)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory TauCeti.ConformalSobolev
open scoped ENNReal Topology

namespace TauCeti

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U) {ρ : ℝ × ℝ → ℝ}

/-! ### The area measure read along the chart -/

section Area

/-- Read along the chart, almost every point of the strip lands where the weight is positive. -/
theorem ae_pos_comp_chart (hρ : IsWeight U ρ) :
    ∀ᵐ ζ ∂StripSobolev.stripMeasure, 0 < ρ (Φ.chart ζ) :=
  Φ.quasiMeasurePreserving_chart.ae ((ae_restrict_mem hρ.isOpen.measurableSet).mono hρ.pos)

/-- The chart is quasi-measure-preserving from the strip to `U` with its area measure. -/
theorem quasiMeasurePreserving_chart_areaMeasure (hρ : IsWeight U ρ) :
    QuasiMeasurePreserving Φ.chart StripSobolev.stripMeasure (areaMeasure U ρ) :=
  Φ.quasiMeasurePreserving_chart.mono_right hρ.volume_restrict_absolutelyContinuous

/-- The band coordinates are quasi-measure-preserving from `U` with its area measure to the
strip. -/
theorem quasiMeasurePreserving_bandCoord_areaMeasure :
    QuasiMeasurePreserving Φ.bandCoord (areaMeasure U ρ) StripSobolev.stripMeasure :=
  Φ.quasiMeasurePreserving_bandCoord.mono_left areaMeasure_absolutelyContinuous

/-- Almost every point of `U` is not the center, for the area measure. -/
theorem ae_ne_center_areaMeasure : ∀ᵐ z ∂areaMeasure U ρ, z ≠ Φ.center :=
  areaMeasure_absolutelyContinuous.ae_le Φ.ae_ne_center

/-- The conformal factor `r √ρ` of the metric `ρ (ds² + dt²)` read in the chart is almost
everywhere measurable on the strip. -/
theorem aemeasurable_scale_mul_sqrt_comp_chart (hρ : IsWeight U ρ) :
    AEMeasurable (fun ζ ↦ Φ.scale ζ * √(ρ (Φ.chart ζ))) StripSobolev.stripMeasure :=
  Φ.continuous_scale.measurable.aemeasurable.mul (Real.continuous_sqrt.measurable.comp_aemeasurable
    ((hρ.continuousOn.aemeasurable hρ.isOpen.measurableSet).comp_quasiMeasurePreserving
      Φ.quasiMeasurePreserving_chart))

end Area

/-! ### The `Lᵖ` isometry between the strip and the domain with its area measure -/

section Lp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞}

/-- The **area scale** of a conformal band chart for the exponent `p`: at a point `ζ` of the
cylinder, the conformal factor `r √ρ` of the metric `ρ (ds² + dt²)` read in the chart, raised to
the power `2 / p`. Its `p`-th power `ρ(φ(ζ)) r²` is the density of the area measure `ρ ds dt` read
in the chart (`ConformalBandChart.areaScale_rpow`), so dividing by it carries `Lᵖ` of the strip
isometrically to `Lᵖ(U, ρ ds dt)` (`ConformalBandChart.areaLpEquiv`). -/
def areaScale (p : ℝ≥0∞) (ρ : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) : ℝ :=
  (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal)

theorem areaScale_def (ζ : ℝ × ℝ) :
    Φ.areaScale p ρ ζ = (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal) :=
  (rfl)

/-- The area scale is nonnegative. -/
theorem areaScale_nonneg (ζ : ℝ × ℝ) : 0 ≤ Φ.areaScale p ρ ζ :=
  Real.rpow_nonneg (mul_nonneg (Φ.scale_pos ζ).le (Real.sqrt_nonneg _)) _

/-- The area scale is positive where the weight read in the chart is. -/
theorem areaScale_pos {ζ : ℝ × ℝ} (hζ : 0 < ρ (Φ.chart ζ)) : 0 < Φ.areaScale p ρ ζ :=
  Real.rpow_pos_of_pos (mul_pos (Φ.scale_pos ζ) (Real.sqrt_pos.2 hζ)) _

/-- The `p`-th power of the area scale is the density `ρ(φ(ζ)) r²` of the area measure read in the
chart. -/
theorem areaScale_rpow (hp₀ : p ≠ 0) (hp : p ≠ ∞) {ζ : ℝ × ℝ} (hζ : 0 ≤ ρ (Φ.chart ζ)) :
    Φ.areaScale p ρ ζ ^ p.toReal = ρ (Φ.chart ζ) * Φ.scale ζ ^ 2 := by
  rw [areaScale_def, ← Real.rpow_mul (mul_nonneg (Φ.scale_pos ζ).le (Real.sqrt_nonneg _)),
    div_mul_cancel₀ _ (ENNReal.toReal_ne_zero.2 ⟨hp₀, hp⟩), Real.rpow_two, mul_pow,
    Real.sq_sqrt hζ, mul_comm]

/-- The area scale is almost everywhere measurable on the strip. -/
theorem aemeasurable_areaScale (hρ : IsWeight U ρ) :
    AEMeasurable (Φ.areaScale p ρ) StripSobolev.stripMeasure :=
  (Φ.aemeasurable_scale_mul_sqrt_comp_chart hρ).pow_const _

/-- The `p`-th power of the extended norm of a multiple of a value by the area scale is the
density of the area measure read in the chart times the `p`-th power of the extended norm of the
value. -/
private theorem eNorm_areaScale_smul_rpow (hp₀ : p ≠ 0) (hp : p ≠ ∞) {ζ : ℝ × ℝ}
    (hζ : 0 < ρ (Φ.chart ζ)) (w : W) :
    ‖Φ.areaScale p ρ ζ • w‖ₑ ^ p.toReal =
      ENNReal.ofReal (ρ (Φ.chart ζ) * Φ.scale ζ ^ 2) * ‖w‖ₑ ^ p.toReal := by
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
    Real.eNorm_eq_ofReal (Φ.areaScale_nonneg ζ),
    ENNReal.ofReal_rpow_of_nonneg (Φ.areaScale_nonneg ζ) ENNReal.toReal_nonneg,
    Φ.areaScale_rpow hp₀ hp hζ.le]

/-- Reading a function on `U` in the chart and multiplying by the area scale carries its `Lᵖ` norm
for the area measure to its `Lᵖ` norm on the strip. -/
theorem eLpNorm_areaScale_smul_comp_chart (hρ : IsWeight U ρ) (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    {g : ℝ × ℝ → W} (hg : AEStronglyMeasurable g (areaMeasure U ρ)) :
    eLpNorm (fun ζ ↦ Φ.areaScale p ρ ζ • g (Φ.chart ζ)) p StripSobolev.stripMeasure =
      eLpNorm g p (areaMeasure U ρ) := by
  have hm : AEStronglyMeasurable (fun ζ ↦ Φ.areaScale p ρ ζ • g (Φ.chart ζ))
      StripSobolev.stripMeasure :=
    (Φ.aemeasurable_areaScale hρ).aestronglyMeasurable.smul
      (hg.comp_quasiMeasurePreserving (Φ.quasiMeasurePreserving_chart_areaMeasure hρ))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hg,
    Φ.lintegral_areaMeasure_eq (hρ.continuousOn.aemeasurable hρ.isOpen.measurableSet)]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [Φ.ae_pos_comp_chart hρ] with ζ hζ
  rw [Φ.eNorm_areaScale_smul_rpow hp₀ hp hζ]

/-- Reading a function on the strip in the band coordinates and dividing by the area scale carries
its `Lᵖ` norm on the strip to its `Lᵖ` norm for the area measure on `U`. -/
theorem eLpNorm_inv_areaScale_smul_comp_bandCoord (hρ : IsWeight U ρ) (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    {h : ℝ × ℝ → W} (hh : AEStronglyMeasurable h StripSobolev.stripMeasure) :
    eLpNorm (fun z ↦ (Φ.areaScale p ρ (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z)) p
        (areaMeasure U ρ) =
      eLpNorm h p StripSobolev.stripMeasure := by
  have hm : AEStronglyMeasurable (fun z ↦ (Φ.areaScale p ρ (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z))
      (areaMeasure U ρ) :=
    ((Φ.aemeasurable_areaScale hρ).comp_quasiMeasurePreserving
      Φ.quasiMeasurePreserving_bandCoord_areaMeasure).inv.aestronglyMeasurable.smul
      (hh.comp_quasiMeasurePreserving Φ.quasiMeasurePreserving_bandCoord_areaMeasure)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hh,
    Φ.lintegral_areaMeasure_eq (hρ.continuousOn.aemeasurable hρ.isOpen.measurableSet)]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [Φ.ae_pos_comp_chart hρ, StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico ▸
    ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ico)] with ζ hζ hζI
  have ha := Φ.areaScale_pos (p := p) hζ
  rw [Φ.bandCoord_chart hζI.2, ← Φ.eNorm_areaScale_smul_rpow hp₀ hp hζ, smul_inv_smul₀ ha.ne']

/-- Reading an `Lᵖ` function on `U` with its area measure in the chart and multiplying by the area
scale gives an `Lᵖ` function on the strip. -/
theorem memLp_areaScale_smul_comp_chart (hρ : IsWeight U ρ) (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    {g : ℝ × ℝ → W} (hg : MemLp g p (areaMeasure U ρ)) :
    MemLp (fun ζ ↦ Φ.areaScale p ρ ζ • g (Φ.chart ζ)) p StripSobolev.stripMeasure := by
  rw [memLp_iff, Φ.eLpNorm_areaScale_smul_comp_chart hρ hp₀ hp hg.aestronglyMeasurable]
  exact hg

/-- Reading an `Lᵖ` function on the strip in the band coordinates and dividing by the area scale
gives an `Lᵖ` function on `U` with its area measure. -/
theorem memLp_inv_areaScale_smul_comp_bandCoord (hρ : IsWeight U ρ) (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    {h : ℝ × ℝ → W} (hh : MemLp h p StripSobolev.stripMeasure) :
    MemLp (fun z ↦ (Φ.areaScale p ρ (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z)) p
      (areaMeasure U ρ) := by
  rw [memLp_iff, Φ.eLpNorm_inv_areaScale_smul_comp_bandCoord hρ hp₀ hp hh.aestronglyMeasurable]
  exact hh

variable [Fact (1 ≤ p)]

/-- Reading an `Lᵖ` function on `U` with its area measure in the chart, multiplied by the area
scale, as a linear isometry into `Lᵖ` of the strip. Its inverse is
`ConformalBandChart.areaLpEquiv`. -/
private def areaPullLp (hρ : IsWeight U ρ) (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    Lp W p (areaMeasure U ρ) →ₗᵢ[ℝ] Lp W p StripSobolev.stripMeasure where
  toFun g := (Φ.memLp_areaScale_smul_comp_chart hρ hp₀ hp (Lp.memLp g)).toLp _
  map_add' g h := by
    have hq := Φ.quasiMeasurePreserving_chart_areaMeasure hρ
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp
        (Φ.memLp_areaScale_smul_comp_chart hρ hp₀ hp (Lp.memLp (g + h))),
      Lp.coeFn_add
        ((Φ.memLp_areaScale_smul_comp_chart hρ hp₀ hp (Lp.memLp g)).toLp _)
        ((Φ.memLp_areaScale_smul_comp_chart hρ hp₀ hp (Lp.memLp h)).toLp _),
      MemLp.coeFn_toLp (Φ.memLp_areaScale_smul_comp_chart hρ hp₀ hp (Lp.memLp g)),
      MemLp.coeFn_toLp (Φ.memLp_areaScale_smul_comp_chart hρ hp₀ hp (Lp.memLp h)),
      hq.ae (Lp.coeFn_add g h)] with ζ h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅, Pi.add_apply, smul_add]
  map_smul' c g := by
    have hq := Φ.quasiMeasurePreserving_chart_areaMeasure hρ
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp
        (Φ.memLp_areaScale_smul_comp_chart hρ hp₀ hp (Lp.memLp (c • g))),
      Lp.coeFn_smul c
        ((Φ.memLp_areaScale_smul_comp_chart hρ hp₀ hp (Lp.memLp g)).toLp _),
      MemLp.coeFn_toLp (Φ.memLp_areaScale_smul_comp_chart hρ hp₀ hp (Lp.memLp g)),
      hq.ae (Lp.coeFn_smul c g)] with ζ h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₂, h₁, Pi.smul_apply, h₃, h₄, Pi.smul_apply, smul_comm]
  norm_map' g := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
      Φ.eLpNorm_areaScale_smul_comp_chart hρ hp₀ hp (Lp.aestronglyMeasurable g),
      Lp.norm_def]

private theorem coeFn_areaPullLp (hρ : IsWeight U ρ) (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (g : Lp W p (areaMeasure U ρ)) :
    Φ.areaPullLp hρ hp₀ hp g =ᵐ[StripSobolev.stripMeasure]
      fun ζ ↦ Φ.areaScale p ρ ζ • g (Φ.chart ζ) :=
  MemLp.coeFn_toLp (Φ.memLp_areaScale_smul_comp_chart hρ hp₀ hp (Lp.memLp g))

private theorem areaPullLp_toLp (hρ : IsWeight U ρ) (hp₀ : p ≠ 0) (hp : p ≠ ∞)
    (h : Lp W p StripSobolev.stripMeasure) :
    Φ.areaPullLp hρ hp₀ hp
      ((Φ.memLp_inv_areaScale_smul_comp_bandCoord hρ hp₀ hp (Lp.memLp h)).toLp _) =
        h := by
  refine Lp.ext ?_
  filter_upwards [Φ.coeFn_areaPullLp hρ hp₀ hp
      ((Φ.memLp_inv_areaScale_smul_comp_bandCoord hρ hp₀ hp (Lp.memLp h)).toLp _),
    (Φ.quasiMeasurePreserving_chart_areaMeasure hρ).ae
      (MemLp.coeFn_toLp (Φ.memLp_inv_areaScale_smul_comp_bandCoord hρ hp₀ hp
        (Lp.memLp h))),
    Φ.ae_pos_comp_chart hρ, StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico ▸
      ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ico)] with ζ h₁ h₂ hζ hζI
  rw [h₁, h₂, Φ.bandCoord_chart hζI.2, smul_inv_smul₀ (Φ.areaScale_pos hζ).ne']

/-- **The `Lᵖ` isometry along a conformal band chart for the area measure.** For `1 ≤ p < ∞` and
a weight `ρ` on `U`, the chart `φ` identifies `Lᵖ` of the strip `ℝ × [0, 1]` isometrically with
`Lᵖ(U, ρ ds dt)`: a function `h` on the strip goes to `z ↦ h(ζ) / a(ζ)` for the band coordinates
`ζ` of `z` and the area scale `a = (r √ρ) ^ (2 / p)` (`coeFn_areaLpEquiv`), and the inverse
multiplies a function on `U` read in the chart by the area scale (`coeFn_areaLpEquiv_symm`). -/
def areaLpEquiv (hρ : IsWeight U ρ) (hp : p ≠ ∞) :
    Lp W p StripSobolev.stripMeasure ≃ₗᵢ[ℝ] Lp W p (areaMeasure U ρ) :=
  (LinearIsometryEquiv.ofSurjective (Φ.areaPullLp hρ (zero_lt_one.trans_le Fact.out).ne' hp)
    fun h ↦ ⟨_, Φ.areaPullLp_toLp hρ _ hp h⟩).symm

/-- The inverse of the `Lᵖ` isometry along the chart reads a function on `U` in the chart and
multiplies it by the area scale. -/
theorem coeFn_areaLpEquiv_symm (hρ : IsWeight U ρ) (hp : p ≠ ∞) (g : Lp W p (areaMeasure U ρ)) :
    (Φ.areaLpEquiv hρ hp).symm g =ᵐ[StripSobolev.stripMeasure]
      fun ζ ↦ Φ.areaScale p ρ ζ • g (Φ.chart ζ) := by
  rw [areaLpEquiv, LinearIsometryEquiv.symm_symm]
  exact Φ.coeFn_areaPullLp hρ (zero_lt_one.trans_le Fact.out).ne' hp g

/-- The `Lᵖ` isometry along the chart reads a function on the strip in the band coordinates and
divides it by the area scale. -/
theorem coeFn_areaLpEquiv (hρ : IsWeight U ρ) (hp : p ≠ ∞)
    (h : Lp W p StripSobolev.stripMeasure) :
    Φ.areaLpEquiv hρ hp h =ᵐ[areaMeasure U ρ]
      fun z ↦ (Φ.areaScale p ρ (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have heq : Φ.areaLpEquiv hρ hp h =
      (Φ.memLp_inv_areaScale_smul_comp_bandCoord hρ hp₀ hp (Lp.memLp h)).toLp _ := by
    refine (Φ.areaLpEquiv hρ hp).symm.injective ?_
    rw [LinearIsometryEquiv.symm_apply_apply, areaLpEquiv, LinearIsometryEquiv.symm_symm]
    exact (Φ.areaPullLp_toLp hρ hp₀ hp h).symm
  rw [heq]
  exact MemLp.coeFn_toLp _

end Lp

/-! ### The jet coefficient of the transfer on `W^{1,p}` -/

section Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}

/-- The **`W^{1,p}` jet coefficient of the transfer along a conformal band chart**: the jet
coefficient of the transfer (`ConformalBandChart.transferCoeff`) times `c ^ (2 / p - 1)`, for the
conformal factor `c = r √ρ` read in the chart. Together with the `Lᵖ` isometry
`ConformalBandChart.areaLpEquiv` it sends the jet of a section of the cylinder to the orthonormal
jet of its transfer (`ConformalBandChart.orthonormalJet_transferSection_chart`). For `p = 2` it is
the jet coefficient of the transfer. -/
def areaTransferCoeff (p : ℝ≥0∞) (ρ β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) : V × V × V →L[ℝ] V × V × V :=
  (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1) • Φ.transferCoeff ρ β ζ

theorem areaTransferCoeff_def (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) :
    Φ.areaTransferCoeff (V := V) p ρ β ζ =
      (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1) • Φ.transferCoeff ρ β ζ :=
  (rfl)

/-- For `p = 2` the `W^{1,p}` jet coefficient of the transfer is the jet coefficient of the
transfer. -/
@[simp]
theorem areaTransferCoeff_two (β : ℝ × ℝ → ℝ) :
    Φ.areaTransferCoeff (V := V) 2 ρ β = Φ.transferCoeff ρ β := by
  ext1 ζ
  rw [areaTransferCoeff_def]
  norm_num

/-- A bound on the `W^{1,p}` jet coefficient of the transfer along a conformal band chart, at
`w = φ(ζ)` with conformal scale `r` and conformal factor `c = r √ρ(w)`:
`c ^ (2 / p - 1) (c |β(w)| + r ‖dβ(w)‖ + 2 |β(w)|)`. -/
theorem norm_areaTransferCoeff_le (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) :
    ‖Φ.areaTransferCoeff (V := V) p ρ β ζ‖ ≤
      (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1) *
        (Φ.scale ζ * (√(ρ (Φ.chart ζ)) * |β (Φ.chart ζ)|) +
          Φ.scale ζ * ‖fderiv ℝ β (Φ.chart ζ)‖ + 2 * |β (Φ.chart ζ)|) := by
  have hc : 0 ≤ (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1) :=
    Real.rpow_nonneg (mul_nonneg (Φ.scale_pos ζ).le (Real.sqrt_nonneg _)) _
  rw [areaTransferCoeff_def, norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (Φ.norm_transferCoeff_le ρ β ζ) hc

/-- For `p ≥ 2` the exponent `2 / p - 1` of the conformal factor in the `W^{1,p}` jet coefficient
of the transfer is nonpositive, also for `p = ∞`, where `2 / p.toReal = 0`. -/
private theorem two_div_toReal_sub_one_nonpos (hp : 2 ≤ p) : 2 / p.toReal - 1 ≤ 0 := by
  rcases eq_or_ne p ∞ with rfl | hpt
  · simp
  · have h2 : (2 : ℝ) ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
    rw [sub_nonpos, div_le_one₀ (by linarith)]
    exact h2

/-- For `p ≥ 2`, where the conformal factor `r √ρ` read in the chart is at least `m > 0`, the
`W^{1,p}` jet coefficient of the transfer is at most `m ^ (2 / p - 1)` times the jet coefficient of
the transfer. -/
theorem norm_areaTransferCoeff_le_mul_norm_transferCoeff (hp : 2 ≤ p) (β : ℝ × ℝ → ℝ) {m : ℝ}
    (hm : 0 < m) {ζ : ℝ × ℝ} (hc : m ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) :
    ‖Φ.areaTransferCoeff (V := V) p ρ β ζ‖ ≤
      m ^ (2 / p.toReal - 1) * ‖Φ.transferCoeff (V := V) ρ β ζ‖ := by
  rw [areaTransferCoeff_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hm hc (two_div_toReal_sub_one_nonpos hp)) (norm_nonneg _)

/-- For `p ≥ 2`, the `W^{1,p}` jet coefficient of the transfer is essentially bounded if the jet
coefficient of the transfer is and the conformal factor `r √ρ` read in the chart is almost
everywhere bounded below by some `m > 0`. -/
theorem memLp_areaTransferCoeff_of_le (hρ : IsWeight U ρ) (hp : 2 ≤ p) {β : ℝ × ℝ → ℝ}
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure) {m : ℝ} (hm : 0 < m)
    (hc : ∀ᵐ ζ ∂StripSobolev.stripMeasure, m ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) :
    MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure :=
  (hN.const_smul (m ^ (2 / p.toReal - 1))).of_le
    (((Φ.aemeasurable_scale_mul_sqrt_comp_chart hρ).pow_const _).aestronglyMeasurable.smul
      hN.aestronglyMeasurable)
    (hc.mono fun ζ hζ ↦ by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hm.le _)]
      exact Φ.norm_areaTransferCoeff_le_mul_norm_transferCoeff hp β hm hζ)

/-- **Orthonormal jets along a conformal band chart.** Let `ξ` be a section of the cylinder of
period one in the angular coordinate, differentiable at `ζ`, whose reading `ξ ∘ ψ` in the band
coordinates is differentiable at `w = φ(ζ)`, let `β` be differentiable at `w`, and let `ρ(w) > 0`.
Then the orthonormal jet of `β · (ξ ∘ ψ)` at `w` is the image of the jet of `ξ` at `ζ` under the
`W^{1,p}` jet coefficient of the transfer, divided by the area scale. -/
theorem orthonormalJet_transferSection_chart {β : ℝ × ℝ → ℝ} {ξ : ℝ × ℝ → V}
    (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) {ζ : ℝ × ℝ}
    (hξd : DifferentiableAt ℝ (ξ ∘ Φ.bandCoord) (Φ.chart ζ))
    (hβ : DifferentiableAt ℝ β (Φ.chart ζ)) (hζ : 0 < ρ (Φ.chart ζ)) :
    orthonormalJet ρ (Φ.transferSection β ξ) (Φ.chart ζ) =
      (Φ.areaScale p ρ ζ)⁻¹ • Φ.areaTransferCoeff p ρ β ζ (StripSobolev.jet ξ ζ) := by
  have he := Φ.transferSection_eventuallyEq β ξ (Φ.chart_ne_center ζ)
  -- The jet of the transferred section only depends on the section near `φ(ζ)`.
  have hjet : ConformalSobolev.jet ρ (Φ.transferSection β ξ) (Φ.chart ζ) =
      ConformalSobolev.jet ρ (fun z ↦ β z • ξ (Φ.bandCoord z)) (Φ.chart ζ) := by
    rw [ConformalSobolev.jet_apply, ConformalSobolev.jet_apply, he.eq_of_nhds, he.fderiv_eq]
  rw [orthonormalJet_eq_inv_sqrt_smul_jet hζ, hjet, Φ.jet_smul_comp_bandCoord_chart ρ hξp hξd hβ,
    areaTransferCoeff_def, areaScale_def, smul_apply, smul_smul, smul_smul]
  -- The scalars agree: `1 / (√ρ r) = c ^ (2 / p - 1) / c ^ (2 / p)` for `c = r √ρ`.
  have hc : 0 < Φ.scale ζ * √(ρ (Φ.chart ζ)) := mul_pos (Φ.scale_pos ζ) (Real.sqrt_pos.2 hζ)
  have hr := Φ.scale_pos ζ
  rw [Real.rpow_sub hc, Real.rpow_one]
  congr 1
  field_simp

end Jet

/-! ### The transfer of `W^{1,p}` -/

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The **transfer of `Lᵖ` jets along a conformal band chart**, for `1 ≤ p < ∞`, the weight `ρ`
and the cutoff `β`: a jet `(ξ, ∂s ξ, ∂t ξ)` on the strip is sent by the `W^{1,p}` jet coefficient
of the transfer (`ConformalBandChart.areaTransferCoeff`) and then by the `Lᵖ` isometry
(`ConformalBandChart.areaLpEquiv`) to `U` with its area measure. Under the hypotheses of
`ConformalBandChart.areaTransfer_mem_W1p`, it sends the jet of a test section `ξ` of the cylinder to
the orthonormal jet of the transferred section
(`ConformalBandChart.areaTransfer_jetLp_ae_eq`), so it maps `W^{1,p}` of the cylinder into
`W^{1,p}_0(U)`. -/
def areaTransfer (hρ : IsWeight U ρ) (hp : p ≠ ∞) (β : ℝ × ℝ → ℝ) :
    Lp (V × V × V) p StripSobolev.stripMeasure →L[ℝ] Lp (V × V × V) p (areaMeasure U ρ) :=
  (Φ.areaLpEquiv hρ hp).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (jetOperator p StripSobolev.stripMeasure (Φ.areaTransferCoeff p ρ β))

theorem areaTransfer_apply (hρ : IsWeight U ρ) (hp : p ≠ ∞) (β : ℝ × ℝ → ℝ)
    (f : Lp (V × V × V) p StripSobolev.stripMeasure) :
    Φ.areaTransfer hρ hp β f =
      Φ.areaLpEquiv hρ hp (jetOperator p StripSobolev.stripMeasure (Φ.areaTransferCoeff p ρ β) f) :=
  (rfl)

/-- The transfer of an `Lᵖ` jet along the chart reads it in the band coordinates. -/
theorem coeFn_areaTransfer (hρ : IsWeight U ρ) (hp : p ≠ ∞) {β : ℝ × ℝ → ℝ}
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure)
    (f : Lp (V × V × V) p StripSobolev.stripMeasure) :
    Φ.areaTransfer hρ hp β f =ᵐ[areaMeasure U ρ] fun z ↦ (Φ.areaScale p ρ (Φ.bandCoord z))⁻¹ •
      Φ.areaTransferCoeff p ρ β (Φ.bandCoord z) (f (Φ.bandCoord z)) := by
  filter_upwards [Φ.coeFn_areaLpEquiv hρ hp
      (jetOperator p StripSobolev.stripMeasure (Φ.areaTransferCoeff p ρ β) f),
    Φ.quasiMeasurePreserving_bandCoord_areaMeasure.ae (coeFn_jetOperator hN f)] with z h₁ h₂
  rw [areaTransfer_apply, h₁, h₂]

/-- The transfer along the chart is bounded by any bound of its `W^{1,p}` jet coefficient. -/
theorem norm_areaTransfer_apply_le (hρ : IsWeight U ρ) (hp : p ≠ ∞) {β : ℝ × ℝ → ℝ}
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure) {τ : ℝ}
    (hτ : ∀ᵐ ζ ∂StripSobolev.stripMeasure, ‖Φ.areaTransferCoeff (V := V) p ρ β ζ‖ ≤ τ)
    (f : Lp (V × V × V) p StripSobolev.stripMeasure) :
    ‖Φ.areaTransfer hρ hp β f‖ ≤ τ * ‖f‖ := by
  rw [areaTransfer_apply, LinearIsometryEquiv.norm_map]
  exact norm_jetOperator_apply_le hN hτ f

/-- **The transfer of the jet of a test section** is the orthonormal jet of the transferred
section, if the test section read in the band coordinates is differentiable away from the
center. -/
theorem areaTransfer_jetLp_ae_eq (hρ : IsWeight U ρ) (hp : p ≠ ∞) {β : ℝ × ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β)
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure)
    (ξ : CylinderSobolev.testSection V)
    (hψ : ∀ z, z ≠ Φ.center → DifferentiableAt ℝ ((ξ : ℝ × ℝ → V) ∘ Φ.bandCoord) z) :
    Φ.areaTransfer hρ hp β (StripSobolev.jetLp p (CylinderSobolev.testSection V) ξ)
      =ᵐ[areaMeasure U ρ] orthonormalJet ρ (Φ.transferSection β ξ) := by
  obtain ⟨-, hξp, -⟩ := CylinderSobolev.mem_testSection_iff.1 ξ.property
  filter_upwards [Φ.coeFn_areaTransfer hρ hp hN _,
    Φ.quasiMeasurePreserving_bandCoord_areaMeasure.ae (StripSobolev.coeFn_jetLp p ξ),
    Φ.ae_ne_center_areaMeasure, ae_areaMeasure_mem hρ.isOpen.measurableSet] with z h₁ h₂ hzc hzU
  have hφ : Φ.chart (Φ.bandCoord z) = z := Φ.chart_bandCoord hzc
  have hd : DifferentiableAt ℝ ((ξ : ℝ × ℝ → V) ∘ Φ.bandCoord) (Φ.chart (Φ.bandCoord z)) := by
    rw [hφ]
    exact hψ z hzc
  have hpos : 0 < ρ (Φ.chart (Φ.bandCoord z)) := by
    rw [hφ]
    exact hρ.pos z hzU
  rw [h₁, h₂, ← Φ.orthonormalJet_transferSection_chart hξp hd (hβ.differentiable one_ne_zero _)
    hpos, hφ]

/-- **The transfer along a conformal band chart maps `W^{1,p}` of the cylinder into
`W^{1,p}_0(U)`.** Let `1 ≤ p < ∞`, let `ρ` be a weight on `U`, and let the band coordinates read
`C²` sections of the cylinder of period one in the angular coordinate as `C²` maps away from the
center. For a `C²` cutoff `β` vanishing near every point outside `U` other than the center, with an
essentially bounded `W^{1,p}` jet coefficient, the transfer of an element of `W^{1,p}(ℝ × S¹, V)`
lies in `W^{1,p}_0(U, V)` for the metric `ρ (ds² + dt²)`. -/
theorem areaTransfer_mem_W1p (hρ : IsWeight U ρ) (hp : p ≠ ∞)
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure)
    {f : Lp (V × V × V) p StripSobolev.stripMeasure} (hf : f ∈ CylinderSobolev.W1p V p) :
    Φ.areaTransfer hρ hp β f ∈ W1p V U ρ p := by
  have hclosed : IsClosed (W1p V U ρ p : Set (Lp (V × V × V) p (areaMeasure U ρ))) := by
    rw [coe_W1p p hρ]
    exact isClosed_closure
  refine StripSobolev.jetClosure_subset_of_isClosed
    (s := Φ.areaTransfer hρ hp β ⁻¹' (W1p V U ρ p : Set (Lp (V × V × V) p (areaMeasure U ρ))))
    (hclosed.preimage (Φ.areaTransfer hρ hp β).continuous) ?_ hf
  rintro _ ⟨ξ, rfl⟩
  obtain ⟨hξ2, hξp, -⟩ := CylinderSobolev.mem_testSection_iff.1 ξ.property
  have hξψ := hψ ξ hξ2 hξp
  have hmem := Φ.transferSection_mem_testSection hβ hβU ξ.property hξψ
  have heq : Φ.areaTransfer hρ hp β (StripSobolev.jetLp p (CylinderSobolev.testSection V) ξ) =
      ConformalSobolev.jetLp p hρ ⟨_, hmem⟩ :=
    Lp.ext ((Φ.areaTransfer_jetLp_ae_eq hρ hp (hβ.of_le one_le_two) hN ξ
      fun z hz ↦ (hξψ z hz).differentiableAt two_ne_zero).trans
        (ConformalSobolev.coeFn_jetLp p hρ ⟨_, hmem⟩).symm)
  rw [mem_preimage, heq]
  exact jetLp_mem_W1p p hρ _

/-- **The transfer along a conformal band chart on `W^{1,p}`.** Under the hypotheses of
`ConformalBandChart.areaTransfer_mem_W1p`, the transfer along the chart, as a bounded operator from
`W^{1,p}(ℝ × S¹, V)` to `W^{1,p}_0(U, V)` for the metric `ρ (ds² + dt²)`. -/
def transferW1p (hρ : IsWeight U ρ) (hp : p ≠ ∞)
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure) :
    CylinderSobolev.W1p V p →L[ℝ] W1p V U ρ p :=
  ((Φ.areaTransfer hρ hp β).comp (CylinderSobolev.W1p V p).subtypeL).codRestrict _ fun x ↦
    Φ.areaTransfer_mem_W1p hρ hp hψ hβ hβU hN x.property

/-- As an `Lᵖ` jet, the transfer on `W^{1,p}` is the transfer along the chart. -/
@[simp]
theorem coe_transferW1p (hρ : IsWeight U ρ) (hp : p ≠ ∞)
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure)
    (x : CylinderSobolev.W1p V p) :
    (Φ.transferW1p hρ hp hψ hβ hβU hN x : Lp (V × V × V) p (areaMeasure U ρ)) =
      Φ.areaTransfer hρ hp β (x : Lp (V × V × V) p StripSobolev.stripMeasure) :=
  (rfl)

/-- **First-order operators read along a conformal band chart, on `W^{1,p}`.** A first-order
operator on `U` with an essentially bounded coefficient field `M` on orthonormal jets, for the area
measure, applied to the transfer of an `Lᵖ` jet `f` along the chart, is the `Lᵖ` isometry applied
to the first-order operator on the strip whose coefficient field at `ζ` is `M(φ(ζ))` composed with
the `W^{1,p}` jet coefficient of the transfer. -/
theorem jetOperator_areaTransfer {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hρ : IsWeight U ρ) (hp : p ≠ ∞) {β : ℝ × ℝ → ℝ}
    (hN : MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (areaMeasure U ρ))
    (f : Lp (V × V × V) p StripSobolev.stripMeasure) :
    jetOperator p (areaMeasure U ρ) M (Φ.areaTransfer hρ hp β f) =
      Φ.areaLpEquiv hρ hp (jetOperator p StripSobolev.stripMeasure
        (fun ζ ↦ (M (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ)) f) := by
  have hMφ : MemLp (fun ζ ↦ (M (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ)) ∞
      StripSobolev.stripMeasure :=
    (hM.comp_quasiMeasurePreserving_top
      (Φ.quasiMeasurePreserving_chart_areaMeasure hρ)).clm_comp ∞ hN
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator hM (Φ.areaTransfer hρ hp β f), Φ.coeFn_areaTransfer hρ hp hN f,
    Φ.coeFn_areaLpEquiv hρ hp (jetOperator p StripSobolev.stripMeasure
      (fun ζ ↦ (M (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ)) f),
    Φ.quasiMeasurePreserving_bandCoord_areaMeasure.ae (coeFn_jetOperator hMφ f),
    Φ.ae_ne_center_areaMeasure] with z h₁ h₂ h₃ h₄ hz
  rw [h₁, h₂, h₃, h₄, map_smul, ContinuousLinearMap.comp_apply, Φ.chart_bandCoord hz]

/-- **First-order operators read back along a conformal band chart, on `W^{1,p}`.** The value of a
first-order operator on `U` with an essentially bounded coefficient field `M` on orthonormal jets,
read back along the chart by the inverse `Lᵖ` isometry, is the first-order operator on the strip
with the coefficient field `M ∘ φ` applied to the jet read back along the chart. -/
theorem areaLpEquiv_symm_jetOperator {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hρ : IsWeight U ρ) (hp : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (areaMeasure U ρ)) (f : Lp (V × V × V) p (areaMeasure U ρ)) :
    (Φ.areaLpEquiv hρ hp).symm (jetOperator p (areaMeasure U ρ) M f) =
      jetOperator p StripSobolev.stripMeasure (fun ζ ↦ M (Φ.chart ζ))
        ((Φ.areaLpEquiv hρ hp).symm f) := by
  have hq := Φ.quasiMeasurePreserving_chart_areaMeasure hρ
  have hMφ : MemLp (fun ζ ↦ M (Φ.chart ζ)) ∞ StripSobolev.stripMeasure :=
    hM.comp_quasiMeasurePreserving_top hq
  refine Lp.ext ?_
  filter_upwards [Φ.coeFn_areaLpEquiv_symm hρ hp (jetOperator p (areaMeasure U ρ) M f),
    coeFn_jetOperator hMφ ((Φ.areaLpEquiv hρ hp).symm f), Φ.coeFn_areaLpEquiv_symm hρ hp f,
    hq.ae (coeFn_jetOperator hM f)] with ζ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_smul]

end Transfer

end ConformalBandChart

end TauCeti
