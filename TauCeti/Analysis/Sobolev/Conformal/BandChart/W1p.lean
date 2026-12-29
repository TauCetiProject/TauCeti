/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.AreaMeasure
import TauCeti.Data.ENNReal.Inv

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
  (`TauCeti.ConformalBandChart.areaScale_rpow`), is an `Lᵖ` scale for the area measure
  (`TauCeti.ConformalBandChart.isLpScale_areaScale`), and `h ↦ (h / a) ∘ ψ` is a linear isometric
  equivalence `TauCeti.ConformalBandChart.areaLpEquiv` from `Lᵖ` of the strip `ℝ × [0, 1]` onto
  `Lᵖ(U, ρ ds dt)` for `1 ≤ p < ∞`, with inverse `g ↦ a · (g ∘ φ)`: the `Lᵖ` isometry
  `TauCeti.ConformalBandChart.IsLpScale.lpEquiv` of the area scale.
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
  (`TauCeti.ConformalBandChart.norm_areaTransferCoeff_le`), and measurable when the jet coefficient
  of the `W^{1,2}` transfer is
  (`TauCeti.ConformalBandChart.aestronglyMeasurable_areaTransferCoeff`).
  For `p ≥ 2` the power of `c` is
  nonpositive, so where `c ≥ m > 0` the `W^{1,p}` jet coefficient is at most `m ^ (2 / p - 1)`
  times the jet coefficient of the `W^{1,2}` transfer
  (`TauCeti.ConformalBandChart.norm_areaTransferCoeff_le_mul_norm_transferCoeff`), and it is
  essentially bounded when that one is
  (`TauCeti.ConformalBandChart.memLp_areaTransferCoeff_of_le`). On the end charts of the pair of
  pants `c ≥ 2π`.
* **Orthonormal jets read in the chart.** Conversely, the orthonormal jet of a map `f` at `φ(ζ)`
  is the image of the jet of `f ∘ φ` at `ζ` under the `W^{1,p}` jet coefficient with the cutoff
  `1`, divided by the area scale (`TauCeti.ConformalBandChart.orthonormalJet_chart`). Where
  `1 ≤ c ≤ M` that coefficient is at most `M (M + 2)`
  (`TauCeti.ConformalBandChart.norm_areaTransferCoeff_one_le`). So on a part of `U` which the
  chart reads as the part `s > T` of the strip, where `1 ≤ c ≤ M`, the `Lᵖ(U, ρ ds dt)` norm of an
  orthonormal jet is at most `M (M + 2)` times the `Lᵖ` norm on the strip of the jet read in the
  chart (`TauCeti.ConformalBandChart.eLpNorm_indicator_orthonormalJet_le`), a case of the bound
  from any bound of that coefficient on any part of the strip
  (`TauCeti.ConformalBandChart.eLpNorm_indicator_orthonormalJet_le_of_norm_areaTransferCoeff_le`).
  This is how `Lᵖ` norms on the ends of a surface are estimated from the strip. In particular the
  orthonormal jets of a family of maps tend to zero in `Lᵖ` on such a part when the jets read in
  the chart do
  (`TauCeti.ConformalBandChart.tendsto_eLpNorm_indicator_orthonormalJet_of_tendsto_jet`).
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

/-! ### The `Lᵖ` isometry between the strip and the domain with its area measure -/

section Lp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞}

/-- The **area scale** of a conformal band chart for the exponent `p`: at a point `ζ` of the
cylinder, the conformal factor `r √ρ` of the metric `ρ (ds² + dt²)` read in the chart, raised to
the power `2 / p`. Its `p`-th power `ρ(φ(ζ)) r²` is the density of the area measure `ρ ds dt` read
in the chart (`ConformalBandChart.areaScale_rpow`), so it is an `Lᵖ` scale for the area measure
(`ConformalBandChart.isLpScale_areaScale`), and dividing by it carries `Lᵖ` of the strip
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

/-- For `0 < p < ∞` and a weight `ρ` on `U`, the area scale is an `Lᵖ` scale for the area measure
`ρ ds dt`: by the change of variables `ConformalBandChart.lintegral_areaMeasure_eq`, the integral
for the area measure is the integral on the strip, with the density `ρ(φ(ζ)) r²`, the `p`-th power
of the area scale, of the integrand read in the chart. -/
theorem isLpScale_areaScale (hρ : IsWeight U ρ) (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    Φ.IsLpScale (areaMeasure U ρ) p (Φ.areaScale p ρ) where
  ne_zero := hp₀
  ne_top := hp
  absolutelyContinuous := areaMeasure_absolutelyContinuous
  quasiMeasurePreserving_chart := Φ.quasiMeasurePreserving_chart_areaMeasure hρ
  aemeasurable := Φ.aemeasurable_areaScale hρ
  ae_ne_zero := (Φ.ae_pos_comp_chart hρ).mono fun _ hζ ↦ (Φ.areaScale_pos hζ).ne'
  lintegral_eq G := by
    rw [Φ.lintegral_areaMeasure_eq (hρ.continuousOn.aemeasurable hρ.isOpen.measurableSet)]
    refine lintegral_congr_ae ?_
    filter_upwards [Φ.ae_pos_comp_chart hρ] with ζ hζ
    rw [Real.eNorm_eq_ofReal (Φ.areaScale_nonneg ζ),
      ENNReal.ofReal_rpow_of_nonneg (Φ.areaScale_nonneg ζ) ENNReal.toReal_nonneg,
      Φ.areaScale_rpow hp₀ hp hζ.le]

variable [Fact (1 ≤ p)]

/-- **The `Lᵖ` isometry along a conformal band chart for the area measure.** For `1 ≤ p < ∞` and
a weight `ρ` on `U`, the chart `φ` identifies `Lᵖ` of the strip `ℝ × [0, 1]` isometrically with
`Lᵖ(U, ρ ds dt)`: a function `h` on the strip goes to `z ↦ h(ζ) / a(ζ)` for the band coordinates
`ζ` of `z` and the area scale `a = (r √ρ) ^ (2 / p)` (`coeFn_areaLpEquiv`), and the inverse
multiplies a function on `U` read in the chart by the area scale (`coeFn_areaLpEquiv_symm`). It is
the `Lᵖ` isometry of the area scale (`ConformalBandChart.isLpScale_areaScale`). -/
def areaLpEquiv (hρ : IsWeight U ρ) (hp : p ≠ ∞) :
    Lp W p StripSobolev.stripMeasure ≃ₗᵢ[ℝ] Lp W p (areaMeasure U ρ) :=
  (Φ.isLpScale_areaScale hρ (zero_lt_one.trans_le Fact.out).ne' hp).lpEquiv

/-- The `Lᵖ` isometry along the chart for the area measure is the `Lᵖ` isometry of the area
scale. -/
theorem areaLpEquiv_def (hρ : IsWeight U ρ) (hp : p ≠ ∞) :
    Φ.areaLpEquiv (W := W) hρ hp =
      (Φ.isLpScale_areaScale hρ (zero_lt_one.trans_le Fact.out).ne' hp).lpEquiv :=
  (rfl)

/-- The inverse of the `Lᵖ` isometry along the chart reads a function on `U` in the chart and
multiplies it by the area scale. -/
theorem coeFn_areaLpEquiv_symm (hρ : IsWeight U ρ) (hp : p ≠ ∞) (g : Lp W p (areaMeasure U ρ)) :
    (Φ.areaLpEquiv hρ hp).symm g =ᵐ[StripSobolev.stripMeasure]
      fun ζ ↦ Φ.areaScale p ρ ζ • g (Φ.chart ζ) :=
  IsLpScale.coeFn_lpEquiv_symm _ g

/-- The `Lᵖ` isometry along the chart reads a function on the strip in the band coordinates and
divides it by the area scale. -/
theorem coeFn_areaLpEquiv (hρ : IsWeight U ρ) (hp : p ≠ ∞)
    (h : Lp W p StripSobolev.stripMeasure) :
    Φ.areaLpEquiv hρ hp h =ᵐ[areaMeasure U ρ]
      fun z ↦ (Φ.areaScale p ρ (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z) :=
  IsLpScale.coeFn_lpEquiv _ h

include Φ in
/-- `Lᵖ(U, ρ ds dt)` with values in a nontrivial space is nontrivial on a domain with a conformal
band chart, for `1 ≤ p < ∞`: it is isometric to `Lᵖ` of the strip. -/
theorem nontrivial_Lp_areaMeasure [Nontrivial W] (hρ : IsWeight U ρ) (hp : p ≠ ∞) :
    Nontrivial (Lp W p (areaMeasure U ρ)) :=
  have := StripSobolev.nontrivial_Lp_stripMeasure (E := W) hp
  (Φ.areaLpEquiv (W := W) hρ hp).injective.nontrivial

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

/-- For `p ≥ 2`, where the conformal factor `r √ρ` read in the chart is at least `m > 0`, the
`W^{1,p}` jet coefficient of the transfer is at most `m ^ (2 / p - 1)` times the jet coefficient of
the transfer. -/
theorem norm_areaTransferCoeff_le_mul_norm_transferCoeff (hp : 2 ≤ p) (β : ℝ × ℝ → ℝ) {m : ℝ}
    (hm : 0 < m) {ζ : ℝ × ℝ} (hc : m ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) :
    ‖Φ.areaTransferCoeff (V := V) p ρ β ζ‖ ≤
      m ^ (2 / p.toReal - 1) * ‖Φ.transferCoeff (V := V) ρ β ζ‖ := by
  -- The exponent `2 / p - 1` is nonpositive, also for `p = ∞`, where `2 / p.toReal = 0`.
  have hexp : 2 / p.toReal - 1 ≤ 0 :=
    sub_nonpos.2 (by simpa using (ENNReal.natCast_div_toReal_mem_Icc (n := 2) (by simpa)).2)
  rw [areaTransferCoeff_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hm hc hexp) (norm_nonneg _)

/-- The `W^{1,p}` jet coefficient of the transfer is almost everywhere strongly measurable on the
strip if the jet coefficient of the transfer is. -/
theorem aestronglyMeasurable_areaTransferCoeff (hρ : IsWeight U ρ) {β : ℝ × ℝ → ℝ}
    (hN : AEStronglyMeasurable (Φ.transferCoeff (V := V) ρ β) StripSobolev.stripMeasure) :
    AEStronglyMeasurable (Φ.areaTransferCoeff (V := V) p ρ β) StripSobolev.stripMeasure :=
  ((Φ.aemeasurable_scale_mul_sqrt_comp_chart hρ).pow_const _).aestronglyMeasurable.smul hN

/-- For `p ≥ 2`, the `W^{1,p}` jet coefficient of the transfer is essentially bounded if the jet
coefficient of the transfer is and the conformal factor `r √ρ` read in the chart is almost
everywhere bounded below by some `m > 0`. -/
theorem memLp_areaTransferCoeff_of_le (hρ : IsWeight U ρ) (hp : 2 ≤ p) {β : ℝ × ℝ → ℝ}
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure) {m : ℝ} (hm : 0 < m)
    (hc : ∀ᵐ ζ ∂StripSobolev.stripMeasure, m ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) :
    MemLp (Φ.areaTransferCoeff (V := V) p ρ β) ∞ StripSobolev.stripMeasure :=
  (hN.const_smul (m ^ (2 / p.toReal - 1))).of_le
    (Φ.aestronglyMeasurable_areaTransferCoeff hρ hN.aestronglyMeasurable)
    (hc.mono fun ζ hζ ↦ by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hm.le _)]
      exact Φ.norm_areaTransferCoeff_le_mul_norm_transferCoeff hp β hm hζ)

/-- **Orthonormal jets along a conformal band chart.** Let `ξ` be a section of the cylinder of
period one in the angular coordinate whose reading `ξ ∘ ψ` in the band coordinates is
differentiable at `w = φ(ζ)`, let `β` be differentiable at `w`, and let `ρ(w) > 0`.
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

/-- **Orthonormal jets read in a conformal band chart.** At a point `φ(ζ)` where `f` is
differentiable and the weight is positive, the orthonormal jet `(f, ρ^(-1/2) ∂s f, ρ^(-1/2) ∂t f)`
of `f` is the image of the jet of `f ∘ φ` at `ζ` under the `W^{1,p}` jet coefficient of the
transfer with the cutoff `1`, divided by the area scale. -/
theorem orthonormalJet_chart (p : ℝ≥0∞) {f : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (Φ.chart ζ)) (hζ : 0 < ρ (Φ.chart ζ)) :
    orthonormalJet ρ f (Φ.chart ζ) =
      (Φ.areaScale p ρ ζ)⁻¹ •
        Φ.areaTransferCoeff p ρ (fun _ ↦ 1) ζ (StripSobolev.jet (f ∘ Φ.chart) ζ) := by
  have hc : Φ.chart ζ ≠ Φ.center := Φ.chart_ne_center ζ
  -- Away from the center, reading `f ∘ φ` in the band coordinates gives back `f`.
  have he : (f ∘ Φ.chart) ∘ Φ.bandCoord =ᶠ[𝓝 (Φ.chart ζ)] f := by
    filter_upwards [isOpen_ne.mem_nhds hc] with z hz
    rw [Function.comp_apply, Function.comp_apply, Φ.chart_bandCoord hz]
  have hT : Φ.transferSection (fun _ ↦ 1) (f ∘ Φ.chart) =ᶠ[𝓝 (Φ.chart ζ)] f := by
    filter_upwards [Φ.transferSection_eventuallyEq (fun _ ↦ 1) (f ∘ Φ.chart) hc, he]
      with z hz hz'
    rw [hz, one_smul]
    exact hz'
  have h := Φ.orthonormalJet_transferSection_chart (p := p) (β := fun _ ↦ 1) (ξ := f ∘ Φ.chart)
    (fun s t ↦ by simp only [Function.comp_apply, Φ.chart_add_one])
    (he.differentiableAt_iff.2 hf) (differentiableAt_const (1 : ℝ)) hζ
  rwa [orthonormalJet_apply, hT.eq_of_nhds, hT.fderiv_eq, ← orthonormalJet_apply] at h

/-- Where the conformal factor `c = r √ρ` read in the chart lies between `1` and `M`, the
`W^{1,p}` jet coefficient of the transfer with the cutoff `1` is at most `M (M + 2)`, for
`p ≥ 1`. -/
theorem norm_areaTransferCoeff_one_le [Fact (1 ≤ p)] {M : ℝ} {ζ : ℝ × ℝ}
    (h₁ : 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) (hM : Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M) :
    ‖Φ.areaTransferCoeff (V := V) p ρ (fun _ ↦ 1) ζ‖ ≤ M * (M + 2) := by
  have h := Φ.norm_areaTransferCoeff_le (V := V) (p := p) (ρ := ρ) (fun _ ↦ 1) ζ
  set c := Φ.scale ζ * √(ρ (Φ.chart ζ))
  rw [show fderiv ℝ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (Φ.chart ζ) = 0 from fderiv_const_apply 1] at h
  simp only [abs_one, mul_one, norm_zero, mul_zero, add_zero] at h
  -- The exponent `2 / p - 1` is at most `1`, also for `p = ∞`, where `2 / p.toReal = 0`.
  have hexp : 2 / p.toReal - 1 ≤ 1 := by
    rcases eq_or_ne p ∞ with rfl | hp
    · simp
    · have h1 : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
      linarith [div_le_self (zero_le_two : (0 : ℝ) ≤ 2) h1]
  have hpow : c ^ (2 / p.toReal - 1) ≤ c := by
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ hexp
  have h0 : 0 ≤ c ^ (2 / p.toReal - 1) := Real.rpow_nonneg (by linarith) _
  calc _ ≤ c ^ (2 / p.toReal - 1) * (c + 2) := h
    _ ≤ M * (M + 2) := by nlinarith [h0, hpow]

end Jet

/-! ### `Lᵖ` norms read in the chart -/

section ChartNorm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **`Lᵖ` norms of orthonormal jets from the strip.** Let `1 ≤ p < ∞` and `ρ` a weight on `U`. Let
`E` be a measurable subset of the plane whose points in the image of the chart are the images of a
set `A` of the cylinder. If on `A` the weight read in the chart is positive, `f` is differentiable
in the chart and the `W^{1,p}` jet coefficient of the transfer with the cutoff `1` is at most `M`,
then the `Lᵖ(U, ρ ds dt)` norm of the orthonormal jet of `f` on `E` is at most `M` times the `Lᵖ`
norm on the strip of the jet of `f ∘ φ` on `A`. -/
theorem eLpNorm_indicator_orthonormalJet_le_of_norm_areaTransferCoeff_le (hρ : IsWeight U ρ)
    (hp : p ≠ ∞) {E A : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hEA : ∀ ζ, Φ.chart ζ ∈ E ↔ ζ ∈ A)
    {M : ℝ} (hM : ∀ ζ ∈ A, ‖Φ.areaTransferCoeff (V := V) p ρ (fun _ ↦ 1) ζ‖ ≤ M)
    (hpos : ∀ ζ ∈ A, 0 < ρ (Φ.chart ζ)) {f : ℝ × ℝ → V}
    (hfm : AEStronglyMeasurable (orthonormalJet ρ f) (areaMeasure U ρ))
    (hf : ∀ ζ ∈ A, DifferentiableAt ℝ f (Φ.chart ζ)) :
    eLpNorm (E.indicator (orthonormalJet ρ f)) p (areaMeasure U ρ) ≤
      ENNReal.ofReal M *
        eLpNorm (A.indicator (StripSobolev.jet (f ∘ Φ.chart))) p StripSobolev.stripMeasure := by
  have ha := Φ.isLpScale_areaScale hρ (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [← ha.eLpNorm_smul_comp_chart (hfm.indicator hE)]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (ha.aemeasurable.aestronglyMeasurable.smul ((hfm.indicator hE).comp_quasiMeasurePreserving
      ha.quasiMeasurePreserving_chart)) (.of_forall fun ζ ↦ ?_) p
  rw [Pi.smul_apply', Function.comp_apply]
  by_cases hζ : ζ ∈ A
  · have ha0 : Φ.areaScale p ρ ζ ≠ 0 := (Φ.areaScale_pos (hpos ζ hζ)).ne'
    rw [indicator_of_mem ((hEA ζ).2 hζ), indicator_of_mem hζ,
      Φ.orthonormalJet_chart p (hf ζ hζ) (hpos ζ hζ), smul_inv_smul₀ ha0]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM ζ hζ) (norm_nonneg _))
  · simp [indicator_of_notMem (mt (hEA ζ).1 hζ), indicator_of_notMem hζ]

/-- **`Lᵖ` norms of orthonormal jets beyond a height, from the strip.** Let `E` be a measurable
set whose points read in the chart are those beyond the height `T`, and suppose that beyond `T`
the conformal factor `r √ρ` read in the chart lies between `1` and `M`. Then for `1 ≤ p < ∞` the
`Lᵖ(U, ρ ds dt)` norm on `E` of the orthonormal jet of a map `f`, differentiable along the chart
beyond `T`, is at most `M (M + 2)` times the `Lᵖ` norm on the strip of the jet of `f ∘ φ` beyond
`T`. -/
theorem eLpNorm_indicator_orthonormalJet_le (hρ : IsWeight U ρ) (hp : p ≠ ∞)
    {E : Set (ℝ × ℝ)} (hEm : MeasurableSet E) {T M : ℝ} (hE : ∀ ζ, Φ.chart ζ ∈ E ↔ T < ζ.1)
    (hc : ∀ ζ : ℝ × ℝ, T < ζ.1 →
      1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)) ∧ Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M)
    {f : ℝ × ℝ → V} (hfm : AEStronglyMeasurable (orthonormalJet ρ f) (areaMeasure U ρ))
    (hf : ∀ ζ : ℝ × ℝ, T < ζ.1 → DifferentiableAt ℝ f (Φ.chart ζ)) :
    eLpNorm (E.indicator (orthonormalJet ρ f)) p (areaMeasure U ρ) ≤
      ENNReal.ofReal (M * (M + 2)) *
        eLpNorm ({ζ : ℝ × ℝ | T < ζ.1}.indicator (StripSobolev.jet (f ∘ Φ.chart))) p
          StripSobolev.stripMeasure :=
  Φ.eLpNorm_indicator_orthonormalJet_le_of_norm_areaTransferCoeff_le hρ hp hEm hE
    (fun ζ hζ ↦ Φ.norm_areaTransferCoeff_one_le (hc ζ hζ).1 (hc ζ hζ).2)
    (fun ζ hζ ↦ Real.sqrt_pos.1
      (pos_of_mul_pos_right (one_pos.trans_le (hc ζ hζ).1) (Φ.scale_pos ζ).le))
    hfm hf

/-- **Orthonormal jets tend to zero beyond a height when the jets read in the chart do.** Let `E` be
a measurable set whose points read in the chart are those beyond the height `T`, where the chart
lands in `U` and the conformal factor `r √ρ` read in the chart lies between `1` and `M`. If the maps
`f_k` are eventually `C¹` on `U` and the jets of `f_k ∘ φ` beyond `T` tend to zero in `Lᵖ` of the
strip, then for `1 ≤ p < ∞` the `Lᵖ(U, ρ ds dt)` norms on `E` of the orthonormal jets of `f_k` tend
to zero. -/
theorem tendsto_eLpNorm_indicator_orthonormalJet_of_tendsto_jet (hρ : IsWeight U ρ) (hp : p ≠ ∞)
    {E : Set (ℝ × ℝ)} (hEm : MeasurableSet E) {T M : ℝ} (hE : ∀ ζ, Φ.chart ζ ∈ E ↔ T < ζ.1)
    (hΦU : ∀ ζ : ℝ × ℝ, T < ζ.1 → Φ.chart ζ ∈ U)
    (hc : ∀ ζ : ℝ × ℝ, T < ζ.1 →
      1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)) ∧ Φ.scale ζ * √(ρ (Φ.chart ζ)) ≤ M)
    {ι : Type*} {l : Filter ι} {f : ι → ℝ × ℝ → V} (hfc : ∀ᶠ k in l, ContDiffOn ℝ 1 (f k) U)
    (hlim : Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | T < ζ.1}.indicator
      (StripSobolev.jet (f k ∘ Φ.chart))) p StripSobolev.stripMeasure) l (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (E.indicator (orthonormalJet ρ (f k))) p (areaMeasure U ρ)) l
      (𝓝 0) := by
  have hM := ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.ofReal_ne_top (r := M * (M + 2))))
  rw [mul_zero] at hM
  refine tendsto_nhds_bot_mono hM ?_
  filter_upwards [hfc] with k hk
  exact Φ.eLpNorm_indicator_orthonormalJet_le hρ hp hEm hE hc
    (aestronglyMeasurable_orthonormalJet hρ hk) fun ζ hζ ↦
      (hk.contDiffAt (hρ.isOpen.mem_nhds (hΦU ζ hζ))).differentiableAt one_ne_zero

end ChartNorm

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
      Φ.areaTransferCoeff p ρ β (Φ.bandCoord z) (f (Φ.bandCoord z)) :=
  IsLpScale.coeFn_lpEquiv_jetOperator _ hN f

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
  have ha := Φ.isLpScale_areaScale hρ (zero_lt_one.trans_le Fact.out).ne' hp
  filter_upwards [Φ.coeFn_areaTransfer hρ hp hN _,
    ha.quasiMeasurePreserving_bandCoord.ae (StripSobolev.coeFn_jetLp p ξ),
    ha.ae_ne_center, ae_areaMeasure_mem hρ.isOpen.measurableSet] with z h₁ h₂ hzc hzU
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
        (fun ζ ↦ (M (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ)) f) :=
  IsLpScale.jetOperator_lpEquiv_jetOperator _ hN hM f

/-- **First-order operators read back along a conformal band chart, on `W^{1,p}`.** The value of a
first-order operator on `U` with an essentially bounded coefficient field `M` on orthonormal jets,
read back along the chart by the inverse `Lᵖ` isometry, is the first-order operator on the strip
with the coefficient field `M ∘ φ` applied to the jet read back along the chart. -/
theorem areaLpEquiv_symm_jetOperator {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hρ : IsWeight U ρ) (hp : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (areaMeasure U ρ)) (f : Lp (V × V × V) p (areaMeasure U ρ)) :
    (Φ.areaLpEquiv hρ hp).symm (jetOperator p (areaMeasure U ρ) M f) =
      jetOperator p StripSobolev.stripMeasure (fun ζ ↦ M (Φ.chart ζ))
        ((Φ.areaLpEquiv hρ hp).symm f) :=
  IsLpScale.lpEquiv_symm_jetOperator _ hM f

end Transfer

end ConformalBandChart

end TauCeti
