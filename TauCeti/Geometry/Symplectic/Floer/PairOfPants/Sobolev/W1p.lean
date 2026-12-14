/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Normed.Group.NearbyNorm

/-!
# The Sobolev spaces `W^{1,p}` of the pair of pants and their Sobolev embedding

The nonlinear Floer operator on the pair of pants `S = ℂ ∖ {0, 1}` is defined on increments of a
map that are continuous, so that they can be inserted into the nonlinear coefficients `J(u)` and
`X_K(u)`; its Sobolev setting is therefore `W^{1,p}` with `p > 2`, in the metric that is
cylindrical on the three ends. In the coordinate `w` of `ℂ` this metric is `ρ |dw|²` for the
cylindrical weight `ρ(w) = |w|⁻² + |w - 1|⁻²` (`TauCeti.Floer.cylindricalWeight`).

This file proves that this weight has bounded geometry
(`TauCeti.Floer.hasBoundedGeometry_cylindricalWeight`): the ball of radius `1 / (4 √(ρ z))` about a
point `z` of `S` stays in `S`, and on it `ρ` stays within the factor `4` of `ρ z`. Indeed
`1 / √(ρ z)` is at most the distance from `z` to each of the punctures `0` and `1`
(`TauCeti.Floer.inv_sqrt_cylindricalWeight_le_norm_sub_endCenter`), so on the ball the distances to
`0` and to `1` change by at most half. Consequently the Sobolev space
`TauCeti.ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p` of
`TauCeti.Analysis.Sobolev.Conformal.W1p` embeds continuously into the bounded continuous functions
for `2 < p < ∞`, and the value of each of its elements has the continuous representative
`TauCeti.ConformalSobolev.continuousValue p hasBoundedGeometry_cylindricalWeight`
(`TauCeti.ConformalSobolev.fst_ae_eq_continuousValue`). This is the hypothesis under which
the quasilinear section `TauCeti.quasilinearSection` describes the Floer operator near a map of the
pair of pants.

Sections of the cylinder are moved into `W^{1,p}_0` of the pair of pants along the end charts
(`TauCeti.Floer.positiveEndBandChart`) by the `W^{1,p}` transfer
(`TauCeti.ConformalBandChart.transferW1p`). Read in an end chart, the conformal factor `r √ρ` of
the cylindrical metric is at least `2π`
(`TauCeti.Floer.two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`), so for
`p ≥ 2` the `W^{1,p}` jet coefficient of the transfer is at most the jet coefficient of the
`W^{1,2}` transfer (`TauCeti.Floer.norm_areaTransferCoeff_positiveEndBandChart_le`). With the end
cutoff at the height `1` this gives the **far-end transfer on `W^{1,p}`**
(`TauCeti.Floer.farEndTransferW1p`), for `2 ≤ p < ∞`, bounded by any bound of the jet coefficient of
the `W^{1,2}` far-end transfer `TauCeti.Floer.farEndTransfer`, independently of `p`
(`TauCeti.Floer.norm_farEndTransferW1p_apply_le`).

Conversely, `Lᵖ` norms of orthonormal jets on an end are read in its end chart. At `φ'_q(ζ)` the
orthonormal jet `(f, ρ^(-1/2) ∂s f, ρ^(-1/2) ∂t f)` of a map `f` is the jet of `f ∘ φ'_q` at `ζ`
under the `W^{1,p}` jet coefficient of the transfer with the cutoff `1`, divided by the area scale
(`TauCeti.Floer.orthonormalJet_positiveEndChart`). On the part `s ≥ 0` of the chart the conformal
factor `r √ρ` lies between `2π` and `√20 π`, so this coefficient is at most `5π (5π + 2)`
(`TauCeti.Floer.norm_areaTransferCoeff_positiveEndBandChart_one_le`). Hence beyond a height
`T ≥ 0` of the end, the `Lᵖ(S, ρ ds dt)` norm of the orthonormal jet of `f` is at most
`5π (5π + 2)` times the `Lᵖ` norm on the strip of the jet of `f ∘ φ'_q` beyond `T`, for
`1 ≤ p < ∞` (`TauCeti.Floer.eLpNorm_indicator_orthonormalJet_le`). Together with the truncation
`S_T`, these parts of the three ends cover `S`, so for `1 ≤ p` the `Lᵖ(S, ρ ds dt)` norm of any
function is at most its norm on `S_T` plus its norms beyond the height `T` on the three ends
(`TauCeti.Floer.eLpNorm_le_indicator_truncation_add_sum`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on the Sobolev embedding `W^{1,p} ⊂ C⁰` for `p > 2` on surfaces, and Section 3.1, on Sobolev
  spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

open Metric Set MeasureTheory TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Real

namespace TauCeti.Floer

/-- **The cylindrical weight of the pair of pants has bounded geometry**: the ball of radius
`1 / (4 √(ρ z))` about a point `z` of `S = ℂ ∖ {0, 1}` lies in `S`, and on it the weight
`ρ(w) = |w|⁻² + |w - 1|⁻²` stays within the factor `4` of `ρ z`. -/
theorem hasBoundedGeometry_cylindricalWeight :
    ConformalSobolev.HasBoundedGeometry thricePuncturedSphereReal cylindricalWeight where
  isWeight := isWeight_cylindricalWeight
  exists_ball := by
    refine ⟨1 / 4, by norm_num, 4, fun z hz y hy ↦ ?_⟩
    obtain ⟨h₀, h₁⟩ := mem_thricePuncturedSphereReal_iff.1 hz
    set w := Complex.equivRealProdCLM.symm z
    set w' := Complex.equivRealProdCLM.symm y
    -- The complex distance is at most twice the distance in the sup norm of `ℝ × ℝ`.
    have hd : ‖w' - w‖ ≤ 2 * ‖y - z‖ := by
      rw [← map_sub]
      exact norm_equivRealProdCLM_symm_le_two_mul _
    have hyz : 2 * ‖y - z‖ ≤ (√(cylindricalWeight z))⁻¹ / 2 := by
      have h := mem_ball_iff_norm.1 hy
      have h4 : (1 : ℝ) / 4 / √(cylindricalWeight z) = (√(cylindricalWeight z))⁻¹ / 4 := by ring
      linarith
    have hr₀ : (√(cylindricalWeight z))⁻¹ ≤ ‖w‖ := by
      simpa only [endCenter_zero, sub_zero] using
        inv_sqrt_cylindricalWeight_le_norm_sub_endCenter zero (z := z)
          (by rw [endCenter_zero]; exact h₀)
    have hr₁ : (√(cylindricalWeight z))⁻¹ ≤ ‖w - 1‖ := by
      simpa only [endCenter_one] using
        inv_sqrt_cylindricalWeight_le_norm_sub_endCenter one (z := z)
          (by rw [endCenter_one]; exact h₁)
    have hw₀ : 0 < ‖w‖ := norm_pos_iff.2 h₀
    have hw₁ : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h₁)
    have hd₀ : ‖w' - w‖ ≤ ‖w‖ / 2 := by linarith
    have hd₁ : ‖(w' - 1) - (w - 1)‖ ≤ ‖w - 1‖ / 2 := by rw [sub_sub_sub_cancel_right]; linarith
    have := inv_norm_sq_le_four_mul_inv_norm_sq_of_norm_sub_le_half hd₀
    have := inv_four_mul_inv_norm_sq_le_inv_norm_sq_of_norm_sub_le_half hd₀
    have := inv_norm_sq_le_four_mul_inv_norm_sq_of_norm_sub_le_half hd₁
    have := inv_four_mul_inv_norm_sq_le_inv_norm_sq_of_norm_sub_le_half hd₁
    have hp₀ := (half_pos hw₀).trans_le (half_norm_le_norm_of_norm_sub_le_half hd₀)
    have hp₁ := (half_pos hw₁).trans_le (half_norm_le_norm_of_norm_sub_le_half hd₁)
    refine ⟨mem_thricePuncturedSphereReal_iff.2 ⟨norm_pos_iff.1 hp₀,
      sub_ne_zero.1 (norm_pos_iff.1 hp₁)⟩, ?_, ?_⟩ <;>
    · simp only [cylindricalWeight_apply, Complex.normSq_eq_norm_sq]
      linarith

/-! ### The far-end transfer on `W^{1,p}` -/

section FarEndTransferW1p

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}

/-- For `p ≥ 2`, the `W^{1,p}` jet coefficient of the transfer along an end chart of the pair of
pants is at most the jet coefficient of the transfer, since the conformal factor of the cylindrical
metric read in the chart is at least `2π`. -/
theorem norm_areaTransferCoeff_positiveEndBandChart_le (q : Puncture) (hp : 2 ≤ p)
    (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) :
    ‖(positiveEndBandChart q).areaTransferCoeff (V := V) p cylindricalWeight β ζ‖ ≤
      ‖(positiveEndBandChart q).transferCoeff (V := V) cylindricalWeight β ζ‖ := by
  simpa using (positiveEndBandChart q).norm_areaTransferCoeff_le_mul_norm_transferCoeff hp β
    one_pos ((by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * π).trans
      (two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ))

/-- For `p ≥ 2`, the `W^{1,p}` jet coefficient of the transfer with the end cutoff at a height
`T ≥ 1` is essentially bounded. -/
theorem memLp_areaTransferCoeff_endCutoff (q : Puncture) (hp : 2 ≤ p) {T : ℝ} (hT : 1 ≤ T) :
    MemLp ((positiveEndBandChart q).areaTransferCoeff (V := V) p cylindricalWeight
      (endCutoff q T)) ∞ StripSobolev.stripMeasure :=
  (positiveEndBandChart q).memLp_areaTransferCoeff_of_le isWeight_cylindricalWeight hp
    (memLp_transferCoeff_endCutoff q hT) (by positivity : (0 : ℝ) < 2 * π)
    (ae_of_all _ (two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q))

/-- Beyond the height `T + 1` of the end chart of `q`, the `W^{1,p}` jet coefficient of the
transfer with the end cutoff at the height `T` is that of the cutoff `1`. -/
theorem areaTransferCoeff_endCutoff_of_add_one_le {q : Puncture} {T : ℝ} {ζ : ℝ × ℝ}
    (hζ : T + 1 ≤ ζ.1) :
    (positiveEndBandChart q).areaTransferCoeff (V := V) p cylindricalWeight (endCutoff q T) ζ =
      (positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) ζ := by
  rw [ConformalBandChart.areaTransferCoeff_def, ConformalBandChart.areaTransferCoeff_def,
    transferCoeff_endCutoff_of_add_one_le hζ]

variable [Fact (1 ≤ p)]

/-- **The far-end transfer on `W^{1,p}`.** For `2 ≤ p < ∞`, the `W^{1,p}` transfer along the end
chart of `q` with the end cutoff at the height `1`, which vanishes below the height `0` of the end
chart and is `1` beyond the height `2`, as a bounded operator from `W^{1,p}` of the cylinder to
`W^{1,p}_0(S)` for the cylindrical metric. -/
noncomputable def farEndTransferW1p (q : Puncture) (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    CylinderSobolev.W1p V p →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p :=
  (positiveEndBandChart q).transferW1p isWeight_cylindricalWeight hpt
    (fun _ hF hFp _ hz ↦ positiveEndBandChart_bandCoord q ▸
      contDiffAt_comp_endBandCoord q hF hFp (ne_positiveEndBandChart_center_iff.1 hz))
    (contDiff_endCutoff q 1)
    (fun _ hz hc ↦ mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff q le_rfl hz
      (ne_positiveEndBandChart_center_iff.1 hc))
    (memLp_areaTransferCoeff_endCutoff q hp le_rfl)

/-- As an `Lᵖ` jet, the far-end transfer on `W^{1,p}` is the `W^{1,p}` transfer with the end
cutoff at the height `1`. -/
@[simp]
theorem coe_farEndTransferW1p (q : Puncture) (hp : 2 ≤ p) (hpt : p ≠ ∞)
    (x : CylinderSobolev.W1p V p) :
    (farEndTransferW1p q hp hpt x : Lp (V × V × V) p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight)) =
      (positiveEndBandChart q).areaTransfer isWeight_cylindricalWeight hpt (endCutoff q 1)
        (x : Lp (V × V × V) p StripSobolev.stripMeasure) :=
  ConformalBandChart.coe_transferW1p _ _ _ _ _ _ _ x

/-- The far-end transfer on `W^{1,p}`, `2 ≤ p < ∞`, is bounded by any bound of the jet coefficient
of the `W^{1,2}` far-end transfer, independently of `p`. -/
theorem norm_farEndTransferW1p_apply_le {q : Puncture} (hp : 2 ≤ p) (hpt : p ≠ ∞) {τ : ℝ}
    (hτ : ∀ ζ,
      ‖(positiveEndBandChart q).transferCoeff (V := V) cylindricalWeight (endCutoff q 1) ζ‖ ≤ τ)
    (x : CylinderSobolev.W1p V p) :
    ‖farEndTransferW1p q hp hpt x‖ ≤ τ * ‖x‖ := by
  rw [← Submodule.norm_coe (farEndTransferW1p q hp hpt x), ← Submodule.norm_coe x,
    coe_farEndTransferW1p]
  exact (positiveEndBandChart q).norm_areaTransfer_apply_le isWeight_cylindricalWeight hpt
    (memLp_areaTransferCoeff_endCutoff q hp le_rfl)
    (ae_of_all _ fun ζ ↦ (norm_areaTransferCoeff_positiveEndBandChart_le q hp _ ζ).trans (hτ ζ)) _

end FarEndTransferW1p

/-! ### Orthonormal jets read in an end chart -/

section EndChart

open Filter Topology Function ContinuousLinearMap
open TauCeti.StripSobolev (jet stripMeasure)
open TauCeti.ConformalSobolev (orthonormalJet orthonormalJet_apply areaMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The orthonormal jet in an end chart.** At a point `φ'_q(ζ)` of the pair of pants where `f`
is differentiable, the orthonormal jet `(f, ρ^(-1/2) ∂s f, ρ^(-1/2) ∂t f)` of `f` for the
cylindrical weight `ρ` is the image of the jet of `f ∘ φ'_q` at `ζ` under the `W^{1,p}` jet
coefficient of the transfer with the cutoff `1`, divided by the area scale. -/
theorem orthonormalJet_positiveEndChart (q : Puncture) (p : ℝ≥0∞) {f : ℝ × ℝ → V}
    {ζ : ℝ × ℝ} (hf : DifferentiableAt ℝ f (positiveEndChart q ζ)) :
    orthonormalJet cylindricalWeight f (positiveEndChart q ζ) =
      ((positiveEndBandChart q).areaScale p cylindricalWeight ζ)⁻¹ •
        (positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) ζ
          (jet (f ∘ positiveEndChart q) ζ) := by
  have hρ : 0 < cylindricalWeight (positiveEndChart q ζ) :=
    Real.sqrt_pos.1 (sqrt_cylindricalWeight_positiveEndChart_pos q ζ)
  rw [← positiveEndBandChart_chart q] at hf hρ ⊢
  set Φ := positiveEndBandChart q
  have hc : Φ.chart ζ ≠ Φ.center := Φ.chart_ne_center ζ
  -- Away from the center, reading `f ∘ φ'_q` in the band coordinates gives back `f`.
  have he : (f ∘ Φ.chart) ∘ Φ.bandCoord =ᶠ[𝓝 (Φ.chart ζ)] f := by
    filter_upwards [isOpen_ne.mem_nhds hc] with z hz
    rw [Function.comp_apply, Function.comp_apply, Φ.chart_bandCoord hz]
  have hT : Φ.transferSection (fun _ ↦ 1) (f ∘ Φ.chart) =ᶠ[𝓝 (Φ.chart ζ)] f := by
    filter_upwards [Φ.transferSection_eventuallyEq (fun _ ↦ 1) (f ∘ Φ.chart) hc, he]
      with z hz hz'
    rw [hz, one_smul]
    exact hz'
  have h := Φ.orthonormalJet_transferSection_chart (p := p) (ρ := cylindricalWeight)
    (β := fun _ ↦ 1) (ξ := f ∘ Φ.chart)
    (fun s t ↦ by simp only [Function.comp_apply, Φ.chart_add_one])
    (he.differentiableAt_iff.2 hf) (differentiableAt_const (1 : ℝ)) hρ
  rw [orthonormalJet_apply, hT.eq_of_nhds, hT.fderiv_eq] at h
  rw [orthonormalJet_apply]
  exact h

/-- On the part `s ≥ 0` of an end chart, the `W^{1,p}` jet coefficient of the transfer with the
cutoff `1` is at most `5π (5π + 2)`: there the conformal factor `r √ρ` of the cylindrical metric
read in the chart lies between `1` and `5π`. -/
theorem norm_areaTransferCoeff_positiveEndBandChart_one_le (q : Puncture) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    ‖(positiveEndBandChart q).areaTransferCoeff (V := V) p cylindricalWeight (fun _ ↦ 1) ζ‖ ≤
      5 * π * (5 * π + 2) := by
  set Φ := positiveEndBandChart q
  set c := Φ.scale ζ * √(cylindricalWeight (Φ.chart ζ)) with hc
  have hc1 : 1 ≤ c := (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * π).trans
    (two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ)
  have hc5 : c ≤ 5 * π := by
    have h := cylindricalWeight_positiveEndChart_mul_sq_positiveEndChartScale_le q hζ
    have hsq : c ^ 2 ≤ (5 * π) ^ 2 := by
      rw [hc, mul_pow, Real.sq_sqrt (cylindricalWeight_nonneg _)]
      simp only [Φ, positiveEndBandChart_chart, positiveEndBandChart_scale]
      nlinarith [Real.pi_pos]
    exact (pow_le_pow_iff_left₀ (by linarith) (by positivity) two_ne_zero).1 hsq
  -- The exponent `2 / p - 1` is at most `1`, also for `p = ∞`, where `2 / p.toReal = 0`.
  have hexp : 2 / p.toReal - 1 ≤ 1 := by
    rcases eq_or_ne p ∞ with rfl | hp
    · simp
    · have h1 : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
      linarith [div_le_self (zero_le_two : (0 : ℝ) ≤ 2) h1]
  have hpow : c ^ (2 / p.toReal - 1) ≤ c := by
    simpa using Real.rpow_le_rpow_of_exponent_le hc1 hexp
  have h := Φ.norm_areaTransferCoeff_le (V := V) (p := p) (ρ := cylindricalWeight)
    (fun _ ↦ 1) ζ
  rw [show fderiv ℝ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (Φ.chart ζ) = 0 from fderiv_const_apply 1] at h
  simp only [abs_one, mul_one, norm_zero, mul_zero, add_zero] at h
  calc _ ≤ c ^ (2 / p.toReal - 1) * (c + 2) := h
    _ ≤ 5 * π * (5 * π + 2) := by
      have : 0 ≤ c ^ (2 / p.toReal - 1) := Real.rpow_nonneg (by linarith) _
      nlinarith

/-- **`Lᵖ` norms on an end, from the strip.** Far out on the end `q`, beyond the height `T ≥ 0`,
the `Lᵖ(S, ρ ds dt)` norm of the orthonormal jet of `f` is at most `5π (5π + 2)` times the `Lᵖ`
norm on the strip of the jet of `f ∘ φ'_q` beyond the same height, for `1 ≤ p < ∞`. -/
theorem eLpNorm_indicator_orthonormalJet_le (q : Puncture) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {T : ℝ} (hT : 0 ≤ T) {f : ℝ × ℝ → V}
    (hfm : AEStronglyMeasurable (orthonormalJet cylindricalWeight f)
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hf : ∀ ζ : ℝ × ℝ, T < ζ.1 → DifferentiableAt ℝ f (positiveEndChart q ζ)) :
    eLpNorm ({z | T < (positiveEndCoord q z).1}.indicator
        (orthonormalJet cylindricalWeight f)) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight) ≤
      ENNReal.ofReal (5 * π * (5 * π + 2)) *
        eLpNorm ({ζ : ℝ × ℝ | T < ζ.1}.indicator (jet (f ∘ positiveEndChart q))) p
          stripMeasure := by
  set Φ := positiveEndBandChart q
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have ha := Φ.isLpScale_areaScale isWeight_cylindricalWeight hp₀ hp
  have hEm : MeasurableSet {z : ℝ × ℝ | T < (positiveEndCoord q z).1} :=
    measurableSet_lt measurable_const (measurable_positiveEndCoord q).fst
  rw [← ha.eLpNorm_smul_comp_chart (hfm.indicator hEm)]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (ha.aemeasurable.aestronglyMeasurable.smul ((hfm.indicator hEm).comp_quasiMeasurePreserving
      ha.quasiMeasurePreserving_chart)) (.of_forall fun ζ ↦ ?_) p
  have hφ : (positiveEndCoord q (Φ.chart ζ)).1 = ζ.1 := by
    rw [positiveEndBandChart_chart, fst_positiveEndCoord_positiveEndChart]
  rw [Pi.smul_apply', Function.comp_apply]
  by_cases hTζ : T < ζ.1
  · have hmem : Φ.chart ζ ∈ {z : ℝ × ℝ | T < (positiveEndCoord q z).1} := by
      rw [Set.mem_ofPred_eq, hφ]; exact hTζ
    have hρ : 0 < cylindricalWeight (Φ.chart ζ) := by
      simpa only [Φ, positiveEndBandChart_chart] using
        Real.sqrt_pos.1 (sqrt_cylindricalWeight_positiveEndChart_pos q ζ)
    have ha0 : Φ.areaScale p cylindricalWeight ζ ≠ 0 := (Φ.areaScale_pos hρ).ne'
    rw [indicator_of_mem hmem, indicator_of_mem (show ζ ∈ {ζ : ℝ × ℝ | T < ζ.1} from hTζ),
      positiveEndBandChart_chart, orthonormalJet_positiveEndChart q p (hf ζ hTζ),
      smul_inv_smul₀ ha0]
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_areaTransferCoeff_positiveEndBandChart_one_le q (hT.trans hTζ.le)) (norm_nonneg _))
  · have hnot : Φ.chart ζ ∉ {z : ℝ × ℝ | T < (positiveEndCoord q z).1} := by
      rw [Set.mem_ofPred_eq, hφ]; exact hTζ
    rw [indicator_of_notMem hnot, smul_zero, norm_zero]
    positivity

/-- **The core and the ends cover the pair of pants**: for a function `F` on `S`, the `Lᵖ(S)` norm
of `F` is at most the sum of its `Lᵖ(S)` norms on the truncation `S_T` and beyond the height `T`
on each of the three ends, for `1 ≤ p`. -/
theorem eLpNorm_le_indicator_truncation_add_sum {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × ℝ → E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : ℝ)
    (hF : AEStronglyMeasurable F (areaMeasure thricePuncturedSphereReal cylindricalWeight)) :
    eLpNorm F p (areaMeasure thricePuncturedSphereReal cylindricalWeight) ≤
      eLpNorm ((Complex.equivRealProdCLM.symm ⁻¹' truncation T).indicator F) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) +
        ∑ r, eLpNorm ({z | T < (positiveEndCoord r z).1}.indicator F) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) := by
  set K := Complex.equivRealProdCLM.symm ⁻¹' truncation T
  set D : Puncture → Set (ℝ × ℝ) := fun r ↦ {z | T < (positiveEndCoord r z).1}
  have hKm : MeasurableSet K := (isCompact_preimage_truncation T).isClosed.measurableSet
  have hDm (r : Puncture) : MeasurableSet (D r) :=
    measurableSet_lt measurable_const (measurable_positiveEndCoord r).fst
  -- Every point of `S` lies in `S_T` or beyond the height `T` on some end.
  have hcover : ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
      ‖F z‖ ≤ ‖K.indicator F z‖ + ∑ r, ‖(D r).indicator F z‖ := by
    filter_upwards [ConformalSobolev.ae_areaMeasure_mem
      isOpen_thricePuncturedSphereReal.measurableSet] with z hz
    by_cases hzK : z ∈ K
    · rw [indicator_of_mem hzK]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun r _ ↦ norm_nonneg _)
    · obtain ⟨r, hr⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzK
      have hle := Finset.single_le_sum (f := fun r ↦ ‖(D r).indicator F z‖)
        (fun r _ ↦ norm_nonneg _) (Finset.mem_univ r)
      rw [indicator_of_mem (show z ∈ D r from hr)] at hle
      exact hle.trans (le_add_of_nonneg_left (norm_nonneg _))
  refine (eLpNorm_mono_ae_real hF hcover).trans ?_
  have hsplit : (fun z ↦ ‖K.indicator F z‖ + ∑ r, ‖(D r).indicator F z‖) =
      (fun z ↦ ‖K.indicator F z‖) + ∑ r, fun z ↦ ‖(D r).indicator F z‖ := by
    funext z
    simp only [Pi.add_apply, Finset.sum_apply]
  rw [hsplit]
  exact (eLpNorm_add_le Fact.out).trans (add_le_add (eLpNorm_norm _ (hF.indicator hKm)).le
    ((eLpNorm_sum_le Fact.out).trans (Finset.sum_le_sum fun r _ ↦
      (eLpNorm_norm _ (hF.indicator (hDm r))).le)))

end EndChart

end TauCeti.Floer
