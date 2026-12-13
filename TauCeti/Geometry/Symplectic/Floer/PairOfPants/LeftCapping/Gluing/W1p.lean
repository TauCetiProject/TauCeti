/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Gluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction

/-!
# Gluing a cylinder operator into the input end of the capped surface, on `W^{1,p}`

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, whose domain is the capped surface `ℂ ∖ {1}`
(`TauCeti.Floer.cappedDomain`) with the cylindrical weight `ρ`
(`TauCeti.Floer.cappedCylindricalWeight`). The Newton iteration that glues a Floer cylinder into
its input end at `1` works on `W^{1,p}`, `p > 2`, of the metric `ρ (ds² + dt²)`
(`TauCeti.ConformalSobolev.W1p`), and its linear input is a right inverse of the linearized
operator along the pre-glued map on `W^{1,p}`, bounded independently of the neck length. This file
is the `W^{1,p}` counterpart, for `2 ≤ p < ∞`, of the gluing estimate on `W^{1,2}` at the input end
of the capped surface
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing`).

* **The far-end transfer on `W^{1,p}`.** Read along the band chart `φ'_1` of the capped surface
  (`TauCeti.Floer.cappedBandChart`), the conformal factor `r √ρ` of the metric is at least `2π`
  (`TauCeti.Floer.two_pi_le_cappedBandChart_scale_mul_sqrt`), so for `p ≥ 2` the `W^{1,p}` jet
  coefficient of the transfer (`TauCeti.ConformalBandChart.areaTransferCoeff`) is at most that of
  the `W^{1,2}` transfer (`TauCeti.Floer.norm_areaTransferCoeff_cappedBandChart_le`). With the end
  cutoff at the height `1` this gives the far-end transfer from `W^{1,p}` of the cylinder to
  `W^{1,p}_0(ℂ ∖ {1})` (`TauCeti.Floer.cappedFarEndTransferW1p`).
* **The conformal factor far out.** Beyond the height `0` of the input end the weight `ρ` is the
  cylindrical weight of the pair of pants, so `r √ρ` tends to `2π` as `s → ∞`
  (`TauCeti.Floer.tendsto_cappedBandChart_scale_mul_sqrt_cappedCylindricalWeight`), as on the end at
  `1` of the pair of pants. So the `W^{1,p}` jet coefficient of the transfer is eventually close to
  `(2π) ^ (2 / p - 1)` times that of the `W^{1,2}` transfer.
* **Right inverses.** If an operator `D` on the capped surface and a cylinder operator `D_N` whose
  ends match at the end at `1`, read through the `W^{1,p}` jet coefficient of the transfer, have
  bounded right inverses on `W^{1,p}`, then so does every operator glued from them along a long
  neck, with a bound independent of the neck length
  (`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing_w1p`). This is
  the gluing estimate for an `Lᵖ` scale,
  `TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`,
  for the area scale of `ρ` along `φ'_1` and the far-end transfer on `W^{1,p}`.

## Main definitions

* `TauCeti.Floer.cappedFarEndTransferW1p`: the transfer along the chart of the capped surface with
  the end cutoff at the height `1`, from `W^{1,p}` of the cylinder to `W^{1,p}_0(ℂ ∖ {1})`.

## Main results

* `TauCeti.Floer.tendsto_cappedBandChart_scale_mul_sqrt_cappedCylindricalWeight`: the conformal
  factor of the capped surface read along its chart tends to `2π` at the input end.
* `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing_w1p`: operators
  glued from an operator on the capped surface and a cylinder operator have right inverses on
  `W^{1,p}` bounded independently of the neck length.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on uniformly bounded right inverses of glued Cauchy–Riemann operators on `W^{1,p}`.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Topology

namespace TauCeti.Floer

open StripSobolev

/-! ### The far-end transfer on `W^{1,p}` -/

section FarEndTransferW1p

/-- The cylindrical weight of the capped surface is a conformal weight on `cappedDomain`. This is
`TauCeti.Floer.isWeight_cappedCylindricalWeight` stated for the set `cappedDomain` itself, whose
definition is not exposed to other modules, so that it applies to the band chart
`TauCeti.Floer.cappedBandChart` of the capped surface. -/
theorem isWeight_cappedCylindricalWeight_cappedDomain :
    ConformalSobolev.IsWeight cappedDomain cappedCylindricalWeight := by
  rw [show cappedDomain = {z | Complex.equivRealProdCLM.symm z ≠ 1} from
    Set.ext fun _ ↦ mem_cappedDomain]
  exact isWeight_cappedCylindricalWeight

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}

/-- For `p ≥ 2`, the `W^{1,p}` jet coefficient of the transfer along the chart of the capped
surface is at most the jet coefficient of the `W^{1,2}` transfer, since the conformal factor of
its cylindrical metric read in the chart is at least `2π`. -/
theorem norm_areaTransferCoeff_cappedBandChart_le (hp : 2 ≤ p) (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) :
    ‖cappedBandChart.areaTransferCoeff (V := V) p cappedCylindricalWeight β ζ‖ ≤
      ‖cappedBandChart.transferCoeff (V := V) cappedCylindricalWeight β ζ‖ := by
  simpa using cappedBandChart.norm_areaTransferCoeff_le_mul_norm_transferCoeff hp β one_pos
    ((by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * π).trans
      (two_pi_le_cappedBandChart_scale_mul_sqrt ζ))

/-- For `p ≥ 2`, the `W^{1,p}` jet coefficient of the transfer along the chart of the capped
surface with the end cutoff of the end at `1` at a height `T ≥ 1` is essentially bounded. -/
theorem memLp_areaTransferCoeff_cappedBandChart_endCutoff (hp : 2 ≤ p) {T : ℝ} (hT : 1 ≤ T) :
    MemLp (cappedBandChart.areaTransferCoeff (V := V) p cappedCylindricalWeight
      (endCutoff one T)) ∞ stripMeasure :=
  cappedBandChart.memLp_areaTransferCoeff_of_le isWeight_cappedCylindricalWeight_cappedDomain hp
    (memLp_transferCoeff_cappedBandChart_endCutoff hT) two_pi_pos
    (ae_of_all _ two_pi_le_cappedBandChart_scale_mul_sqrt)

/-- Beyond the height `T + 1` of the end at `1`, the `W^{1,p}` jet coefficient of the transfer
along the chart of the capped surface with the end cutoff at the height `T` is that of the cutoff
`1`. -/
theorem areaTransferCoeff_cappedBandChart_endCutoff_of_add_one_le {T : ℝ} {ζ : ℝ × ℝ}
    (hζ : T + 1 ≤ ζ.1) :
    cappedBandChart.areaTransferCoeff (V := V) p cappedCylindricalWeight (endCutoff one T) ζ =
      cappedBandChart.areaTransferCoeff p cappedCylindricalWeight (fun _ ↦ 1) ζ := by
  rw [ConformalBandChart.areaTransferCoeff_def, ConformalBandChart.areaTransferCoeff_def,
    transferCoeff_cappedBandChart_endCutoff_of_add_one_le hζ]

variable [Fact (1 ≤ p)]

/-- **The far-end transfer of the capped surface on `W^{1,p}`.** For `2 ≤ p < ∞`, the `W^{1,p}`
transfer along the chart `φ'_1` of the capped surface with the end cutoff of the end at `1` at the
height `1`, which vanishes below the height `0` and is `1` beyond the height `2`, as a bounded
operator from `W^{1,p}` of the cylinder to `W^{1,p}_0(ℂ ∖ {1})` for the cylindrical weight of the
capped surface (`TauCeti.ConformalBandChart.transferW1p`). -/
def cappedFarEndTransferW1p (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    CylinderSobolev.W1p V p →L[ℝ]
      ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p :=
  cappedBandChart.transferW1p isWeight_cappedCylindricalWeight_cappedDomain hpt
    contDiffAt_comp_cappedBandChart_bandCoord (contDiff_endCutoff one 1)
    (fun _ _ hz ↦ ne_cappedBandChart_center_iff.1 hz)
    (memLp_areaTransferCoeff_cappedBandChart_endCutoff hp le_rfl)

/-- As an `Lᵖ` jet, the far-end transfer of the capped surface on `W^{1,p}` is the `W^{1,p}`
transfer along its chart with the end cutoff at the height `1`. -/
@[simp]
theorem coe_cappedFarEndTransferW1p (hp : 2 ≤ p) (hpt : p ≠ ∞) (x : CylinderSobolev.W1p V p) :
    (cappedFarEndTransferW1p hp hpt x : Lp (V × V × V) p
        (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight)) =
      cappedBandChart.areaTransfer isWeight_cappedCylindricalWeight_cappedDomain hpt
        (endCutoff one 1) (x : Lp (V × V × V) p stripMeasure) :=
  ConformalBandChart.coe_transferW1p _ _ _ _ _ _ _ x

end FarEndTransferW1p

/-- **The conformal factor of the capped surface at its input end.** Read along the chart `φ'_1`
of the capped surface, the conformal factor `r √ρ` of its cylindrical metric tends to `2π` as the
height `s → ∞`: beyond the height `0` the weight is the cylindrical weight of the pair of pants,
whose conformal factor along the end at `1` tends to `2π`. -/
theorem tendsto_cappedBandChart_scale_mul_sqrt_cappedCylindricalWeight :
    Tendsto (fun ζ ↦ cappedBandChart.scale ζ *
      √(cappedCylindricalWeight (cappedBandChart.chart ζ))) (comap Prod.fst atTop)
        (𝓝 (2 * π)) := by
  refine (tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_of_ne_inf
    (q := one) (by decide)).congr' ?_
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop 0)] with ζ hζ
  rw [cappedBandChart_scale, cappedBandChart_chart, positiveEndBandChart_scale,
    positiveEndBandChart_chart, cappedCylindricalWeight_positiveEndChart (by decide) hζ]

/-! ### Gluing at the input end on `W^{1,p}` -/

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **Gluing a cylinder operator into the input end of an operator on the capped surface, on
`W^{1,p}`.** Let `2 ≤ p < ∞`. Let `D` be a first-order operator on the capped surface `ℂ ∖ {1}`,
realized from `W^{1,p}_0(ℂ ∖ {1}, V)` to `Lᵖ(ℂ ∖ {1}, W)` of the cylindrical metric of the capped
surface through a coefficient field `M` on orthonormal jets, essentially bounded for the area
measure, as for `TauCeti.SymplecticForm.floerConformalW1pOperator`, and let `D_N` be a first-order
operator on the cylinder `ℝ × S¹`, realized from `W^{1,p}(ℝ × S¹, V)` to `Lᵖ` through an
essentially bounded coefficient field `N`. Suppose that their ends match at the end at `1`: read
along the positive end chart `φ'_1` with the `W^{1,p}` jet coefficient of the transfer with the
cutoff `1`, the coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges
to `G(t)` as `s → -∞`, uniformly in `t`. Suppose that `D` and `D_N` have bounded linear right
inverses `Q₁` and `Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀`, every
first-order operator `D'` on the capped surface whose coefficient field `M'` is bounded by `B`, is
within `δ` of `M` where the height `s` of the end at `1` is below `R`, and, read along `φ'_1`, is
within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, has a bounded linear
right inverse `Lᵖ(ℂ ∖ {1}, W) → W^{1,p}_0(ℂ ∖ {1}, V)` of norm at most `C`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing_w1p
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart one (s, t))).comp
      (cappedBandChart.areaTransferCoeff p cappedCylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W p (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p}
    (hQ₁ : ((jetOperator p
      (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) M).comp
        (ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p).subtypeL).comp Q₁ =
          ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ₂ : ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight),
        (positiveEndCoord one z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart one ζ)).comp
            (cappedBandChart.areaTransferCoeff p cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W p (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p,
        ((jetOperator p
          (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) M').comp
            (ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p).subtypeL).comp
              Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le (V := V)
  have ha := cappedBandChart.isLpScale_areaScale isWeight_cappedCylindricalWeight_cappedDomain
    (zero_lt_one.trans_le Fact.out).ne' hpt
  simpa only [cappedBandChart_chart, cappedBandChart_bandCoord, endBandCoord_apply] using
    ha.exists_forall_ge_exists_rightInverse_jetOperator_endGluing
    (Tr := cappedFarEndTransferW1p hp hpt)
    (fun x ↦ by rw [coe_cappedFarEndTransferW1p, ConformalBandChart.areaTransfer_apply,
      ConformalBandChart.areaLpEquiv_def])
    (memLp_areaTransferCoeff_cappedBandChart_endCutoff hp le_rfl)
    (fun ζ ↦ (norm_areaTransferCoeff_cappedBandChart_le hp _ ζ).trans (hτ 1 le_rfl ζ))
    (fun _ hζ ↦ areaTransferCoeff_cappedBandChart_endCutoff_of_add_one_le hζ) hM hN
    (by simpa only [cappedBandChart_chart] using hMG) hNG hQ₁ hQ₂ B

end TauCeti.Floer
