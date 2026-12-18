/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.OutputCoefficient
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p.Convergence
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# Uniformly bounded right inverses on `W^{1,p}` on the capped surface at its recentred output end

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c`,
`0 ≤ c ≤ 1`, on the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), with the cylindrical
weight `ρ` of the capped surface (`TauCeti.Floer.cappedCylindricalWeight`). Its one-dimensional
moduli spaces break off Floer cylinders at the output end recentred at `c`, read in the chart
`ζ ↦ φ'_∞(ζ) + (c, 0)` (`TauCeti.Floer.cappedOutputBandChart`). Let `u` solve the Floer equation of
data which far out there are the pair-of-pants datum, converging along the recentred output end to
an orbit `x`, and let `v` be a Floer cylinder breaking off there. Gluing the broken configuration
starts from the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end
(`TauCeti.Floer.preglueAffineEnd`). The Newton iteration that corrects `w_R` to a solution works on
`W^{1,p}`, `p > 2`, and takes as its hypothesis a right inverse of the linearized operator
`D_{w_R} : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ ds dt)` of the cylindrical metric
(`TauCeti.SymplecticForm.floerConformalW1pOperator`) whose norm does not depend on `R`.

This file proves that if the realizations `D_u : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ ds dt)` and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then so does `D_{w_R}` for every large
`R`, with a bound independent of `R`, for `2 ≤ p < ∞` (in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedDomain`).
It is the `W^{1,p}` counterpart of the right inverses on `W^{1,2}` there, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.OutputCoefficient`, the
counterpart at the recentred output end of the right inverses on `W^{1,p}` at the input end of
the capped surface,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_cappedDomain`, and
the capped-surface counterpart of the right inverses on `W^{1,p}` at the recentred output end of the
pair of pants, `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd`,
all in the same namespace.

* **The far-end transfer on `W^{1,p}`.** Beyond the height `0` of the recentred output end the
  conformal factor `r √ρ` of the metric read in the chart is at least `π`
  (`TauCeti.Floer.pi_le_cappedOutputBandChart_scale_mul_sqrt`), and below it the end cutoff at the
  height `1` moved by `(c, 0)` vanishes to first order. So for `p ≥ 2` the `W^{1,p}` jet
  coefficient of the transfer with that cutoff is at most the jet coefficient of the `W^{1,2}`
  transfer (`TauCeti.Floer.norm_areaTransferCoeff_cappedOutputBandChart_endCutoff_le`), and the
  `W^{1,p}` transfer along the recentred chart is a far-end transfer
  (`TauCeti.Floer.cappedOutputFarEndTransferW1p`), the counterpart of
  `TauCeti.Floer.cappedOutputFarEndTransfer` on `W^{1,2}`.
* **The conformal factor far out.** Beyond the height `0` of the recentred output end the weight of
  the capped surface is that of the pair of pants, so `r √ρ` tends to `2π √2`, its limit along the
  recentred output end of the pair of pants
  (`TauCeti.Floer.tendsto_cappedOutputBandChart_scale_mul_sqrt_cappedCylindricalWeight`).
* **The coefficient fields.** The coefficient field along `w_R` is glued from those of `D_u` and of
  the rotated operator of `D_v`, compared through the jet coefficient of the `W^{1,2}` transfer
  along the recentred chart (in the namespace `TauCeti.SymplecticForm`,
  `exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain`).
  The `W^{1,p}` jet coefficient is that one times `(r √ρ) ^ (2 / p - 1)`, so through it the fields
  are glued from that of `D_u` and `(2π √2) ^ (2 / p - 1)` times the rotated field of `D_v`
  (`TauCeti.ConformalBandChart.tendstoUniformlyOn_comp_areaTransferCoeff`,
  `TauCeti.ConformalBandChart.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le`),
  and the linear gluing estimate on `W^{1,p}` at the recentred output end of the capped surface
  applies
  (`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedOutputEndGluing_w1p`).
  That estimate is the linear gluing estimate for an `Lᵖ` scale (in the namespace
  `TauCeti.ConformalBandChart.IsLpScale`,
  `exists_forall_ge_exists_rightInverse_jetOperator_endGluing`) for the area scale of the recentred
  chart and the far-end transfer on `W^{1,p}`.

## Main definitions

* `TauCeti.Floer.cappedOutputFarEndTransferW1p`: the transfer along the recentred output end chart
  of the capped surface with the end cutoff at the height `1`, from `W^{1,p}` of the cylinder to
  `W^{1,p}_0(ℂ ∖ {1})`.

## Main results

* `TauCeti.Floer.tendsto_cappedOutputBandChart_scale_mul_sqrt_cappedCylindricalWeight`: the
  conformal factor of the capped surface read along its recentred output end chart tends to
  `2π √2`.
* `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedOutputEndGluing_w1p`:
  operators glued from an operator on the capped surface and a cylinder operator at the recentred
  output end have right inverses on `W^{1,p}` bounded independently of the neck length.
* `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedDomain`
  (in the namespace `TauCeti.SymplecticForm`): the linearized operators along the capped surface
  pre-glued at its recentred output end have right inverses on `W^{1,p}` bounded independently of
  the gluing parameter.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Real

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

open StripSobolev

/-! ### The far-end transfer on `W^{1,p}` along the recentred output end -/

section FarEndTransferW1p

variable {p : ℝ≥0∞} {c : ℝ}

/-- For `p ≥ 2` and `0 ≤ c ≤ 1`, the `W^{1,p}` jet coefficient of the transfer along the recentred
output end chart of the capped surface, with the end cutoff of the output end at the height `1`
moved by `(c, 0)`, is at most the jet coefficient of the transfer: where the cutoff does not vanish
to first order, the conformal factor of the cylindrical metric read in the chart is at least `π`. -/
theorem norm_areaTransferCoeff_cappedOutputBandChart_endCutoff_le (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hp : 2 ≤ p) (ζ : ℝ × ℝ) :
    ‖(cappedOutputBandChart c).areaTransferCoeff (V := V) p cappedCylindricalWeight
        (fun z ↦ endCutoff inf 1 (z - (c, 0))) ζ‖ ≤
      ‖(cappedOutputBandChart c).transferCoeff (V := V) cappedCylindricalWeight
        (fun z ↦ endCutoff inf 1 (z - (c, 0))) ζ‖ := by
  rcases le_or_gt 0 ζ.1 with hζ | hζ
  · have h := (cappedOutputBandChart c).norm_areaTransferCoeff_le_mul_norm_transferCoeff (V := V)
      hp (fun z ↦ endCutoff inf 1 (z - (c, 0))) one_pos
      ((by linarith [Real.two_le_pi] : (1 : ℝ) ≤ π).trans
        (pi_le_cappedOutputBandChart_scale_mul_sqrt hc₀ hc₁ hζ))
    rwa [Real.one_rpow, one_mul] at h
  · -- Below the height `0` the cutoff and its derivative vanish, and so does the coefficient.
    have h0 : (cappedOutputBandChart c).transferCoeff (V := V) cappedCylindricalWeight
        (fun z ↦ endCutoff inf 1 (z - (c, 0))) ζ = 0 := by
      refine (cappedOutputBandChart c).transferCoeff_eq_zero_of_eq_zero ?_ ?_
      · simp only [cappedOutputBandChart_chart, add_sub_cancel_right]
        exact endCutoff_positiveEndChart_eq_zero inf (by linarith)
      · rw [fderiv_comp_sub]
        simp only [cappedOutputBandChart_chart, add_sub_cancel_right]
        exact fderiv_endCutoff_positiveEndChart_eq_zero inf (.inl (by linarith))
    rw [ConformalBandChart.areaTransferCoeff_def, h0, smul_zero]

/-- For `p ≥ 2` and `0 ≤ c ≤ 1`, the `W^{1,p}` jet coefficient of the transfer along the recentred
output end chart of the capped surface, with the end cutoff of the output end at the height `1`
moved by `(c, 0)`, is essentially bounded. -/
theorem memLp_areaTransferCoeff_cappedOutputBandChart_endCutoff (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hp : 2 ≤ p) :
    MemLp ((cappedOutputBandChart c).areaTransferCoeff (V := V) p cappedCylindricalWeight
      fun z ↦ endCutoff inf 1 (z - (c, 0))) ∞ stripMeasure := by
  obtain ⟨τ, -, hτ⟩ :=
    exists_forall_norm_transferCoeff_cappedOutputBandChart_endCutoff_le (V := V) hc₀ hc₁
  exact memLp_top_of_bound
    ((cappedOutputBandChart c).aestronglyMeasurable_areaTransferCoeff
      hasBoundedGeometry_cappedCylindricalWeight.isWeight
      (memLp_transferCoeff_cappedOutputBandChart_endCutoff hc₀ hc₁ le_rfl).aestronglyMeasurable) τ
    (.of_forall fun ζ ↦ (norm_areaTransferCoeff_cappedOutputBandChart_endCutoff_le hc₀ hc₁ hp
      ζ).trans (hτ 1 le_rfl ζ))

/-- Beyond the height `2` of the recentred output end, the `W^{1,p}` jet coefficient of the
transfer along the recentred chart of the capped surface with the end cutoff at the height `1`
moved by `(c, 0)` is that of the cutoff `1`. -/
theorem areaTransferCoeff_cappedOutputBandChart_endCutoff_of_two_le {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) :
    (cappedOutputBandChart c).areaTransferCoeff (V := V) p cappedCylindricalWeight
        (fun z ↦ endCutoff inf 1 (z - (c, 0))) ζ =
      (cappedOutputBandChart c).areaTransferCoeff p cappedCylindricalWeight (fun _ ↦ 1) ζ := by
  rw [ConformalBandChart.areaTransferCoeff_def, ConformalBandChart.areaTransferCoeff_def,
    transferCoeff_cappedOutputBandChart_endCutoff_of_add_one_le (by linarith)]

variable [Fact (1 ≤ p)]

/-- **The far-end transfer on `W^{1,p}` along the recentred output end of the capped surface.**
For `0 ≤ c ≤ 1` and `2 ≤ p < ∞`, the `W^{1,p}` transfer `W^{1,p}(ℝ × S¹) → W^{1,p}_0(ℂ ∖ {1})`
for the cylindrical metric of the capped surface along the recentred output end chart
`ζ ↦ φ'_∞(ζ) + (c, 0)`, with the end cutoff of the output end at the height `1` moved by
`(c, 0)`, which vanishes below the height `0` of the recentred end and is `1` beyond its height
`2`. It is the counterpart on `W^{1,p}` of `TauCeti.Floer.cappedOutputFarEndTransfer`. -/
noncomputable def cappedOutputFarEndTransferW1p (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hp : 2 ≤ p)
    (hpt : p ≠ ∞) :
    CylinderSobolev.W1p V p →L[ℝ]
      ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p :=
  (cappedOutputBandChart c).transferW1p hasBoundedGeometry_cappedCylindricalWeight.isWeight hpt
    contDiffAt_comp_cappedOutputBandChart_bandCoord
    ((contDiff_endCutoff inf 1).comp (contDiff_id.sub contDiff_const))
    (fun _ hz hzc ↦ mem_cappedDomain_of_mem_tsupport_endCutoff_sub hc₀ hc₁ le_rfl hz hzc)
    (memLp_areaTransferCoeff_cappedOutputBandChart_endCutoff hc₀ hc₁ hp)

/-- As an `Lᵖ` jet, the far-end transfer on `W^{1,p}` along the recentred output end of the capped
surface is the `W^{1,p}` transfer along its chart with the end cutoff at the height `1` moved by
`(c, 0)`. -/
@[simp]
theorem coe_cappedOutputFarEndTransferW1p (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hp : 2 ≤ p)
    (hpt : p ≠ ∞) (x : CylinderSobolev.W1p V p) :
    (cappedOutputFarEndTransferW1p hc₀ hc₁ hp hpt x : Lp (V × V × V) p
        (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight)) =
      (cappedOutputBandChart c).areaTransfer hasBoundedGeometry_cappedCylindricalWeight.isWeight hpt
        (fun z ↦ endCutoff inf 1 (z - (c, 0))) (x : Lp (V × V × V) p stripMeasure) :=
  ConformalBandChart.coe_transferW1p _ _ _ _ _ _ _ x

end FarEndTransferW1p

/-- **The conformal factor of the capped surface at its recentred output end.** For `0 ≤ c ≤ 1`,
read along the recentred output end chart `ζ ↦ φ'_∞(ζ) + (c, 0)` of the capped surface, the
conformal factor `r √ρ` of its cylindrical metric tends to `2π √2` as the height `s → ∞`: beyond
the height `0` the weight is the cylindrical weight of the pair of pants, whose conformal factor
along the recentred output end tends to `2π √2`. -/
theorem tendsto_cappedOutputBandChart_scale_mul_sqrt_cappedCylindricalWeight {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) :
    Tendsto (fun ζ ↦ (cappedOutputBandChart c).scale ζ *
      √(cappedCylindricalWeight ((cappedOutputBandChart c).chart ζ))) (comap Prod.fst atTop)
        (𝓝 (2 * π * √2)) := by
  refine (tendsto_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight c).congr' ?_
  filter_upwards [preimage_mem_comap (Ici_mem_atTop 0)] with ζ hζ
  rw [cappedOutputBandChart_scale, cappedOutputBandChart_chart, ConformalBandChart.translate_scale,
    positiveEndBandChart_scale, positiveEndBandChart_translate_chart,
    cappedCylindricalWeight_positiveEndChart_inf_add hc₀ hc₁ hζ]

/-! ### Gluing a cylinder operator into the recentred output end on `W^{1,p}` -/

/-- **Gluing a cylinder operator into the recentred output end of an operator on the capped surface,
on `W^{1,p}`.** Let `0 ≤ c ≤ 1` and `2 ≤ p < ∞`. Let `D` be a first-order operator on the capped
surface `ℂ ∖ {1}`, realized from `W^{1,p}_0(ℂ ∖ {1}, V)` to `Lᵖ(ℂ ∖ {1}, W)` of the cylindrical
metric of the capped surface through a coefficient field `M` on orthonormal jets, essentially
bounded for the area measure, as for `TauCeti.SymplecticForm.floerConformalW1pOperator`, and let
`D_N` be a first-order operator on the cylinder `ℝ × S¹`, realized from `W^{1,p}(ℝ × S¹, V)` to
`Lᵖ` through an essentially bounded coefficient field `N`. Suppose that their ends match at the
output end recentred at `c`: read along the chart `ζ ↦ φ'_∞(ζ) + (c, 0)` with the `W^{1,p}` jet
coefficient of the transfer with the cutoff `1`, the coefficient field of `D` converges to `G(t)` as
`s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`. Suppose that `D` and
`D_N` have bounded linear right inverses `Q₁` and `Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀`, every
first-order operator `D'` on the capped surface whose coefficient field `M'` is bounded by `B`, is
within `δ` of `M` where the height `s` of the recentred output end is below `R`, and, read along
its chart, is within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, has a
bounded linear right inverse `Lᵖ(ℂ ∖ {1}, W) → W^{1,p}_0(ℂ ∖ {1}, V)` of norm at most `C`. This is
the `W^{1,p}` counterpart of
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedOutputEndGluing`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_cappedOutputEndGluing_w1p
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart inf (s, t) + (c, 0))).comp
      ((cappedOutputBandChart c).areaTransferCoeff p cappedCylindricalWeight (fun _ ↦ 1) (s, t)))
        G atTop (Icc 0 1))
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
        (positiveEndCoord inf (z - (c, 0))).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart inf ζ + (c, 0))).comp
            ((cappedOutputBandChart c).areaTransferCoeff p cappedCylindricalWeight (fun _ ↦ 1)
              ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W p (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p,
        ((jetOperator p
          (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) M').comp
            (ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p).subtypeL).comp
              Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ :=
    exists_forall_norm_transferCoeff_cappedOutputBandChart_endCutoff_le (V := V) hc₀ hc₁
  have ha := (cappedOutputBandChart c).isLpScale_areaScale
    hasBoundedGeometry_cappedCylindricalWeight.isWeight
    (zero_lt_one.trans_le Fact.out).ne' hpt
  simpa only [cappedOutputBandChart_chart, cappedOutputBandChart_bandCoord, endBandCoord_apply]
    using ha.exists_forall_ge_exists_rightInverse_jetOperator_endGluing
      (Tr := cappedOutputFarEndTransferW1p hc₀ hc₁ hp hpt)
      (fun x ↦ by rw [coe_cappedOutputFarEndTransferW1p, ConformalBandChart.areaTransfer_apply,
        ConformalBandChart.areaLpEquiv_def])
      (memLp_areaTransferCoeff_cappedOutputBandChart_endCutoff hc₀ hc₁ hp)
      (fun ζ ↦ (norm_areaTransferCoeff_cappedOutputBandChart_endCutoff_le hc₀ hc₁ hp ζ).trans
        (hτ 1 le_rfl ζ))
      (fun _ hζ ↦ areaTransferCoeff_cappedOutputBandChart_endCutoff_of_two_le hζ) hM hN
      (by simpa only [cappedOutputBandChart_chart] using hMG) hNG hQ₁ hQ₂ B

end Floer

namespace SymplecticForm

open Floer ContinuousLinearMap

variable [FiniteDimensional ℝ V]

/-- **Uniformly bounded right inverses on `W^{1,p}` on the capped surface pre-glued at its
recentred output end.** Let `2 ≤ p < ∞`. Under the hypotheses of
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain`, if
the linearized operators `D_u : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ ds dt)` of the cylindrical
metric of the capped surface and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then
there is a constant `C₁` such that for every large gluing parameter `R` the linearized operator
`D_{w_R} : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ ds dt)` along the map
`w_R = TauCeti.Floer.preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end has a
right inverse of norm at most `C₁`. For `p > 2` these are the right inverses that the Newton
iteration of gluing at the recentred output end of the capped surface takes as its hypothesis. -/
theorem
exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedDomain
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict cappedDomain))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p
        (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p,
      (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ C₁ := by
  obtain ⟨-, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain ω
      hH hHs hc₀ hc₁ hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux'
      hvx' hdvx' hM
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJe hv hvB
  have hNB := norm_endModelRotation_comp_floerJetCoeff_le ω (q := inf) hvB
  have hac := ConformalSobolev.areaMeasure_absolutelyContinuous (U := cappedDomain)
    (ρ := cappedCylindricalWeight)
  -- The conformal factor `r √ρ` tends to `2π √2` along the recentred end, so the `W^{1,p}` jet
  -- coefficient of the transfer is eventually close to `l = (2π √2) ^ (2 / p - 1)` times that of
  -- the `W^{1,2}` one.
  have hlim := tendsto_cappedOutputBandChart_scale_mul_sqrt_cappedCylindricalWeight hc₀ hc₁
  have hl : (0 : ℝ) < 2 * π * √2 := by positivity
  set l := (2 * π * √2) ^ (2 / p.toReal - 1)
  -- The limit of the coefficient fields is bounded on `[0, 1]`, as a uniform limit of the bounded
  -- rotated field.
  have hGB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := le_of_tendsto
    ((continuous_norm.tendsto _).comp (hNG.tendsto_at ht)) (.of_forall fun s ↦ hNB (s, t))
  have hMG' := (cappedOutputBandChart c).tendstoUniformlyOn_comp_areaTransferCoeff (p := p) hl
    hlim hGB (by simpa only [cappedOutputBandChart_chart] using hMG)
  simp only [cappedOutputBandChart_chart] at hMG'
  -- The linear gluing estimate on `W^{1,p}` at the recentred end, with the cylinder piece `l`
  -- times the rotated field.
  obtain ⟨Q₂, hQ₂⟩ := exists_jetOperator_smul_endModelRotation_comp_floerJetCoeff_comp_eq_id ω inf
    (Hv := fun p ↦ positiveEndHamiltonian H inf p.2)
    ((contDiff_uncurry_positiveEndHamiltonian hHs).comp ((contDiff_fst.snd).prodMk contDiff_snd))
    hJe hv hvB (Real.rpow_pos_of_pos hl _).ne' hQv
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ :=
    exists_forall_ge_exists_rightInverse_jetOperator_cappedOutputEndGluing_w1p hc₀ hc₁ hp hpt
      (hM.mono_ac_top hac) ((hRot.const_smul l).clm_comp ∞ hFv) hMG'
      (((uniformContinuous_const_smul l).comp_tendstoUniformlyOn hNG).congr
        (.of_forall fun s t _ ↦ by simp [smul_comp]))
      (Q₁ := Qu) (by rwa [floerConformalW1pOperator_def] at hQu) hQ₂ B
  -- Far out, fields within `η` of the rotated field through the `W^{1,2}` jet coefficient are
  -- within `δ` of `l` times it through the `W^{1,p}` jet coefficient.
  obtain ⟨η, hη, S, hS⟩ :=
    (cappedOutputBandChart c).exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le
      (p := p) (V := V) (W := V) hl hlim (fun _ ↦ 1) ((1 + Bv) * Bv) hδ
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued (min η δ) (lt_min hη hδ), eventually_ge_atTop R₀, eventually_ge_atTop S]
    with R ⟨hM', hM'B, hcore, hend⟩ hR hRS
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ (hM'.mono_ac_top hac) (hac.ae_le hM'B)
    (hac.ae_le (hcore.mono fun z h hz ↦ (h hz).trans (min_le_right _ _)))
    (hend.mono fun ζ h hζ ↦ by
      rw [Pi.smul_apply, smul_comp]
      exact hS ζ (hRS.trans hζ) _ _ (hNB _) ((h hζ).trans (min_le_left _ _)))
  exact ⟨Q, by rwa [floerConformalW1pOperator_def], hQn⟩

end SymplecticForm

end TauCeti
