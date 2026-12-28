/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p.ContinuousValue
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# The Sobolev spaces `W^{1,p}` of a PSS plane and their Sobolev embedding

The nonlinear Floer operator of a PSS plane is defined on increments of a map that are continuous,
so that they can be inserted into the nonlinear coefficients `J(u)` and `X_K(u)`; its Sobolev
setting is therefore `W^{1,p}` with `p > 2`, in the metric that is Euclidean near the pole and
cylindrical on the end. In the coordinate `w` of `ℂ` this metric is `ρ |dw|²` for the cylindrical
weight `ρ(w) = (1 + |w|²)⁻¹` (`TauCeti.Floer.PSSPlane.cylindricalWeight`).

This file proves that this weight has bounded geometry
(`TauCeti.Floer.PSSPlane.hasBoundedGeometry_cylindricalWeight`): on the ball of radius
`1 / (4 √(ρ z))` about any point `z`, the weight stays within the factor `4` of `ρ z`. Indeed
`1 / √(ρ z) = √(1 + |w|²)`, and moving `w` by at most half of `√(1 + |w|²)` changes `1 + |w|²` by
at most the factor `4` in either direction. Consequently the Sobolev space
`TauCeti.ConformalSobolev.W1p V univ cylindricalWeight p` of
`TauCeti.Analysis.Sobolev.Conformal.W1p` embeds continuously into the bounded continuous functions
for `2 < p < ∞`, and the value of each of its elements has the continuous representative
`TauCeti.ConformalSobolev.continuousValue p hasBoundedGeometry_cylindricalWeight`
(`TauCeti.ConformalSobolev.fst_ae_eq_continuousValue`). This is the hypothesis under which the
Floer section of a conformal metric, `TauCeti.SymplecticForm.floerConformalSection`, describes the
Floer operator near a map of the plane, with the `W^{1,p}` realization of the linearized operator
(`TauCeti.SymplecticForm.floerConformalW1pOperator`) as its derivative.

Sections of the cylinder are moved into `W^{1,p}` of the plane along the end lift
(`TauCeti.Floer.PSSPlane.endLiftBandChart`) by the `W^{1,p}` transfer
(`TauCeti.ConformalBandChart.transferW1p`). Its jet coefficient is `(r √ρ)^(2/p - 1)` times that of
the `W^{1,2}` transfer, for the weighted conformal scale `r √ρ` of the end lift. Beyond the height
`0` that scale is at least `1`, and below the height `T - 1` the end cutoff at the height `T`
vanishes to first order, so for `p ≥ 2` and `T ≥ 1` the `W^{1,p}` jet coefficient of the transfer
with that cutoff is at most the `W^{1,2}` one
(`TauCeti.Floer.PSSPlane.norm_areaTransferCoeff_endCutoff_le`). With the end cutoff at the height
`1` this gives the **far-end transfer on `W^{1,p}`**
(`TauCeti.Floer.PSSPlane.farEndTransferW1p`), for `2 ≤ p < ∞`. For `p > 2` the far-end transfer of a
section has the values of the section beyond the height `2`
(`TauCeti.Floer.PSSPlane.continuousValue_farEndTransferW1p_realChart`).

Conversely, `Lᵖ` norms of orthonormal jets on the end are read in the end lift
(`TauCeti.ConformalBandChart.eLpNorm_indicator_orthonormalJet_le`). Beyond the height `0` the
weighted conformal scale lies between `1` and `2π`, so beyond a height `T ≥ 0` the
`Lᵖ(ℂ, ρ ds dt)` norm of the orthonormal jet of a map `f` is at most `2π (2π + 2)` times the `Lᵖ`
norm on the strip of the jet of `f ∘ φ` beyond `T`, for `1 ≤ p < ∞`.
Off the disc `|w| ≤ e^{2π T}` a point lies beyond the height `T` of the end
(`TauCeti.Floer.PSSPlane.lt_fst_endLiftCoord_of_exp_lt_norm`), so for `1 ≤ p` the
`Lᵖ(ℂ, ρ ds dt)` norm of a function is at most the sum of its norms on that disc and beyond the
height `T` (`TauCeti.Floer.PSSPlane.eLpNorm_le_indicator_disc_add_indicator_end`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on the Sobolev embedding `W^{1,p} ⊂ C⁰` for `p > 2` on surfaces, and Section 3.1, on Sobolev
  spaces on Riemann surfaces with cylindrical ends.
-/

public section

open Filter Metric Set MeasureTheory Topology
open scoped ENNReal

namespace TauCeti.Floer.PSSPlane

/-- **The cylindrical weight of a PSS plane has bounded geometry**: on the ball of radius
`1 / (4 √(ρ z))` about any point `z` of the plane, the weight `ρ(w) = (1 + |w|²)⁻¹` stays within the
factor `4` of `ρ z`. -/
theorem hasBoundedGeometry_cylindricalWeight :
    ConformalSobolev.HasBoundedGeometry univ cylindricalWeight where
  isWeight := isWeight_cylindricalWeight
  exists_ball := by
    refine ⟨1 / 4, by norm_num, 4, fun z _ y hy ↦ ?_⟩
    set a := ‖Complex.equivRealProdCLM.symm z‖
    set b := ‖Complex.equivRealProdCLM.symm y‖
    set r := (√(cylindricalWeight z))⁻¹
    have hr : r ^ 2 = 1 + a ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (isWeight_cylindricalWeight.pos z (mem_univ z)).le,
        inv_cylindricalWeight]
    -- The complex distance between the two points is at most `r / 2`.
    have hd : ‖Complex.equivRealProdCLM.symm y - Complex.equivRealProdCLM.symm z‖ ≤ r / 2 :=
      (norm_equivRealProdCLM_symm_sub_lt_two_mul_of_mem_ball hy).le.trans_eq (by ring)
    have hba : b ≤ a + r / 2 :=
      (norm_le_norm_add_norm_sub' _ (Complex.equivRealProdCLM.symm z)).trans (by linarith)
    have hab : a ≤ b + r / 2 := by
      refine (norm_le_norm_add_norm_sub' _ (Complex.equivRealProdCLM.symm y)).trans ?_
      rw [norm_sub_rev]
      linarith
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hρy : cylindricalWeight y = (1 + b ^ 2)⁻¹ := cylindricalWeight_apply y
    have hρz : cylindricalWeight z = (1 + a ^ 2)⁻¹ := cylindricalWeight_apply z
    rw [hρy, hρz]
    refine ⟨mem_univ y, ?_, ?_⟩ <;>
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    · -- `a² ≤ (b + r / 2)² ≤ 2 b² + r² / 2 = 2 b² + (1 + a²) / 2`
      nlinarith [mul_self_nonneg (b - r / 2), mul_le_mul hab hab ha (by positivity)]
    · -- `b² ≤ (a + r / 2)² ≤ 2 a² + r² / 2 = 2 a² + (1 + a²) / 2`
      nlinarith [mul_self_nonneg (a - r / 2), mul_le_mul hba hba hb (by positivity)]

/-! ### The far-end transfer on `W^{1,p}` -/

section FarEndTransferW1p

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}

/-- For `p ≥ 2` and `T ≥ 1`, the `W^{1,p}` jet coefficient of the transfer along the end lift with
the end cutoff at the height `T` is at most the jet coefficient of the transfer: beyond the height
`0` the weighted conformal scale `r √ρ` is at least `1`, and below the height `0` the cutoff
vanishes to first order. -/
theorem norm_areaTransferCoeff_endCutoff_le (hp : 2 ≤ p) {T : ℝ} (hT : 1 ≤ T) (ζ : ℝ × ℝ) :
    ‖endLiftBandChart.areaTransferCoeff (V := V) p cylindricalWeight (endCutoff T) ζ‖ ≤
      ‖endLiftBandChart.transferCoeff (V := V) cylindricalWeight (endCutoff T) ζ‖ := by
  rcases le_or_gt 0 ζ.1 with hζ | hζ
  · simpa using endLiftBandChart.norm_areaTransferCoeff_le_mul_norm_transferCoeff hp
      (endCutoff T) one_pos (one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight hζ)
  · rw [ConformalBandChart.areaTransferCoeff_def,
      transferCoeff_endCutoff_of_le_sub_one (by linarith), smul_zero]

/-- For `p ≥ 2`, the `W^{1,p}` jet coefficient of the transfer along the end lift with the end
cutoff at a height `T ≥ 1` is essentially bounded. -/
theorem memLp_areaTransferCoeff_endCutoff (hp : 2 ≤ p) {T : ℝ} (hT : 1 ≤ T) :
    MemLp (endLiftBandChart.areaTransferCoeff (V := V) p cylindricalWeight (endCutoff T)) ∞
      StripSobolev.stripMeasure :=
  (memLp_transferCoeff_endCutoff T).of_le
    (endLiftBandChart.aestronglyMeasurable_areaTransferCoeff isWeight_cylindricalWeight
      (memLp_transferCoeff_endCutoff T).aestronglyMeasurable)
    (ae_of_all _ (norm_areaTransferCoeff_endCutoff_le hp hT))

/-- Beyond the height `T + 1` of the end lift, the `W^{1,p}` jet coefficient of the transfer with
the end cutoff at the height `T` is that of the cutoff `1`. -/
theorem areaTransferCoeff_endCutoff_of_add_one_le {T : ℝ} {ζ : ℝ × ℝ} (hζ : T + 1 ≤ ζ.1) :
    endLiftBandChart.areaTransferCoeff (V := V) p cylindricalWeight (endCutoff T) ζ =
      endLiftBandChart.areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) ζ := by
  rw [ConformalBandChart.areaTransferCoeff_def, ConformalBandChart.areaTransferCoeff_def,
    transferCoeff_endCutoff_of_add_one_le hζ]

variable [Fact (1 ≤ p)]

/-- **The far-end transfer on `W^{1,p}`.** For `2 ≤ p < ∞`, the `W^{1,p}` transfer along the end
lift with the end cutoff at the height `1`, which vanishes below the height `0` of the end lift and
is `1` beyond the height `2`, as a bounded operator from `W^{1,p}` of the cylinder to `W^{1,p}` of
the plane for the cylindrical metric. -/
noncomputable def farEndTransferW1p (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    CylinderSobolev.W1p V p →L[ℝ] ConformalSobolev.W1p V univ cylindricalWeight p :=
  endLiftBandChart.transferW1p isWeight_cylindricalWeight hpt
    (fun _ hξ hξp _ hz ↦ endLiftBandChart_bandCoord ▸
      contDiffAt_comp_endBandCoord hξ hξp (by rwa [endLiftBandChart_center] at hz))
    (contDiff_endCutoff 1)
    (fun z _ _ ↦ mem_univ z) (memLp_areaTransferCoeff_endCutoff hp le_rfl)

/-- As an `Lᵖ` jet, the far-end transfer on `W^{1,p}` is the `W^{1,p}` transfer along the end lift
with the end cutoff at the height `1`. -/
@[simp]
theorem coe_farEndTransferW1p (hp : 2 ≤ p) (hpt : p ≠ ∞) (x : CylinderSobolev.W1p V p) :
    (farEndTransferW1p hp hpt x : Lp (V × V × V) p
        (ConformalSobolev.areaMeasure univ cylindricalWeight)) =
      endLiftBandChart.areaTransfer isWeight_cylindricalWeight hpt (endCutoff 1)
        (x : Lp (V × V × V) p StripSobolev.stripMeasure) :=
  ConformalBandChart.coe_transferW1p _ _ _ _ _ _ _ x

/-- **The value of a far-end transfer.** For `2 < p < ∞`, beyond the height `2` of the end the
continuous representative of the far-end transfer of `x ∈ W^{1,p}(ℝ × S¹, V)`, read in the end lift,
is that of `x`. -/
theorem continuousValue_farEndTransferW1p_realChart [CompleteSpace V] (hp : 2 < p) (hpt : p ≠ ∞)
    (x : CylinderSobolev.W1p V p) {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) :
    ConformalSobolev.continuousValue p hasBoundedGeometry_cylindricalWeight
        (farEndTransferW1p hp.le hpt x) (TauCeti.Complex.realChart positive.cylindricalEndLift ζ) =
      CylinderSobolev.continuousValue p x ζ := by
  have hψ (ξ : ℝ × ℝ → V) (hξ : ContDiff ℝ 2 ξ) (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t))
      (z : ℝ × ℝ) (hz : z ≠ endLiftBandChart.center) :
      ContDiffAt ℝ 2 (ξ ∘ endLiftBandChart.bandCoord) z :=
    endLiftBandChart_bandCoord ▸
      contDiffAt_comp_endBandCoord hξ hξp (by rwa [endLiftBandChart_center] at hz)
  have hx : farEndTransferW1p hp.le hpt x = endLiftBandChart.transferW1p
      isWeight_cylindricalWeight hpt hψ (contDiff_endCutoff 1) (fun z _ _ ↦ mem_univ z)
        (memLp_areaTransferCoeff_endCutoff hp.le le_rfl) x :=
    Subtype.ext (by rw [coe_farEndTransferW1p, ConformalBandChart.coe_transferW1p])
  have h := endLiftBandChart.continuousValue_transferW1p_chart hasBoundedGeometry_cylindricalWeight
    hp hpt hψ (contDiff_endCutoff 1) (fun z _ _ ↦ mem_univ z)
    (memLp_areaTransferCoeff_endCutoff hp.le le_rfl) x ζ
  rw [hx, ← endLiftBandChart_chart, h, endLiftBandChart_chart,
    endCutoff_realChart_positive_eq_one (by linarith), one_smul]

end FarEndTransferW1p

/-! ### Orthonormal jets read in the end lift -/

section EndLift

open TauCeti.StripSobolev (jet stripMeasure)
open TauCeti.ConformalSobolev (orthonormalJet areaMeasure)
open TauCeti.Complex (realChart)
open scoped Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The disc and the end cover the plane**: for `1 ≤ p`, the `Lᵖ(ℂ, ρ ds dt)` norm of a function
`F` is at most the sum of its norms on the disc `|w| ≤ e^{2π T}` and beyond the height `T` of the
end. -/
theorem eLpNorm_le_indicator_disc_add_indicator_end {E : Type*} [NormedAddCommGroup E]
    (F : ℝ × ℝ → E) {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : ℝ) :
    eLpNorm F p (areaMeasure univ cylindricalWeight) ≤
      eLpNorm ({z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T)}.indicator F)
          p (areaMeasure univ cylindricalWeight) +
        eLpNorm ({z : ℝ × ℝ | T < (endLiftCoord z).1}.indicator F) p
          (areaMeasure univ cylindricalWeight) := by
  set K := {z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T)}
  set D := {z : ℝ × ℝ | T < (endLiftCoord z).1}
  have hm (b : Bool) : NullMeasurableSet (cond b K D) (areaMeasure univ cylindricalWeight) := by
    cases b
    · exact (measurableSet_lt measurable_const measurable_endLiftCoord.fst).nullMeasurableSet
    · exact (isCompact_setOf_norm_equivRealProdCLM_symm_le _).isClosed.nullMeasurableSet
  -- Every point of the plane lies on the disc or beyond the height `T` of the end.
  have hcover : ∀ᵐ z ∂areaMeasure univ cylindricalWeight, z ∈ ⋃ b : Bool, cond b K D :=
    .of_forall fun z ↦ by
      by_cases hzK : z ∈ K
      · exact mem_iUnion.2 ⟨true, hzK⟩
      · exact mem_iUnion.2 ⟨false, lt_fst_endLiftCoord_of_exp_lt_norm (not_le.1 hzK)⟩
  simpa only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] using
    eLpNorm_le_sum_eLpNorm_indicator_of_ae_mem_iUnion F Fact.out hm hcover

/-- **Convergence in `Lᵖ` of the plane, from the disc and the end.** For `1 ≤ p`, if the
`Lᵖ(ℂ, ρ ds dt)` norms of functions `F_k` on the disc `|w| ≤ e^{2π T}` and beyond the height `T` of
the end tend to zero, then the `F_k` eventually lie in `Lᵖ(ℂ, ρ ds dt)`, and their norms tend to
zero. -/
theorem eventually_memLp_and_tendsto_eLpNorm_of_tendsto_eLpNorm_indicator {ι E : Type*}
    [NormedAddCommGroup E] {l : Filter ι} {F : ι → ℝ × ℝ → E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    (hdisc : Tendsto (fun k ↦ eLpNorm
      ({z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T)}.indicator (F k)) p
        (areaMeasure univ cylindricalWeight)) l (𝓝 0))
    (hend : Tendsto (fun k ↦ eLpNorm ({z : ℝ × ℝ | T < (endLiftCoord z).1}.indicator (F k)) p
      (areaMeasure univ cylindricalWeight)) l (𝓝 0)) :
    (∀ᶠ k in l, MemLp (F k) p (areaMeasure univ cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm (F k) p (areaMeasure univ cylindricalWeight)) l (𝓝 0) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have htend : Tendsto (fun k ↦ eLpNorm (F k) p (areaMeasure univ cylindricalWeight)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hdisc.add hend) (.of_forall fun _ ↦ bot_le)
      (.of_forall fun k ↦ eLpNorm_le_indicator_disc_add_indicator_end (F k) T)
  refine ⟨?_, htend⟩
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact (memLp_iff_eLpNorm_of_ne_zero hp₀).2 (hk.trans ENNReal.one_lt_top)

end EndLift

end TauCeti.Floer.PSSPlane
