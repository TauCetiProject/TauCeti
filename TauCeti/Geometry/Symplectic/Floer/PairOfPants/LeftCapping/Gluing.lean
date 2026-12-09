/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Cylinder

/-!
# Gluing a cylinder operator into the input end of an operator on the capped surface

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, whose domain is the capped surface `ℂ ∖ {1}`
(`TauCeti.Floer.cappedDomain`) with the cylindrical weight `ρ`
(`TauCeti.Floer.cappedCylindricalWeight`). At the boundary of its one-dimensional moduli spaces a
member `u` breaks off a Floer cylinder `v` at the input end at `1`. Gluing reverses the breaking
by a Newton iteration starting from a pre-glued map, whose linear input is a right inverse of the
linearized operator along the pre-glued map, bounded independently of the neck length, and whose
moduli count needs the index of that operator. This file proves both linear statements for
first-order operators on the capped surface into whose input end the operator of a cylinder is
glued.

The operator `D` of the capped surface is realized from `W^{1,2}_0(ℂ ∖ {1}, V)` to
`L²(ℂ ∖ {1}, W)` through an essentially bounded coefficient field `M` on the conformal jets of `ρ`,
as for `TauCeti.SymplecticForm.floerConformalSobolevOperator`, and the operator `D_N` of the
cylinder from `W^{1,2}(ℝ × S¹, V)` to `L²` through an essentially bounded coefficient field `N`
(`TauCeti.jetOperator`). Their ends match: read along the positive end chart `φ'_1` of the end at
`1` (`TauCeti.Floer.positiveEndChart`) with the jet coefficient of the transfer along the band
chart of the capped surface (`TauCeti.ConformalBandChart.transferCoeff` for
`TauCeti.Floer.cappedBandChart`), the coefficient field of `D` converges to `G(t)` as the height
`s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`. A first-order operator
`D'` on the capped surface is *glued along the neck `R`* when its coefficient field is close to
`M` below the height `R` of the end at `1` and, read along `φ'_1`, to the translated cylinder
field `N(s - 2R, t)` beyond it.

* **The far-end transfer.** Sections of the cylinder are moved to the capped surface by the
  transfer along `φ'_1` with the end cutoff of the end at `1` at the height `1`
  (`TauCeti.Floer.endCutoff`), which vanishes below the height `0` and is `1` beyond the height
  `2` (`TauCeti.Floer.cappedFarEndTransfer`). Its jet coefficient is bounded, uniformly in the
  height of the cutoff, since the conformal scale `r = 2π |w - 1|` of the chart satisfies
  `r √ρ ≤ 8π` (`TauCeti.Floer.cappedBandChart_scale_mul_sqrt_le`) and `|w - 1| ‖dβ‖` is bounded
  for the end cutoffs `β` (`TauCeti.Floer.exists_endCutoff_bound`). Beyond the height `2` it is
  the jet coefficient of the transfer with the cutoff `1`
  (`TauCeti.Floer.transferCoeff_cappedBandChart_endCutoff_of_add_one_le`).
* **Right inverses.** If the pieces, or their stabilized operators, have bounded right inverses,
  then so do the glued operators, with a bound independent of `R`
  (`TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_cappedEndGluing`,
  `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing`).
* **The index.** If `D` and `D_N` are Fredholm, every operator glued along a long neck is Fredholm
  with `ind D' = ind D + ind D_N`
  (`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_cappedEndGluing_eq`). Here
  the chart leaves every compact subset of the capped surface as `s → +∞`
  (`TauCeti.Floer.exists_forall_le_abs_cappedBandChart_chart_notMem`) and `r √ρ ≥ 2π`
  (`TauCeti.Floer.two_pi_le_cappedBandChart_scale_mul_sqrt`).

These are the gluing theorems for a cylinder glued into the end of any domain with a conformal band
chart,
`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing` and
`TauCeti.ConformalBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`, for the
band chart `TauCeti.Floer.cappedBandChart`. They are the counterparts for the capped surface
of the gluing theorems at an end of the pair of pants
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`,
`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`) and at the end of a
PSS plane (`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`).

## Main definitions

* `TauCeti.Floer.cappedFarEndTransfer`: the transfer along the chart of the capped surface with
  the end cutoff at the height `1`, from `W^{1,2}` of the cylinder to `W^{1,2}_0(ℂ ∖ {1})`.

## Main results

* `TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_cappedEndGluing`: the
  stabilized operators glued from an operator on the capped surface and a cylinder operator have
  right inverses bounded independently of the neck length.
* `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing`: the same
  without stabilizers, for pieces with right inverses.
* `TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_cappedEndGluing_eq`: an operator
  glued from Fredholm pieces along a long neck is Fredholm, of index `ind D + ind D_N`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator) and Chapter 10 (uniformly bounded right inverses of glued
  Cauchy–Riemann operators).
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.Floer

open StripSobolev

/-! ### The transfer with the end cutoff -/

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The jet coefficients of the transfers along the chart of the capped surface with the end
cutoffs of the end at `1` at the heights `T ≥ 1` are bounded, uniformly in `T`. -/
theorem exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ T, 1 ≤ T → ∀ ζ,
      ‖cappedBandChart.transferCoeff (V := V) cappedCylindricalWeight (endCutoff one T) ζ‖ ≤
        τ := by
  obtain ⟨B, hB0, hB⟩ := exists_endCutoff_bound one
  refine ⟨8 * π + 2 * π * B + 2, by positivity, fun T hT ζ ↦ ?_⟩
  obtain ⟨-, -, hd⟩ :=
    hB T hT _ (equivRealProdCLM_symm_positiveEndChart_ne_endCenter one ζ)
  have hβ : |endCutoff one T (positiveEndChart one ζ)| ≤ 1 :=
    abs_le.2 ⟨by linarith [endCutoff_nonneg one T (positiveEndChart one ζ)],
      endCutoff_le_one one T _⟩
  -- The value term: `r √ρ ≤ 8π` and `|β| ≤ 1`.
  have h₁ : cappedBandChart.scale ζ *
      (√(cappedCylindricalWeight (positiveEndChart one ζ)) *
        |endCutoff one T (positiveEndChart one ζ)|) ≤ 8 * π := by
    have hrρ := cappedBandChart_scale_mul_sqrt_le ζ
    rw [cappedBandChart_chart] at hrρ
    rw [← mul_assoc]
    nlinarith [abs_nonneg (endCutoff one T (positiveEndChart one ζ)),
      mul_nonneg (cappedBandChart.scale_pos ζ).le
        (Real.sqrt_nonneg (cappedCylindricalWeight (positiveEndChart one ζ)))]
  -- The derivative term: `r ‖dβ‖ = 2π |w - 1| ‖dβ‖`.
  have h₂ : cappedBandChart.scale ζ *
      ‖fderiv ℝ (endCutoff one T) (positiveEndChart one ζ)‖ ≤ 2 * π * B := by
    rw [cappedBandChart_scale, positiveEndChartScale_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  refine (cappedBandChart.norm_transferCoeff_le _ _ ζ).trans ?_
  rw [cappedBandChart_chart]
  linarith

/-- The jet coefficient of the transfer along the chart of the capped surface with the end cutoff
of the end at `1` at a height `T ≥ 1` is essentially bounded. -/
theorem memLp_transferCoeff_cappedBandChart_endCutoff {T : ℝ} (hT : 1 ≤ T) :
    MemLp (cappedBandChart.transferCoeff (V := V) cappedCylindricalWeight (endCutoff one T)) ∞
      stripMeasure := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le (V := V)
  have hκ : Continuous fun ζ ↦
      √(cappedCylindricalWeight (cappedBandChart.chart ζ)) *
        endCutoff one T (cappedBandChart.chart ζ) := by
    refine (Real.continuous_sqrt.comp ?_).mul
      ((contDiff_endCutoff one T (n := 0)).continuous.comp cappedBandChart.continuous_chart)
    exact isWeight_cappedCylindricalWeight.continuousOn.comp_continuous
      cappedBandChart.continuous_chart fun ζ ↦ mem_cappedDomain.1 (cappedBandChart_chart_mem ζ)
  exact memLp_top_of_bound
    (cappedBandChart.continuous_transferCoeff (contDiff_endCutoff one T) hκ).aestronglyMeasurable
    τ (ae_of_all _ (hτ T hT))

/-- Beyond the height `T + 1` of the end at `1`, where the end cutoff at the height `T` is `1` to
first order, the transfer along the chart of the capped surface with it has the jet coefficient of
the transfer with the cutoff `1`. -/
theorem transferCoeff_cappedBandChart_endCutoff_of_add_one_le {T : ℝ} {ζ : ℝ × ℝ}
    (hζ : T + 1 ≤ ζ.1) :
    cappedBandChart.transferCoeff (V := V) cappedCylindricalWeight (endCutoff one T) ζ =
      cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ :=
  cappedBandChart.transferCoeff_eq_of_eq_one
    (by rw [cappedBandChart_chart]; exact endCutoff_positiveEndChart_eq_one one hζ)
    (by rw [cappedBandChart_chart]; exact fderiv_endCutoff_positiveEndChart_eq_zero one (.inr hζ))

/-- **The far-end transfer of the capped surface.** The transfer along the chart `φ'_1` of the
capped surface with the end cutoff of the end at `1` at the height `1`, which vanishes below the
height `0` and is `1` beyond the height `2`, as a bounded operator from `W^{1,2}` of the cylinder
to `W^{1,2}_0(ℂ ∖ {1})` for the cylindrical weight of the capped surface
(`TauCeti.ConformalBandChart.transferH1`). -/
def cappedFarEndTransfer :
    CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight :=
  cappedBandChart.transferH1 contDiffAt_comp_cappedBandChart_bandCoord (contDiff_endCutoff one 1)
    (fun _ _ hz ↦ ne_cappedBandChart_center_iff.1 hz)
    (memLp_transferCoeff_cappedBandChart_endCutoff le_rfl)

/-- As an `L²` jet, the far-end transfer of the capped surface is the transfer along its chart with
the end cutoff at the height `1`. -/
@[simp]
theorem coe_cappedFarEndTransfer (x : CylinderSobolev.H1 V) :
    (cappedFarEndTransfer x : Lp (V × V × V) 2 (volume.restrict cappedDomain)) =
      cappedBandChart.transfer cappedCylindricalWeight (endCutoff one 1)
        (x : Lp (V × V × V) 2 stripMeasure) :=
  ConformalBandChart.coe_transferH1 _ _ _ _ _ x

end Transfer

/-! ### Gluing at the input end -/

section Gluing

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- **Gluing a stabilized cylinder operator into the input end of a stabilized operator on the
capped surface.** Let `D` be a first-order operator on the capped surface `ℂ ∖ {1}`, realized from
`W^{1,2}_0(ℂ ∖ {1}, V)` to `L²(ℂ ∖ {1}, W)` through an essentially bounded coefficient field `M` on
the conformal jets of the cylindrical weight `ρ` of the capped surface, and let `D_N` be a
first-order operator on the cylinder `ℝ × S¹` with an essentially bounded coefficient field `N`.
Suppose that their ends match at the end at `1`: read along the positive end chart `φ'_1` with the
jet coefficient of the transfer, the coefficient field of `D` converges to `G(t)` as `s → +∞`, and
`N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`. Let `ι₁ : S₁ → L²(ℂ ∖ {1})` and
`ι₂ : S₂ → L²` be bounded linear maps, the sections `ι₂ σ₂` vanishing for `s < -T`, and suppose
that the stabilized operators `(ξ, σ) ↦ D ξ + ι₁ σ` and `(ξ, σ) ↦ D_N ξ + ι₂ σ` have bounded linear
right inverses `Q₁` and `Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀` and every
first-order operator `D'` on the capped surface whose coefficient field `M'` is bounded by `B`, is
within `δ` of `M` where the height `s` of the end at `1` is below `R`, and, read along `φ'_1`, is
within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, the stabilized
operator `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` with the glued stabilizer
`j_R (σ₁, σ₂) = ι₁ σ₁ + (ι₂ σ₂)(· - 2R, ·)` (`TauCeti.ConformalBandChart.endGluedStabilizer`) has
a bounded linear right inverse of norm at most `C`. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_cappedEndGluing
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict cappedDomain))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart one (s, t))).comp
      (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict cappedDomain)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict cappedDomain) M).comp
      (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).coprod ι₁).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict cappedDomain) →
      (∀ᵐ z ∂(volume.restrict cappedDomain), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict cappedDomain),
        (positiveEndCoord one z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart one ζ)).comp
            (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight × (S₁ × S₂),
        (((jetOperator 2 (volume.restrict cappedDomain) M').comp
          (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).coprod
            (cappedBandChart.endGluedStabilizer ι₁ ι₂ R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le (V := V)
  simpa only [cappedBandChart_chart, cappedBandChart_bandCoord, endBandCoord_apply] using
    cappedBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing
      coe_cappedFarEndTransfer (memLp_transferCoeff_cappedBandChart_endCutoff le_rfl)
      (hτ 1 le_rfl) (fun _ hζ ↦ transferCoeff_cappedBandChart_endCutoff_of_add_one_le hζ) hM hN
      (by simpa only [cappedBandChart_chart] using hMG) hNG hι₂ hQ₁ hQ₂ B

/-- **Gluing a cylinder operator into the input end of an operator on the capped surface.** Let `D`
be a first-order operator on the capped surface `ℂ ∖ {1}`, realized from `W^{1,2}_0(ℂ ∖ {1}, V)` to
`L²(ℂ ∖ {1}, W)` through an essentially bounded coefficient field `M` on the conformal jets of the
cylindrical weight of the capped surface, and let `D_N` be a first-order operator on the cylinder
`ℝ × S¹` with an essentially bounded coefficient field `N`. Suppose that their ends match at the
end at `1`: read along the positive end chart `φ'_1` with the jet coefficient of the transfer, the
coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as
`s → -∞`, uniformly in `t`. Suppose that `D` and `D_N` have bounded linear right inverses `Q₁` and
`Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀`, every
first-order operator `D'` on the capped surface whose coefficient field `M'` is bounded by `B`, is
within `δ` of `M` where the height `s` of the end at `1` is below `R`, and, read along `φ'_1`, is
within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, has a bounded linear
right inverse of norm at most `C`. So the operators obtained by gluing the cylinder into the input
end of the capped surface along a neck of length `2R` have right inverses bounded independently of
`R`. This is the case of zero stabilizers in
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_cappedEndGluing`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict cappedDomain))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart one (s, t))).comp
      (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQ₁ : ((jetOperator 2 (volume.restrict cappedDomain) M).comp
      (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict cappedDomain) →
      (∀ᵐ z ∂(volume.restrict cappedDomain), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict cappedDomain),
        (positiveEndCoord one z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart one ζ)).comp
            (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight,
        ((jetOperator 2 (volume.restrict cappedDomain) M').comp
          (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le (V := V)
  simpa only [cappedBandChart_chart, cappedBandChart_bandCoord, endBandCoord_apply] using
    cappedBandChart.exists_forall_ge_exists_rightInverse_jetOperator_endGluing
      coe_cappedFarEndTransfer (memLp_transferCoeff_cappedBandChart_endCutoff le_rfl)
      (hτ 1 le_rfl) (fun _ hζ ↦ transferCoeff_cappedBandChart_endCutoff_of_add_one_le hζ) hM hN
      (by simpa only [cappedBandChart_chart] using hMG) hNG hQ₁ hQ₂ B

/-- **Index additivity for a cylinder glued into the input end of the capped surface.** Let `D` be
a first-order operator on the capped surface `ℂ ∖ {1}`, from `W^{1,2}_0(ℂ ∖ {1}, V)` to
`L²(ℂ ∖ {1}, W)`, with an essentially bounded coefficient field `M` on the conformal jets of the
cylindrical weight of the capped surface, and `D_N` a first-order operator on the cylinder
`ℝ × S¹`, from `W^{1,2}` to `L²`, with an essentially bounded coefficient field `N`, whose ends
match at the end at `1`: read along the positive end chart `φ'_1` with the jet coefficient of the
transfer, the coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to
`G(t)` as `s → -∞`, uniformly in `t`. Suppose that `D` and `D_N` are Fredholm.

Then for every bound `B` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every
first-order operator `D'` on the capped surface whose coefficient field `M'` is bounded by `B`, is
within `δ` of `M` where the height of the end at `1` is below `R`, and, read along `φ'_1`, is
within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, `D'` is Fredholm and
`ind D' = ind D + ind D_N`. -/
theorem exists_forall_ge_isFredholm_and_index_jetOperator_cappedEndGluing_eq [CompleteSpace V]
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict cappedDomain))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart one (s, t))).comp
      (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2 (volume.restrict cappedDomain) M).comp
      (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict cappedDomain) →
      (∀ᵐ z ∂(volume.restrict cappedDomain), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict cappedDomain),
        (positiveEndCoord one z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart one ζ)).comp
            (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ((jetOperator 2 (volume.restrict cappedDomain) M').comp
        (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).IsFredholm ∧
      ((jetOperator 2 (volume.restrict cappedDomain) M').comp
        (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).index =
        ((jetOperator 2 (volume.restrict cappedDomain) M).comp
          (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).index +
        ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).index := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le (V := V)
  -- The chart leaves every compact subset of the capped surface as `s → +∞`.
  have hφK (K : Set (ℝ × ℝ)) (hKU : K ⊆ cappedDomain) (hK : IsCompact K) :
      ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → cappedBandChart.chart ζ ∉ K := by
    obtain ⟨N, hN⟩ := exists_forall_le_abs_cappedBandChart_chart_notMem hKU hK
    exact ⟨N, fun ζ hζ ↦ hN ζ (hζ.trans (le_abs_self ζ.1))⟩
  -- Along the chart `r √ρ ≥ 2π ≥ 1`.
  have hρ (ζ : ℝ × ℝ) (_ : (2 : ℝ) ≤ ζ.1) :
      1 ≤ cappedBandChart.scale ζ * √(cappedCylindricalWeight (cappedBandChart.chart ζ)) := by
    linarith [two_pi_le_cappedBandChart_scale_mul_sqrt ζ, Real.two_le_pi]
  simpa only [cappedBandChart_chart, cappedBandChart_bandCoord, endBandCoord_apply] using
    cappedBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq (a := 2)
      measurable_cappedCylindricalWeight (cappedBandChart_chart ▸ contDiff_positiveEndChart one 2)
      hφK
      coe_cappedFarEndTransfer (memLp_transferCoeff_cappedBandChart_endCutoff le_rfl)
      (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_cappedBandChart_endCutoff_of_add_one_le (by linarith)) hρ hM hN
      (by simpa only [cappedBandChart_chart] using hMG) hNG hD hDN B

end Gluing

end TauCeti.Floer
