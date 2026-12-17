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
moduli count needs the index of that operator and the identification of its kernel. This file
proves these linear statements for first-order operators on the capped surface into whose input
end the operator of a cylinder is glued.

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
* **The kernel.** If `D` and `D_N` have bounded right inverses and finite-dimensional kernels, then
  for every long neck and every right inverse `Q` of a glued operator `D'` of bounded norm, the
  pregluing of the kernels of `D` and `D_N` followed by the projection `p ↦ p - Q (D' p)` is a
  bijection `ker D × ker D_N ≃ ker D'`
  (`exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_cappedEndGluing`, in the
  namespace `TauCeti.Floer`).
* **The index.** If `D` and `D_N` are Fredholm, every operator glued along a long neck is Fredholm
  with `ind D' = ind D + ind D_N`
  (`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_cappedEndGluing_eq`). Here
  the chart leaves every compact subset of the capped surface as `s → +∞`
  (`TauCeti.Floer.exists_forall_le_fst_cappedBandChart_chart_notMem`) and `r √ρ ≥ 1`
  (`TauCeti.Floer.one_le_cappedBandChart_scale_mul_sqrt`).

These are the gluing theorems for a cylinder glued into the end of any domain with a conformal band
chart,
`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing` and
`TauCeti.ConformalBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`, for the
band chart `TauCeti.Floer.cappedBandChart`. They are the counterparts for the capped surface
of the gluing theorems at an end of the pair of pants
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`,
`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`) and at the end of a
PSS plane (`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`).

## Main results

* `TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_cappedEndGluing`: the
  stabilized operators glued from an operator on the capped surface and a cylinder operator have
  right inverses bounded independently of the neck length.
* `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing`: the same
  without stabilizers, for pieces with right inverses.
* `TauCeti.Floer.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_cappedEndGluing`
  : the kernel of an operator glued from onto pieces along a long neck is glued from their kernels.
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

/-- **The gluing isomorphism of the kernels at the input end of the capped surface.** Let `D` and
`D_N` be as in `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing`,
onto with right inverses `Q₁` and `Q₂` and with finite-dimensional kernels, as for regular pieces.
Then for every bound `B` and every bound `C` there are `δ > 0` and `R₀` such that for every
`R ≥ R₀`, every operator `D'` glued along the neck `R` as there, with coefficient field bounded by
`B`, and every right inverse `Q` of `D'` with `‖Q‖ ≤ C`, the map sending
`(ξ₁, ξ₂) ∈ ker D × ker D_N` to `p - Q (D' p)`, for the pregluing
`p = ξ₁ + transfer (β_R ξ₂(· - 2R, ·))` (`TauCeti.ConformalBandChart.endPreglue` along the far-end
transfer `TauCeti.Floer.cappedFarEndTransfer`, with the zero stabilizers on `Unit`), is a bijection
onto `ker D'`. -/
theorem exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_cappedEndGluing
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
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict cappedDomain) M).comp
      (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict cappedDomain) →
      (∀ᵐ z ∂(volume.restrict cappedDomain), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict cappedDomain),
        (positiveEndCoord one z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart one ζ)).comp
            (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight)
        (hQ : Function.RightInverse Q
          ((jetOperator 2 (volume.restrict cappedDomain) M').comp
          (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL)),
        ‖Q‖ ≤ C →
        Function.Bijective fun k :
            ((jetOperator 2 (volume.restrict cappedDomain) M).comp
            (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).ker ×
            ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker ↦
          ((jetOperator 2 (volume.restrict cappedDomain) M').comp
            (ConformalSobolev.H1 V cappedDomain
              cappedCylindricalWeight).subtypeL).projKerOfRightInverse Q hQ
              (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) cappedFarEndTransfer R
                (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le (V := V)
  simpa only [cappedBandChart_chart, cappedBandChart_bandCoord, endBandCoord_apply] using
    cappedBandChart.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective (a := 2)
      measurable_cappedCylindricalWeight (cappedBandChart_chart ▸ contDiff_positiveEndChart one 2)
      (fun _ ↦ exists_forall_le_fst_cappedBandChart_chart_notMem) coe_cappedFarEndTransfer
      (memLp_transferCoeff_cappedBandChart_endCutoff le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_cappedBandChart_endCutoff_of_add_one_le (by linarith))
      (fun ζ _ ↦ one_le_cappedBandChart_scale_mul_sqrt ζ) hM hN
      (by simpa only [cappedBandChart_chart] using hMG) hNG hQ₁ hQ₂ B C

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
  simpa only [cappedBandChart_chart, cappedBandChart_bandCoord, endBandCoord_apply] using
    cappedBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq (a := 2)
      measurable_cappedCylindricalWeight (cappedBandChart_chart ▸ contDiff_positiveEndChart one 2)
      (fun _ ↦ exists_forall_le_fst_cappedBandChart_chart_notMem) coe_cappedFarEndTransfer
      (memLp_transferCoeff_cappedBandChart_endCutoff le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_cappedBandChart_endCutoff_of_add_one_le (by linarith))
      (fun ζ _ ↦ one_le_cappedBandChart_scale_mul_sqrt ζ) hM hN
      (by simpa only [cappedBandChart_chart] using hMG) hNG hD hDN B

end Gluing

end TauCeti.Floer
