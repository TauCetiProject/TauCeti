/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p

/-!
# Gluing a cylinder operator into the end of a PSS-plane operator

At the ends of the unit families of the pair-of-pants product and at the long-neck end of the
comparison family of multiplicative PSS, a PSS plane `u` breaks off a Floer cylinder `v` at its
end. Gluing reverses the breaking: for every long neck it produces a PSS plane near the broken
configuration, by a Newton iteration starting from the pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`. Its linear input is a right inverse of the
linearized operator along `w_R`, bounded independently of the neck length. This file proves that
estimate for first-order operators on the plane into whose end the operator of a cylinder is
glued.

The operator `D` of the plane is realized from `W^{1,2}(ℂ, V)` to `L²(ℂ, W)` through an essentially
bounded coefficient field `M` on the conformal jets of the cylindrical weight
`TauCeti.Floer.PSSPlane.cylindricalWeight`, as for the linearized operator of a PSS plane
(`TauCeti.SymplecticForm.floerConformalSobolevOperator`), and the operator `D_N` of the cylinder
from `W^{1,2}(ℝ × S¹, V)` to `L²` through an essentially bounded coefficient field `N`
(`TauCeti.jetOperator`). The height of a point `w ≠ 0` of the plane is `log ‖w‖ / 2π`, the first
of its end coordinates (`TauCeti.Floer.PSSPlane.endLiftCoord`). Their ends match: read along the end
lift `φ(s, t) = exp (2π (s + i t))` with the jet coefficient of the transfer
(`TauCeti.ConformalBandChart.transferCoeff` for `TauCeti.Floer.PSSPlane.endLiftBandChart`), the
coefficient field of `D` tends to `G(t)` as `s → +∞`, and `N(s, t)` tends to `G(t)` as `s → -∞`,
uniformly in `t`. Gluing along a neck of length `2R` gives an operator `D'` on the plane whose
coefficient field `M'` is `M` below the height `R` and, read along `φ`, the translate
`N(s - 2R, t)` beyond it. If the pieces, or their stabilized operators, have bounded right
inverses, then so do the glued operators, with a bound independent of `R`
(`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`,
`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`).

These are the gluing estimate for a cylinder glued into the end of a domain with a conformal band
chart,
`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`,
for the end lift as a band chart of the plane and the far-end transfer with the end cutoff at the
height `1` (`TauCeti.Floer.PSSPlane.farEndTransfer`), whose jet coefficient is that of the cutoff
`1` beyond the height `2` (`TauCeti.Floer.PSSPlane.transferCoeff_endCutoff_of_add_one_le`). The
stabilizer of the glued operator is `endLiftBandChart.endGluedStabilizer ι₁ ι₂ R`
(`TauCeti.ConformalBandChart.endGluedStabilizer`).

The same holds on `W^{1,p}`, `2 ≤ p < ∞`, the setting of the Newton iteration for `p > 2`: for `D`
realized from `W^{1,p}(ℂ, V)` to `Lᵖ(ℂ, W)` of the cylindrical metric through a coefficient field
`M` on orthonormal jets (`TauCeti.ConformalSobolev.W1p`), as for
`TauCeti.SymplecticForm.floerConformalW1pOperator`, and `D_N` from `W^{1,p}(ℝ × S¹, V)` to `Lᵖ`,
with the ends compared through the `W^{1,p}` jet coefficient of the transfer
(`TauCeti.ConformalBandChart.areaTransferCoeff`)
(`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p`). This
is the general estimate
`TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`
for the area scale of the cylindrical weight and the far-end transfer on `W^{1,p}`
(`TauCeti.Floer.PSSPlane.farEndTransferW1p`).

## Main results

* `TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`: the
  stabilized operators glued from a plane operator and a cylinder operator have right inverses
  bounded independently of the neck length.
* `TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`: the same
  without stabilizers, for surjective pieces.
* `TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p`: the
  same on `W^{1,p}`, `2 ≤ p < ∞`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on uniformly bounded right inverses of the linearized operators along pre-glued maps.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open TauCeti.Complex (realChart)
open scoped ENNReal Topology

namespace TauCeti.Floer.PSSPlane

open StripSobolev

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- **Gluing a stabilized cylinder operator into the end of a stabilized PSS-plane operator.** Let
`D` be a first-order operator on the plane, realized from `W^{1,2}(ℂ, V)` to `L²(ℂ, W)` through an
essentially bounded coefficient field `M` on the conformal jets of the cylindrical weight, and let
`D_N` be a first-order operator on the cylinder `ℝ × S¹` with an essentially bounded coefficient
field `N`. Suppose that their ends match: read along the end lift `φ(s, t) = exp (2π (s + i t))`,
the coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as
`s → -∞`, uniformly in `t`. Let `ι₁ : S₁ → L²(ℂ)` and `ι₂ : S₂ → L²` be bounded linear maps, the
sections `ι₂ σ₂` vanishing for `s < -T`, and suppose that the stabilized operators
`(ξ, σ) ↦ D ξ + ι₁ σ` and `(ξ, σ) ↦ D_N ξ + ι₂ σ` have bounded linear right inverses `Q₁` and `Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀` and every
first-order operator `D'` on the plane whose coefficient field `M'` is bounded by `B`, is within `δ`
of `M` where the height `log ‖w‖ / 2π` is below `R`, and, read along `φ`, is within `δ` of the
translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, the stabilized operator
`(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` with the glued stabilizer
`j_R (σ₁, σ₂) = ι₁ σ₁ + (ι₂ σ₂)(· - 2R, ·)` (`TauCeti.ConformalBandChart.endGluedStabilizer`)
has a bounded linear right inverse of norm at most `C`. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight × (S₁ × S₂),
        (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
          (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
            (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG hι₂ hQ₁ hQ₂ B

/-- **Gluing a cylinder operator into the end of a PSS-plane operator.** Let `D` be a first-order
operator on the plane, realized from `W^{1,2}(ℂ, V)` to `L²(ℂ, W)` through an essentially bounded
coefficient field `M` on the conformal jets of the cylindrical weight, and let `D_N` be a
first-order operator on the cylinder `ℝ × S¹` with an essentially bounded coefficient field `N`.
Suppose that their ends match: read along the end lift `φ(s, t) = exp (2π (s + i t))`, the
coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as
`s → -∞`, uniformly in `t`. Suppose that `D` and `D_N` have bounded linear right inverses `Q₁` and
`Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀`, every
first-order operator `D'` on the plane whose coefficient field `M'` is bounded by `B`, is within `δ`
of `M` where the height `log ‖w‖ / 2π` is below `R`, and, read along `φ`, is within `δ` of the
translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, has a bounded linear right inverse of
norm at most `C`. So the operators obtained by gluing the cylinder into the end of the plane along a
neck of length `2R` have right inverses bounded independently of `R`. This is the linear estimate
that the Newton iteration gluing a Floer cylinder to the end of a PSS plane needs. The linearized
operator along the pre-glued plane `TauCeti.Floer.PSSPlane.preglueEnd` satisfies these hypotheses on
its coefficient field
(`TauCeti.Floer.PSSPlane.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`), to
which this theorem is applied in the namespace `TauCeti.Floer.PSSPlane`, in
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_endGluing
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQ₁ : ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight,
        ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
          (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_exists_rightInverse_jetOperator_endGluing
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG hQ₁ hQ₂ B

/-- **Gluing a cylinder operator into the end of a PSS-plane operator, on `W^{1,p}`.** Let
`2 ≤ p < ∞`. Let `D` be a first-order operator on the plane, realized from `W^{1,p}(ℂ, V)` to
`Lᵖ(ℂ, W)` of the cylindrical metric through a coefficient field `M` on orthonormal jets,
essentially bounded for the area measure, as for `TauCeti.SymplecticForm.floerConformalW1pOperator`,
and let `D_N` be a first-order operator on the cylinder `ℝ × S¹`, realized from
`W^{1,p}(ℝ × S¹, V)` to `Lᵖ` through an essentially bounded coefficient field `N`. Suppose that
their ends match: read along the end lift `φ(s, t) = exp (2π (s + i t))` with the `W^{1,p}` jet
coefficient of the transfer with the cutoff `1`, the coefficient field of `D` converges to `G(t)`
as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`. Suppose that `D` and
`D_N` have bounded linear right inverses `Q₁` and `Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀`, every
first-order operator `D'` on the plane whose coefficient field `M'` is bounded by `B`, is within `δ`
of `M` where the height `log ‖w‖ / 2π` is below `R`, and, read along `φ`, is within `δ` of the
translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, has a bounded linear right inverse
`Lᵖ(ℂ, W) → W^{1,p}(ℂ, V)` of norm at most `C`. So the operators obtained by gluing the cylinder
into the end of the plane along a neck of length `2R` have right inverses on `W^{1,p}` bounded
independently of `R`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (ConformalSobolev.areaMeasure univ cylindricalWeight))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W p (ConformalSobolev.areaMeasure univ cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V univ cylindricalWeight p}
    (hQ₁ : ((jetOperator p (ConformalSobolev.areaMeasure univ cylindricalWeight) M).comp
      (ConformalSobolev.W1p V univ cylindricalWeight p).subtypeL).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ₂ : ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (ConformalSobolev.areaMeasure univ cylindricalWeight) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure univ cylindricalWeight), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure univ cylindricalWeight),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W p (ConformalSobolev.areaMeasure univ cylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V univ cylindricalWeight p,
        ((jetOperator p (ConformalSobolev.areaMeasure univ cylindricalWeight) M').comp
          (ConformalSobolev.W1p V univ cylindricalWeight p).subtypeL).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  have ha := endLiftBandChart.isLpScale_areaScale isWeight_cylindricalWeight
    (zero_lt_one.trans_le Fact.out).ne' hpt
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    ha.exists_forall_ge_exists_rightInverse_jetOperator_endGluing (Tr := farEndTransferW1p hp hpt)
    (fun x ↦ by rw [coe_farEndTransferW1p, ConformalBandChart.areaTransfer_apply,
      ConformalBandChart.areaLpEquiv_def])
    (memLp_areaTransferCoeff_endCutoff hp le_rfl)
    (fun ζ ↦ (norm_areaTransferCoeff_endCutoff_le hp le_rfl ζ).trans (hτ 1 ζ))
    (fun _ hζ ↦ areaTransferCoeff_endCutoff_of_add_one_le hζ) hM hN
    (by simpa only [endLiftBandChart_chart] using hMG) hNG hQ₁ hQ₂ B

end TauCeti.Floer.PSSPlane
