/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.DetLine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Kernel
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction

/-!
# The determinant line of a cylinder operator glued into an end of a pair-of-pants operator

The moduli spaces of Floer pairs of pants are oriented through the determinant lines of their
linearized operators, and at the boundary of a one-dimensional moduli space, where a pair of pants
breaks off a Floer cylinder at one of its ends, the orientation of the glued solutions must be the
product of the orientations of the pieces. The isomorphism of determinant lines behind that product,

`det D ⊗ det D_N ≃ det D'`,

is the gluing isomorphism `TauCeti.ConformalBandChart.endGluingDetLineEquiv` of the end chart
`TauCeti.Floer.positiveEndBandChart q` of the end `q` of the pair of pants `S = ℂ ∖ {0, 1}`, along
the far-end transfer `TauCeti.Floer.farEndTransfer q`. This file proves that for long necks the
orientation it transports depends neither on the right inverse nor on the stabilizers, as
instances of the band-chart results
`TauCeti.ConformalBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul` and
`ConformalBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers`,
stated with the end coordinates `TauCeti.Floer.positiveEndChart q` and
`TauCeti.Floer.positiveEndCoord q`.

## Main results

* `TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul`: for long necks,
  any two right inverses of norm at most a given bound give gluing isomorphisms differing by a
  positive factor.
* `TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers`:
  for long necks, the gluing isomorphisms of any two choices of stabilizers differ by a positive
  factor.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing, stabilization and determinant line bundles).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

open Set Filter MeasureTheory TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.Floer

open StripSobolev ContinuousLinearMap

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

-- The theorems below take their parameters as binders rather than from `variable`: the check for
-- unused section variables walks the whole proof term once per section variable, without sharing,
-- which on these proofs took minutes.

/-- **For long necks the glued orientation at an end does not depend on the right inverse.** Let
`D` be a first-order operator on the pair of pants and `D_N` one on the cylinder, with essentially
bounded coefficient fields whose ends match at the end `q`, and let `ι₁`, `ι₂` be finite-dimensional
stabilizers supported away from the glued ends, such that the stabilized operators have bounded
right inverses. Fix bounds `B` and `C`. Then there are `δ > 0` and `R₀` such that for every
`R ≥ R₀`, every operator `D'` glued from `D` and `D_N` along the neck `R` up to `δ` with
coefficient field bounded by `B`, and any two right inverses `Q`, `Q'` of the stabilized operator
`A'` of norm at most `C`, the gluing maps along `Q` and `Q'` are isomorphisms `E₁ × E₂ ≃ E'`, and
the gluing isomorphisms `det D ⊗ det D_N ≃ det D'` that they induce differ by a positive
factor. -/
theorem exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul
    {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
    [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂] {M N : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (q : Puncture)
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal)) (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1)) {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _) (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q Q' : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
        (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
          ∃ (h : Function.Bijective
              ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ))
            (h' : Function.Bijective
              ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ'))
            (c : ℝ), 0 < c ∧
            ∀ (hA₁ : Function.Surjective (((jetOperator 2
                (volume.restrict thricePuncturedSphereReal) M).comp
                  (ConformalSobolev.H1 V thricePuncturedSphereReal
                    cylindricalWeight).subtypeL).coprod ι₁))
              (hA₂ : Function.Surjective
                (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
              t, (positiveEndBandChart q).endGluingDetLineEquiv hQ' hA₁ hA₂ h' t =
                c • (positiveEndBandChart q).endGluingDetLineEquiv hQ hA₁ hA₂ h t := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  have hb : endBandCoord q =
      fun z ↦ ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2) :=
    funext (endBandCoord_apply q)
  have h :=
    (positiveEndBandChart q).exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul
      measurable_cylindricalWeight (contDiff_positiveEndBandChart_chart q)
      (fun _ hKS hK ↦ exists_forall_le_fst_positiveEndBandChart_chart_notMem q hKS hK)
      (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun ζ _ ↦ by linarith [Real.two_le_pi,
        two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ]) hM hN
      (by simpa only [positiveEndBandChart_chart] using hMG) hNG
      (by simpa only [positiveEndBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂ hQ₁ hQ₂ B C
  rw [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, hb] at h
  exact h

/-- **For long necks the glued orientation at an end does not depend on the stabilizers.** In the
setting of `TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul`, let
`(ι₁, ι₂)` and `(ι₁', ι₂')` be two choices of finite-dimensional stabilizers supported away from
the glued ends, each making the stabilized pieces onto with bounded right inverses. Fix bounds `B`
and `C`. Then there are `δ > 0` and `R₀` such that for every `R ≥ R₀`, every operator `D'` glued
along the neck `R` up to `δ` with coefficient field bounded by `B`, and any right inverses `Q` and
`Q'` of norm at most `C` of `D'` stabilized by the glued stabilizers of the first and of the
second choice, the gluing maps along `Q` and `Q'` are isomorphisms, and the gluing isomorphisms
`det D ⊗ det D_N ≃ det D'` that they induce differ by a positive factor. So the orientation of
`det D'` glued from orientations of `det D` and `det D_N` depends neither on the stabilizers nor on
the right inverses. -/
theorem exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers
    {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
    [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂] {M N : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {S₁' S₂' : Type*} [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁']
    [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] [FiniteDimensional ℝ S₁'] [FiniteDimensional ℝ S₂']
    {ι₁' : S₁' →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂' : S₂' →L[ℝ] Lp W 2 stripMeasure}
    (q : Puncture) (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    (hN : MemLp N ∞ stripMeasure) {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1)) {T T' : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hι₁' : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T' < (positiveEndCoord q z).1 → ι₁' σ z = 0)
    (hι₂' : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T' → ι₂' σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    {Q₁' : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁'}
    {Q₂' : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂'}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    (hQ₁' : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁').comp Q₁' = ContinuousLinearMap.id ℝ _)
    (hQ₂' : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
      ι₂').comp Q₂' = ContinuousLinearMap.id ℝ _) (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂))
        (Q' : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁' × S₂'))
        (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
        (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁' ι₂' R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
          ∃ (h : Function.Bijective
              ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ))
            (h' : Function.Bijective
              ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ'))
            (c : ℝ), 0 < c ∧
            ∀ (hA₁ : Function.Surjective (((jetOperator 2
                (volume.restrict thricePuncturedSphereReal) M).comp
                  (ConformalSobolev.H1 V thricePuncturedSphereReal
                    cylindricalWeight).subtypeL).coprod ι₁))
              (hA₂ : Function.Surjective
                (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
              (hA₁' : Function.Surjective (((jetOperator 2
                (volume.restrict thricePuncturedSphereReal) M).comp
                  (ConformalSobolev.H1 V thricePuncturedSphereReal
                    cylindricalWeight).subtypeL).coprod ι₁'))
              (hA₂' : Function.Surjective
                (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂'))
              t, (positiveEndBandChart q).endGluingDetLineEquiv hQ' hA₁' hA₂' h' t =
                c • (positiveEndBandChart q).endGluingDetLineEquiv hQ hA₁ hA₂ h t := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  have hb : endBandCoord q =
      fun z ↦ ((positiveEndCoord q z).1, Int.fract (positiveEndCoord q z).2) :=
    funext (endBandCoord_apply q)
  have h :=
    (positiveEndBandChart q)
      |>.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers
      measurable_cylindricalWeight (contDiff_positiveEndBandChart_chart q)
      (fun _ hKS hK ↦ exists_forall_le_fst_positiveEndBandChart_chart_notMem q hKS hK)
      (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun ζ _ ↦ by linarith [Real.two_le_pi,
        two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ]) hM hN
      (by simpa only [positiveEndBandChart_chart] using hMG) hNG
      (by simpa only [positiveEndBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂
      (by simpa only [positiveEndBandChart_bandCoord, endBandCoord_apply] using hι₁') hι₂'
      hQ₁ hQ₂ hQ₁' hQ₂' B C
  rw [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, hb] at h
  exact h

end TauCeti.Floer
