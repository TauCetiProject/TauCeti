/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.DetLine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing

/-!
# The determinant line of a cylinder operator glued into an end of a sphere with moving input ends

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with
nonzero scales `a i`, and an output end at `∞`; the associativity family of the pair-of-pants
product lives on such spheres. Its moduli spaces are oriented through the determinant lines of
their linearized operators, and at the boundary of a one-dimensional moduli space, where a member
breaks off a Floer cylinder at one of its ends, the orientation of the glued solutions must be the
product of the orientations of the pieces. The isomorphism of determinant lines behind that
product,

`det D ⊗ det D_N ≃ det D'`,

is the gluing isomorphism `TauCeti.ConformalBandChart.endGluingDetLineEquiv` of the chart of the
end `e` as a band chart of the sphere minus the centers (`TauCeti.Floer.movingEndBandChart`),
along the far-end transfer `TauCeti.Floer.movingEndFarTransfer`. This file proves that for long
necks the orientation it transports depends neither on the right inverse nor on the stabilizers,
as instances of the band-chart results
`TauCeti.ConformalBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul` and
`ConformalBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers`,
stated with the end coordinates `TauCeti.Floer.movingEndChart` and `TauCeti.Floer.movingEndCoord`.
The setting and the hypotheses on the chart and the transfer are those of the gluing of kernels at
an end (`TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective_of_movingEnds`). These
are the counterparts for spheres with moving input ends of the statements for the pair of pants
(`TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul`).

## Main results

* `TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_movingEnds`:
  for long necks, any two right inverses of norm at most a given bound give gluing isomorphisms
  differing by a positive factor.
* `exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers_of_movingEnds`,
  in the namespace `TauCeti.Floer`: for long necks, the gluing isomorphisms of any two choices of
  stabilizers differ by a positive factor.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing, stabilization and determinant line bundles).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
-/

public section

open Set Filter MeasureTheory Real
open scoped ENNReal

namespace TauCeti.Floer

open StripSobolev ContinuousLinearMap

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

-- The theorems below take their parameters as binders rather than from `variable`: the check for
-- unused section variables walks the whole proof term once per section variable, without sharing,
-- which on gluing proofs of this kind takes minutes.

/-- **For long necks the glued orientation at an end of a sphere with moving input ends does not
depend on the right inverse.** Let the discs `|w - c i| < |a i| / 2` of the input ends be pairwise
disjoint and contained in the disc `|w| ≤ 2 exp (2π)`. Let `D` be a first-order operator on the
sphere minus the centers `c i`, from `W^{1,2}_0` to `L²` of the cylindrical weight
`TauCeti.Floer.movingEndsWeight c`, and `D_N` one on the cylinder, with essentially bounded
coefficient fields whose ends match at the end `e`, and let `ι₁`, `ι₂` be finite-dimensional
stabilizers supported away from the glued ends, such that the stabilized operators have bounded
right inverses. Fix bounds `B` and `C`. Then there are `δ > 0` and `R₀` such that for every
`R ≥ R₀`, every operator `D'` glued from `D` and `D_N` along the neck `R` up to `δ` with
coefficient field bounded by `B`, and any two right inverses `Q`, `Q'` of the stabilized operator
`A'` of norm at most `C`, the gluing maps along `Q` and `Q'` are isomorphisms `E₁ × E₂ ≃ E'`, and
the gluing isomorphisms `det D ⊗ det D_N ≃ det D'` that they induce differ by a positive
factor. -/
theorem exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_movingEnds
    {ι : Type*} [Fintype ι] {c a : ι → ℂ}
    {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
    [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂] {M N : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι)
    (hM : MemLp M ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    (hN : MemLp N ∞ stripMeasure) {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (movingEndChart c a e (s, t))).comp
      ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c) (fun _ ↦ 1)
        (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1)) {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
      T < movingEndCoord c a e z → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) × S₁}
    (hQ₁ : (((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).coprod ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _) (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →
      (∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
        movingEndCoord c a e z < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (movingEndChart c a e ζ)).comp
            ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c)
              (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q Q' : Lp W 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
          ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c) × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
          (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).coprod
            ((movingEndBandChart c a e fun i _ ↦ ha i).endGluedStabilizer ι₁ ι₂ R)))
        (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
          (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).coprod
            ((movingEndBandChart c a e fun i _ ↦ ha i).endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
          ∃ (h : Function.Bijective ((movingEndBandChart c a e fun i _ ↦ ha i).endGluingKerMap
              (movingEndFarTransfer ha hsep hout e) M N hQ))
            (h' : Function.Bijective ((movingEndBandChart c a e fun i _ ↦ ha i).endGluingKerMap
              (movingEndFarTransfer ha hsep hout e) M N hQ'))
            (c' : ℝ), 0 < c' ∧
            ∀ (hA₁ : Function.Surjective (((jetOperator 2
                (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
                (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
                  (movingEndsWeight c)).subtypeL).coprod ι₁))
              (hA₂ : Function.Surjective
                (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
              t, (movingEndBandChart c a e fun i _ ↦ ha i).endGluingDetLineEquiv hQ' hA₁ hA₂ h' t =
                c' • (movingEndBandChart c a e fun i _ ↦ ha i).endGluingDetLineEquiv hQ hA₁ hA₂ h
                  t := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := V) ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hc : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  have hb (z : ℝ × ℝ) : (Φ.bandCoord z).1 = movingEndCoord c a e z :=
    fst_movingEndBandChart_bandCoord e _ z
  simpa only [hc, hb] using
    Φ.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul
      (measurable_movingEndsWeight c) (by rw [hc]; exact contDiff_movingEndChart c a e)
      (fun _ hKU hK ↦ exists_forall_le_fst_movingEndBandChart_chart_notMem e _ hKU hK)
      (coe_movingEndFarTransfer ha hsep hout e)
      (memLp_transferCoeff_movingEndFarCutoff ha hsep hout e) hτ
      (fun _ hζ ↦ transferCoeff_movingEndFarCutoff_of_four_le _ _ hζ)
      (fun _ hζ ↦ by rw [hc]; exact one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith))
      hM hN (by rwa [hc]) hNG (by simpa only [hb] using hι₁) hι₂ hQ₁ hQ₂ B C

/-- **For long necks the glued orientation at an end of a sphere with moving input ends does not
depend on the stabilizers.** In the setting of
`TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_movingEnds`,
let `(ι₁, ι₂)` and `(ι₁', ι₂')` be two choices of finite-dimensional stabilizers supported away
from the glued ends, each making the stabilized pieces onto with bounded right inverses. Fix bounds
`B` and `C`. Then there are `δ > 0` and `R₀` such that for every `R ≥ R₀`, every operator `D'`
glued along the neck `R` up to `δ` with coefficient field bounded by `B`, and any right inverses
`Q` and `Q'` of norm at most `C` of `D'` stabilized by the glued stabilizers of the first and of
the second choice, the gluing maps along `Q` and `Q'` are isomorphisms, and the gluing
isomorphisms `det D ⊗ det D_N ≃ det D'` that they induce differ by a positive factor. So the
orientation of `det D'` glued from orientations of `det D` and `det D_N` depends neither on the
stabilizers nor on the right inverses. -/
theorem exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers_of_movingEnds
    {ι : Type*} [Fintype ι] {c a : ι → ℂ}
    {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
    [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂] {M N : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {S₁' S₂' : Type*} [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁']
    [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] [FiniteDimensional ℝ S₁'] [FiniteDimensional ℝ S₂']
    {ι₁' : S₁' →L[ℝ] Lp W 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})}
    {ι₂' : S₂' →L[ℝ] Lp W 2 stripMeasure}
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι)
    (hM : MemLp M ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    (hN : MemLp N ∞ stripMeasure) {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (movingEndChart c a e (s, t))).comp
      ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c) (fun _ ↦ 1)
        (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1)) {T T' : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
      T < movingEndCoord c a e z → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hι₁' : ∀ σ, ∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
      T' < movingEndCoord c a e z → ι₁' σ z = 0)
    (hι₂' : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T' → ι₂' σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) × S₁}
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    {Q₁' : Lp W 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) × S₁'}
    {Q₂' : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂'}
    (hQ₁ : (((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).coprod ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    (hQ₁' : (((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).coprod ι₁').comp Q₁' = ContinuousLinearMap.id ℝ _)
    (hQ₂' : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
      ι₂').comp Q₂' = ContinuousLinearMap.id ℝ _) (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →
      (∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}),
        movingEndCoord c a e z < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (movingEndChart c a e ζ)).comp
            ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c)
              (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
          ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c) × (S₁ × S₂))
        (Q' : Lp W 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
          ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c) × (S₁' × S₂'))
        (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
          (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).coprod
            ((movingEndBandChart c a e fun i _ ↦ ha i).endGluedStabilizer ι₁ ι₂ R)))
        (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
          (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).coprod
            ((movingEndBandChart c a e fun i _ ↦ ha i).endGluedStabilizer ι₁' ι₂' R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
          ∃ (h : Function.Bijective ((movingEndBandChart c a e fun i _ ↦ ha i).endGluingKerMap
              (movingEndFarTransfer ha hsep hout e) M N hQ))
            (h' : Function.Bijective ((movingEndBandChart c a e fun i _ ↦ ha i).endGluingKerMap
              (movingEndFarTransfer ha hsep hout e) M N hQ'))
            (c' : ℝ), 0 < c' ∧
            ∀ (hA₁ : Function.Surjective (((jetOperator 2
                (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
                (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
                  (movingEndsWeight c)).subtypeL).coprod ι₁))
              (hA₂ : Function.Surjective
                (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
              (hA₁' : Function.Surjective (((jetOperator 2
                (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
                (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
                  (movingEndsWeight c)).subtypeL).coprod ι₁'))
              (hA₂' : Function.Surjective
                (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂'))
              t, (movingEndBandChart c a e fun i _ ↦ ha i).endGluingDetLineEquiv hQ' hA₁' hA₂' h'
                  t =
                c' • (movingEndBandChart c a e fun i _ ↦ ha i).endGluingDetLineEquiv hQ hA₁ hA₂ h
                  t := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := V) ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hc : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  have hb (z : ℝ × ℝ) : (Φ.bandCoord z).1 = movingEndCoord c a e z :=
    fst_movingEndBandChart_bandCoord e _ z
  simpa only [hc, hb] using
    Φ.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers
      (measurable_movingEndsWeight c) (by rw [hc]; exact contDiff_movingEndChart c a e)
      (fun _ hKU hK ↦ exists_forall_le_fst_movingEndBandChart_chart_notMem e _ hKU hK)
      (coe_movingEndFarTransfer ha hsep hout e)
      (memLp_transferCoeff_movingEndFarCutoff ha hsep hout e) hτ
      (fun _ hζ ↦ transferCoeff_movingEndFarCutoff_of_four_le _ _ hζ)
      (fun _ hζ ↦ by rw [hc]; exact one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith))
      hM hN (by rwa [hc]) hNG (by simpa only [hb] using hι₁) hι₂ (by simpa only [hb] using hι₁')
      hι₂' hQ₁ hQ₂ hQ₁' hQ₂' B C

end TauCeti.Floer
