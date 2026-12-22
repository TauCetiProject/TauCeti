/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# The index of a cylinder operator glued into an end of a sphere with moving input ends

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with
nonzero scales `a i`, and an output end at `∞`; the associativity family of the pair-of-pants
product lives on such spheres. At the boundary of its one-dimensional moduli spaces a member breaks
off a Floer cylinder at one of its ends. This file proves that the Fredholm index of the linearized
operators is additive under this degeneration, and identifies the kernel of the glued operator with
the kernels of the pieces.

The setting is that of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing`. The
discs `|w - c i| < |a i| / 2` of the input ends are pairwise disjoint and contained in the disc
`|w| ≤ 2 exp (2π)`. The operator `D` on the sphere minus the centers acts from `W^{1,2}_0` to `L²`
of the cylindrical weight `ρ = TauCeti.Floer.movingEndsWeight c` through an essentially bounded
coefficient field `M`, the operator `D_N` of the cylinder `ℝ × S¹` from `W^{1,2}` to `L²` through
an essentially bounded coefficient field `N`, and their ends match at the end `e`: read along the
chart of `e` (`TauCeti.Floer.movingEndChart`), the coefficient field of `D` converges to `G(t)` as
`s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`. A first-order operator
`D'` on the sphere minus the centers is *glued along the neck `R`* when its coefficient field is
close to `M` below the height `R` of the end `e` and, read along the chart of `e`, to the
translated cylinder field `N(s - 2R, t)` beyond it.

* **Kernels.** For stabilizers `ι₁` and `ι₂`, the sections `ι₁ σ₁` vanishing beyond the height `T`
  of the end `e` and `ι₂ σ₂` for `s < -T`, whose stabilized operators `(ξ, σ) ↦ D ξ + ι₁ σ` and
  `(ξ, σ) ↦ D_N ξ + ι₂ σ` are onto with finite-dimensional kernels `E₁` and `E₂`, the kernel `E'`
  of the stabilized glued operator `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)`
  (`TauCeti.ConformalBandChart.endGluedStabilizer`) has dimension `dim E₁ + dim E₂` for long necks
  (`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_movingEndGluing_eq`). Hence
  the gluing map `E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) along any uniformly
  bounded right inverse is a linear isomorphism
  (`TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective_of_movingEnds`). When `D` and
  `D_N` are onto with finite-dimensional kernels, the kernel of `D'` itself is a copy of
  `ker D × ker D_N`, through the pregluing followed by the projection `p ↦ p - Q (D' p)` along any
  uniformly bounded right inverse `Q` of `D'`, by
  `TauCeti.Floer.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_of_movingEnds`.
* **The index.** If `D` and `D_N` are Fredholm, every operator `D'` glued along a long neck is
  Fredholm with `ind D' = ind D + ind D_N`
  (`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_movingEndGluing_eq`).

The four results are instances of those for a domain with a conformal band chart
(`TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index`), for the chart of the end `e` as a
band chart of the sphere minus the centers (`TauCeti.Floer.movingEndBandChart`) and its far-end
transfer with the cutoff at the height `3` (`TauCeti.Floer.movingEndFarTransfer`). Beyond the
bounds already used for the uniformly bounded right inverses along the glued operators
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing`), they need that
the cylindrical weight is measurable (`TauCeti.Floer.measurable_movingEndsWeight`), that the chart
of the end leaves every compact subset of the sphere minus the centers
(`TauCeti.Floer.exists_forall_le_fst_movingEndBandChart_chart_notMem`), and that the weighted
conformal scale `r √ρ` is at least `1` far out on the end
(`TauCeti.Floer.one_le_movingEndBandChart_scale_mul_sqrt`). They relate the index of the
linearized operator along a member of the associativity family to the index along the member
obtained by gluing a Floer cylinder into one of its ends, so that the index of every sphere with
moving input ends with given asymptotic data follows from one reference computation and the indices
of cylinders, as for the pair of pants
(`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`).

## Main results

* `TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_movingEndGluing_eq`: for long
  necks the kernel of the stabilized glued operator has dimension `dim E₁ + dim E₂`.
* `TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective_of_movingEnds`: for long necks
  the gluing map of the stabilized kernels along a uniformly bounded right inverse is bijective.
* `TauCeti.Floer.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_of_movingEnds`:
  the same without stabilizers, for operators that are onto.
* `TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_movingEndGluing_eq`: an
  operator glued from Fredholm pieces along a long neck is Fredholm, of index `ind D + ind D_N`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends and the additivity of the index.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Chapter 10
  (linear gluing).
-/

public section

open Set Function Filter MeasureTheory Real
open scoped ENNReal

namespace TauCeti.Floer

open StripSobolev Module

variable {ι : Type*} [Fintype ι] {c a : ι → ℂ}
  {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- **The kernel of an operator glued into an end of a sphere with moving input ends.** Let the
discs `|w - c i| < |a i| / 2` of the input ends be pairwise disjoint and contained in the disc
`|w| ≤ 2 exp (2π)`. Let `D` be a first-order operator on the sphere minus the centers `c i`, from
`W^{1,2}_0` to `L²` of the cylindrical weight `TauCeti.Floer.movingEndsWeight c`, with an
essentially bounded coefficient field `M`, and `D_N` a first-order operator on the cylinder
`ℝ × S¹`, from `W^{1,2}` to `L²`, with an essentially bounded coefficient field `N`, whose ends
match at the end `e`: read along the chart of `e`, the coefficient field of `D` converges to `G(t)`
as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`. Let `ι₁` and `ι₂` be
bounded linear maps into `L²`, the sections `ι₁ σ₁` vanishing beyond the height `T` of the end `e`
and the sections `ι₂ σ₂` for `s < -T`, such that the stabilized operators `(ξ, σ) ↦ D ξ + ι₁ σ`
and `(ξ, σ) ↦ D_N ξ + ι₂ σ` have bounded linear right inverses and finite-dimensional kernels `E₁`
and `E₂`.

Then for every bound `B` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every
first-order operator `D'` on the sphere minus the centers whose coefficient field `M'` is bounded
by `B`, is within `δ` of `M` where the height on the end `e` is below `R`, and, read along the
chart of `e`, is within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, the
kernel `E'` of the stabilized operator `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)`
(`TauCeti.ConformalBandChart.endGluedStabilizer`) is finite-dimensional, with
`dim E' = dim E₁ + dim E₂`. -/
theorem exists_forall_ge_finiteDimensional_and_finrank_ker_movingEndGluing_eq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (movingEndChart c a e (s, t))).comp
      ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c) (fun _ ↦ 1)
        (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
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
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B : ℝ) :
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
      FiniteDimensional ℝ (((jetOperator 2
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
        (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c)).subtypeL).coprod
          ((movingEndBandChart c a e fun i _ ↦ ha i).endGluedStabilizer ι₁ ι₂ R)).ker ∧
      finrank ℝ (((jetOperator 2
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
        (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c)).subtypeL).coprod
          ((movingEndBandChart c a e fun i _ ↦ ha i).endGluedStabilizer ι₁ ι₂ R)).ker =
        finrank ℝ (((jetOperator 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
          (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).coprod ι₁).ker +
          finrank ℝ
            (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
              ι₂).ker := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := V) ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hc : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  have hb (z : ℝ × ℝ) : (Φ.bandCoord z).1 = movingEndCoord c a e z :=
    fst_movingEndBandChart_bandCoord e _ z
  simpa only [hc, hb] using
    Φ.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq
      (measurable_movingEndsWeight c) (by rw [hc]; exact contDiff_movingEndChart c a e)
      (fun _ hKU hK ↦ exists_forall_le_fst_movingEndBandChart_chart_notMem e _ hKU hK)
      (coe_movingEndFarTransfer ha hsep hout e)
      (memLp_transferCoeff_movingEndFarCutoff ha hsep hout e) hτ
      (fun _ hζ ↦ transferCoeff_movingEndFarCutoff_of_four_le _ _ hζ)
      (fun _ hζ ↦ by rw [hc]; exact one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith))
      hM hN (by rwa [hc]) hNG (by simpa only [hb] using hι₁) hι₂ hQ₁ hQ₂ B

/-- **The gluing isomorphism of the stabilized kernels at an end of a sphere with moving input
ends.** Under the hypotheses of
`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_movingEndGluing_eq`, for every
bound `B` and every bound `C` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every
operator `D'` glued along the neck `R` as there, with coefficient field bounded by `B`, the gluing
map `E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) along the far-end transfer
`TauCeti.Floer.movingEndFarTransfer`, which preglues and corrects along the range of a right
inverse `Q` of `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)`, is a linear isomorphism whenever `‖Q‖ ≤ C`. -/
theorem exists_forall_ge_forall_endGluingKerMap_bijective_of_movingEnds
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (movingEndChart c a e (s, t))).comp
      ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c) (fun _ ↦ 1)
        (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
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
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B C : ℝ) :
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
      ∀ (Q : Lp W 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
          ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c) × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
          (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).coprod
            ((movingEndBandChart c a e fun i _ ↦ ha i).endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → Function.Bijective
          ((movingEndBandChart c a e fun i _ ↦ ha i).endGluingKerMap
            (movingEndFarTransfer ha hsep hout e) M N hQ) := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := V) ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hc : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  have hb (z : ℝ × ℝ) : (Φ.bandCoord z).1 = movingEndCoord c a e z :=
    fst_movingEndBandChart_bandCoord e _ z
  simpa only [hc, hb] using
    Φ.exists_forall_ge_forall_endGluingKerMap_bijective
      (measurable_movingEndsWeight c) (by rw [hc]; exact contDiff_movingEndChart c a e)
      (fun _ hKU hK ↦ exists_forall_le_fst_movingEndBandChart_chart_notMem e _ hKU hK)
      (coe_movingEndFarTransfer ha hsep hout e)
      (memLp_transferCoeff_movingEndFarCutoff ha hsep hout e) hτ
      (fun _ hζ ↦ transferCoeff_movingEndFarCutoff_of_four_le _ _ hζ)
      (fun _ hζ ↦ by rw [hc]; exact one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith))
      hM hN (by rwa [hc]) hNG
      (by simpa only [hb] using hι₁) hι₂ hQ₁ hQ₂ B C

/-- **The gluing isomorphism of the kernels at an end of a sphere with moving input ends, without
stabilizers.** Let `D` and `D_N` be as in
`TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective_of_movingEnds`, onto with right
inverses `Q₁` and `Q₂` and with finite-dimensional kernels, as for regular pieces. Then for every
bound `B` and every bound `C` there are `δ > 0` and `R₀` such that for every `R ≥ R₀`, every
operator `D'` glued along the neck `R` as there, with coefficient field bounded by `B`, and every
right inverse `Q` of `D'` with `‖Q‖ ≤ C`, the map sending `(ξ₁, ξ₂) ∈ ker D × ker D_N` to
`p - Q (D' p)`, for the pregluing `p = ξ₁ + transfer (β_R ξ₂(· - 2R, ·))`
(`TauCeti.ConformalBandChart.endPreglue` along the far-end transfer
`TauCeti.Floer.movingEndFarTransfer`, with the zero stabilizers on `Unit`), is a bijection onto
`ker D'`. -/
theorem exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_of_movingEnds
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (movingEndChart c a e (s, t))).comp
      ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c) (fun _ ↦ 1)
        (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)}
    (hQ₁ : ((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (B C : ℝ) :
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
      ∀ (Q : Lp W 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) →L[ℝ]
          ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c))
        (hQ : Function.RightInverse Q
          ((jetOperator 2
            (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
            (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
              (movingEndsWeight c)).subtypeL)),
        ‖Q‖ ≤ C →
        Function.Bijective fun k :
            ((jetOperator 2
              (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
              (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
                (movingEndsWeight c)).subtypeL).ker ×
            ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker ↦
          ((jetOperator 2
            (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
            (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
              (movingEndsWeight c)).subtypeL).projKerOfRightInverse Q hQ
              (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
                (movingEndFarTransfer ha hsep hout e) R
                (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := V) ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hc : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  have hb (z : ℝ × ℝ) : (Φ.bandCoord z).1 = movingEndCoord c a e z :=
    fst_movingEndBandChart_bandCoord e _ z
  simpa only [hc, hb] using
    Φ.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective
      (measurable_movingEndsWeight c) (by rw [hc]; exact contDiff_movingEndChart c a e)
      (fun _ hKU hK ↦ exists_forall_le_fst_movingEndBandChart_chart_notMem e _ hKU hK)
      (coe_movingEndFarTransfer ha hsep hout e)
      (memLp_transferCoeff_movingEndFarCutoff ha hsep hout e) hτ
      (fun _ hζ ↦ transferCoeff_movingEndFarCutoff_of_four_le _ _ hζ)
      (fun _ hζ ↦ by rw [hc]; exact one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith))
      hM hN (by rwa [hc]) hNG hQ₁ hQ₂ B C

variable [CompleteSpace V]

/-- **Index additivity for a cylinder glued into an end of a sphere with moving input ends.** Let
the discs `|w - c i| < |a i| / 2` of the input ends be pairwise disjoint and contained in the disc
`|w| ≤ 2 exp (2π)`. Let `D` be a first-order operator on the sphere minus the centers `c i`, from
`W^{1,2}_0` to `L²` of the cylindrical weight `TauCeti.Floer.movingEndsWeight c`, with an
essentially bounded coefficient field `M`, and `D_N` a first-order operator on the cylinder
`ℝ × S¹`, from `W^{1,2}` to `L²`, with an essentially bounded coefficient field `N`, whose ends
match at the end `e`: read along the chart of `e`, the coefficient field of `D` converges to `G(t)`
as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`. Suppose that `D` and
`D_N` are Fredholm.

Then for every bound `B` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every
first-order operator `D'` on the sphere minus the centers whose coefficient field `M'` is bounded
by `B`, is within `δ` of `M` where the height on the end `e` is below `R`, and, read along the
chart of `e`, is within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, `D'`
is Fredholm and `ind D' = ind D + ind D_N`. -/
theorem exists_forall_ge_isFredholm_and_index_jetOperator_movingEndGluing_eq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (movingEndChart c a e (s, t))).comp
      ((movingEndBandChart c a e fun i _ ↦ ha i).transferCoeff (movingEndsWeight c) (fun _ ↦ 1)
        (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2
      (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
      (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c)).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm)
    (B : ℝ) :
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
      ((jetOperator 2
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
        (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c)).subtypeL).IsFredholm ∧
      ((jetOperator 2
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M').comp
          (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c)).subtypeL).index =
        ((jetOperator 2
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) M).comp
            (ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).index +
        ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).index := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := V) ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hc : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  have hb (z : ℝ × ℝ) : (Φ.bandCoord z).1 = movingEndCoord c a e z :=
    fst_movingEndBandChart_bandCoord e _ z
  simpa only [hc, hb] using
    Φ.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq
      (measurable_movingEndsWeight c) (by rw [hc]; exact contDiff_movingEndChart c a e)
      (fun _ hKU hK ↦ exists_forall_le_fst_movingEndBandChart_chart_notMem e _ hKU hK)
      (coe_movingEndFarTransfer ha hsep hout e)
      (memLp_transferCoeff_movingEndFarCutoff ha hsep hout e) hτ
      (fun _ hζ ↦ transferCoeff_movingEndFarCutoff_of_four_le _ _ hζ)
      (fun _ hζ ↦ by rw [hc]; exact one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith))
      hM hN (by rwa [hc]) hNG hD hDN B

end TauCeti.Floer
