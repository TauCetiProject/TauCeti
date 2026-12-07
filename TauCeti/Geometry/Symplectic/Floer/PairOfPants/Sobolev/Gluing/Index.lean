/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Kernel
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Cut
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Stabilizer
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The index of a cylinder operator glued into an end of a pair-of-pants operator

At the boundary of a one-dimensional moduli space of Floer pairs of pants, a pair of pants breaks
off a Floer cylinder at one of its three ends. This file proves that the Fredholm index of the
linearized operators is additive under this degeneration: gluing the operator of a cylinder into an
end of the operator of a pair of pants along a long neck adds the indices.

The setting is that of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing`. The operator
`D` of the pair of pants `S = ℂ ∖ {0, 1}` acts from `W^{1,2}_0(S, V)` to `L²(S, W)` through an
essentially bounded coefficient field `M`, the operator `D_N` of the cylinder `ℝ × S¹` from
`W^{1,2}` to `L²` through an essentially bounded coefficient field `N`, and their ends match at the
end `q`: read along the positive end chart `φ'_q`, the coefficient field of `D` converges to `G(t)`
as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`. A first-order operator
`D'` on `S` is *glued along the neck `R`* when its coefficient field is close to `M` below the
height `R` of the end `q` and, read along `φ'_q`, to the translated cylinder field `N(s - 2R, t)`
beyond it.

* **Kernels.** For stabilizers `ι₁ : S₁ → L²(S)` and `ι₂ : S₂ → L²`, the sections `ι₁ σ₁`
  vanishing beyond the height `T` of the end `q` and `ι₂ σ₂` for `s < -T`, whose stabilized
  operators `(ξ, σ) ↦ D ξ + ι₁ σ` and `(ξ, σ) ↦ D_N ξ + ι₂ σ` are onto with finite-dimensional
  kernels `E₁` and `E₂`, the kernel `E'` of the stabilized glued operator
  `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` (`TauCeti.ConformalBandChart.endGluedStabilizer`) has
  dimension `dim E₁ + dim E₂` for long necks
  (`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`). This combines
  the lower bound from pregluing
  (`TauCeti.Floer.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`) with the upper
  bound from cutting
  (`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`). Hence the
  gluing map `E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) along any uniformly
  bounded right inverse is a linear isomorphism
  (`TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective`). When `D` and `D_N` are onto
  with finite-dimensional kernels, the zero stabilizers on `Unit` can be used, and the kernel of
  `D'` itself is a copy of `ker D × ker D_N`, through the pregluing followed by the projection
  `p ↦ p - Q (D' p)` along any uniformly bounded right inverse `Q` of `D'`
  (`TauCeti.Floer.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective`).
* **The index.** If `D` and `D_N` are Fredholm, stabilizers as above exist (in the namespace
  `TauCeti.Floer`,
  `exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm`), so every
  operator `D'` glued along a long neck is Fredholm with `ind D' = ind D + ind D_N`
  (`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`). The index is
  read off as `ind = dim E - dim Λ` from a surjective stabilization by a space `Λ` of parameters
  (`ContinuousLinearMap.index_eq_finrank_ker_coprod_sub_of_surjective`), with `Λ = S₁ × S₂` for the
  glued operator
  (`ContinuousLinearMap.isFredholm_and_index_eq_add_of_surjective_coprod`).

The kernel count, the bijectivity of the gluing map and the index additivity are the cases of the
positive end chart `TauCeti.Floer.positiveEndBandChart` of the band-chart statements
`TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`,
`TauCeti.ConformalBandChart.exists_forall_ge_forall_endGluingKerMap_bijective` and
`TauCeti.ConformalBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`.

This is the analogue, for a cylinder glued into an end of the pair of pants, of the additivity of
the index for two operators glued along a long neck over the strip
(`TauCeti.StripSobolev.exists_forall_ge_isFredholm_and_index_jetOperator_gluedCoeff_eq`). It
relates the index of the linearized operator along a pair of pants to the index along the pair of
pants obtained by gluing a Floer cylinder into one of its ends, so that the index of every pair of
pants with given asymptotic data follows from one reference computation and the indices of
cylinders.

## Main results

* `TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`: for long necks
  the kernel of the stabilized glued operator has dimension `dim E₁ + dim E₂`.
* `TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective`: for long necks the gluing map
  of the stabilized kernels along a uniformly bounded right inverse is bijective.
* `TauCeti.Floer.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective`: the same
  without stabilizers, for operators that are onto.
* `TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`: an operator glued
  from Fredholm pieces along a long neck is Fredholm, of index `ind D + ind D_N`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator) and Chapter 10 (linear gluing, and the kernel of the glued
  operator through pregluing and cutting).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants and the additivity of
  the index.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.Floer

open StripSobolev Module

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- **The kernel of an operator glued into an end of the pair of pants.** Let `D` be a first-order
operator on the pair of pants `S = ℂ ∖ {0, 1}`, from `W^{1,2}_0(S, V)` to `L²(S, W)`, with an
essentially bounded coefficient field `M`, and `D_N` a first-order operator on the cylinder
`ℝ × S¹`, from `W^{1,2}` to `L²`, with an essentially bounded coefficient field `N`, whose ends
match at the end `q`: read along the positive end chart `φ'_q`, the coefficient field of `D`
converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`.
Let `ι₁ : S₁ → L²(S)` and `ι₂ : S₂ → L²` be bounded linear maps, the sections `ι₁ σ₁` vanishing
beyond the height `T` of the end `q` and the sections `ι₂ σ₂` for `s < -T`, such that the stabilized
operators `(ξ, σ) ↦ D ξ + ι₁ σ` and `(ξ, σ) ↦ D_N ξ + ι₂ σ` have bounded linear right inverses and
finite-dimensional kernels `E₁` and `E₂`.

Then for every bound `B` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every
first-order operator `D'` on `S` whose coefficient field `M'` is bounded by `B`, is within `δ` of
`M` where the height on the end `q` is below `R`, and, read along `φ'_q`, is within `δ` of the
translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, the kernel `E'` of the stabilized
operator `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)`
(`TauCeti.ConformalBandChart.endGluedStabilizer`) is finite-dimensional, with
`dim E' = dim E₁ + dim E₂`. -/
theorem exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq (q : Puncture)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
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
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      FiniteDimensional ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)).ker ∧
      finrank ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)).ker =
        finrank ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
            ι₁).ker +
          finrank ℝ
            (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
              ι₂).ker := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    (positiveEndBandChart q).exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq
      measurable_cylindricalWeight (contDiff_positiveEndBandChart_chart q)
      (fun _ hKS hK ↦ (exists_forall_le_abs_positiveEndBandChart_chart_notMem q hKS hK).imp
        fun _ hN ζ hζ ↦ hN ζ (hζ.trans (le_abs_self _)))
      (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun ζ _ ↦ by linarith [Real.two_le_pi,
        two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ]) hM hN
      (by simpa only [positiveEndBandChart_chart] using hMG) hNG
      (by simpa only [positiveEndBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂ hQ₁ hQ₂
      B

/-- **The gluing isomorphism of the stabilized kernels at an end.** Under the hypotheses of
`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`, for every bound `B`
and every bound `C` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every operator `D'`
glued along the neck `R` as there, with coefficient field bounded by `B`, the gluing map
`E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) along the far-end transfer
`TauCeti.Floer.farEndTransfer`, which preglues and corrects along the range of a right inverse
`Q` of `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)`, is a linear isomorphism whenever `‖Q‖ ≤ C`. Right
inverses bounded independently of `R` exist
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`). -/
theorem exists_forall_ge_forall_endGluingKerMap_bijective (q : Puncture)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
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
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B C : ℝ) :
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
        (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → Function.Bijective
          ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ) := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    (positiveEndBandChart q).exists_forall_ge_forall_endGluingKerMap_bijective
      measurable_cylindricalWeight (contDiff_positiveEndBandChart_chart q)
      (fun _ hKS hK ↦ (exists_forall_le_abs_positiveEndBandChart_chart_notMem q hKS hK).imp
        fun _ hN ζ hζ ↦ hN ζ (hζ.trans (le_abs_self _)))
      (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun ζ _ ↦ by linarith [Real.two_le_pi,
        two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ]) hM hN
      (by simpa only [positiveEndBandChart_chart] using hMG) hNG
      (by simpa only [positiveEndBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂ hQ₁ hQ₂
      B C

omit [CompleteSpace W] in
/-- With the zero stabilizers on `Unit`, the gluing map of the stabilized kernels at an end is a
bijection exactly when the pregluing followed by the projection `p ↦ p - Q (D' p)`, from
`ker D × ker D_N` to `ker D'`, is one: an element `(ξ, ())` lies in a stabilized kernel exactly when
`ξ` lies in the kernel, and the gluing map reads the projection on the first component. -/
theorem bijective_endGluingKerMap_iff_bijective_projKerOfRightInverse_endPreglue (q : Puncture)
    (R : ℝ) {M N M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    {Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q
      ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL))
    (hQ' : Function.RightInverse (Q.prod (0 : _ →L[ℝ] Unit × Unit))
      (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ((positiveEndBandChart q).endGluedStabilizer
            (0 : Unit →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal))
            (0 : Unit →L[ℝ] Lp W 2 stripMeasure) R))) :
    Function.Bijective
        ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ') ↔
      Function.Bijective fun k :
          ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker ×
          ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker ↦
        ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal
            cylindricalWeight).subtypeL).projKerOfRightInverse Q hQ
            (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
              (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  -- On the first component, the stabilized gluing map is the map of the statement.
  have hcoe : ∀ (k₁ : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
      (k₂ : CylinderSobolev.H1 V) h₁ h₂,
      ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ'
        (⟨(k₁, ()), h₁⟩, ⟨(k₂, ()), h₂⟩) :
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (Unit × Unit)).1 =
      ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal
          cylindricalWeight).subtypeL).projKerOfRightInverse Q hQ
          (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
            ((k₁, ()), (k₂, ()))).1 := by
    intro k₁ k₂ h₁ h₂
    rw [ConformalBandChart.coe_endGluingKerMap_apply,
      ContinuousLinearMap.coe_projKerOfRightInverse_apply]
    simp
  -- An element `(ξ, ())` lies in a stabilized kernel exactly when `ξ` lies in the kernel, so the
  -- stabilized gluing map is a bijection exactly when the map of the statement is.
  refine ⟨fun hG ↦ ⟨fun k k' hkk' ↦ ?_, fun ⟨η, hη⟩ ↦ ?_⟩,
    fun h ↦ ⟨fun a b hab ↦ ?_, fun ⟨⟨η, σ⟩, hη⟩ ↦ ?_⟩⟩
  · have h := @hG.1 (⟨((k.1 : _), ()), ContinuousLinearMap.mem_ker_coprod_zero_iff.2 k.1.property⟩,
        ⟨((k.2 : _), ()), ContinuousLinearMap.mem_ker_coprod_zero_iff.2 k.2.property⟩)
      (⟨((k'.1 : _), ()), ContinuousLinearMap.mem_ker_coprod_zero_iff.2 k'.1.property⟩,
        ⟨((k'.2 : _), ()), ContinuousLinearMap.mem_ker_coprod_zero_iff.2 k'.2.property⟩)
      (Subtype.ext (Prod.ext ((hcoe _ _ _ _).trans ((congrArg Subtype.val hkk').trans
        (hcoe _ _ _ _).symm)) (Subsingleton.elim _ _)))
    exact Prod.ext (Subtype.ext (congrArg (fun w ↦ w.1.val.1) h))
      (Subtype.ext (congrArg (fun w ↦ w.2.val.1) h))
  · obtain ⟨⟨⟨⟨a₁, ⟨⟩⟩, ha₁⟩, ⟨⟨a₂, ⟨⟩⟩, ha₂⟩⟩, ha⟩ := hG.2 ⟨(η, ((), ())), by
      rw [ConformalBandChart.endGluedStabilizer_zero]
      exact ContinuousLinearMap.mem_ker_coprod_zero_iff.2 hη⟩
    exact ⟨(⟨a₁, ContinuousLinearMap.mem_ker_coprod_zero_iff.1 ha₁⟩,
        ⟨a₂, ContinuousLinearMap.mem_ker_coprod_zero_iff.1 ha₂⟩),
      Subtype.ext ((hcoe _ _ ha₁ ha₂).symm.trans (congrArg (fun w ↦ w.val.1) ha))⟩
  · obtain ⟨⟨⟨a₁, ⟨⟩⟩, ha₁⟩, ⟨⟨a₂, ⟨⟩⟩, ha₂⟩⟩ := a
    obtain ⟨⟨⟨b₁, ⟨⟩⟩, hb₁⟩, ⟨⟨b₂, ⟨⟩⟩, hb₂⟩⟩ := b
    have hk := @h.1 (⟨a₁, ContinuousLinearMap.mem_ker_coprod_zero_iff.1 ha₁⟩,
        ⟨a₂, ContinuousLinearMap.mem_ker_coprod_zero_iff.1 ha₂⟩)
      (⟨b₁, ContinuousLinearMap.mem_ker_coprod_zero_iff.1 hb₁⟩,
        ⟨b₂, ContinuousLinearMap.mem_ker_coprod_zero_iff.1 hb₂⟩)
      (Subtype.ext ((hcoe _ _ ha₁ ha₂).symm.trans ((congrArg (Prod.fst ∘ Subtype.val)
          hab).trans (hcoe _ _ hb₁ hb₂))))
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rfl
  · rw [ConformalBandChart.endGluedStabilizer_zero] at hη
    obtain ⟨k, hk⟩ := h.2 ⟨η, ContinuousLinearMap.mem_ker_coprod_zero_iff.1 hη⟩
    exact ⟨(⟨((k.1 : _), ()), ContinuousLinearMap.mem_ker_coprod_zero_iff.2 k.1.property⟩,
      ⟨((k.2 : _), ()), ContinuousLinearMap.mem_ker_coprod_zero_iff.2 k.2.property⟩),
        Subtype.ext (Prod.ext ((hcoe _ _ _ _).trans (congrArg Subtype.val hk))
          (Subsingleton.elim _ _))⟩

/-- **The gluing isomorphism of the kernels at an end, without stabilizers.** Let `D` and `D_N` be
as in `TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_bijective`, onto with right inverses
`Q₁` and `Q₂` and with finite-dimensional kernels, as for regular pieces. Then for every bound `B`
and every bound `C` there are `δ > 0` and `R₀` such that for every `R ≥ R₀`, every operator `D'`
glued along the neck `R` as there, with coefficient field bounded by `B`, and every right inverse
`Q` of `D'` with `‖Q‖ ≤ C`, the map sending `(ξ₁, ξ₂) ∈ ker D × ker D_N` to `p - Q (D' p)`, for
the pregluing `p = ξ₁ + transfer (β_R ξ₂(· - 2R, ·))` (`TauCeti.ConformalBandChart.endPreglue`
along the far-end transfer `TauCeti.Floer.farEndTransfer`, with the zero stabilizers on `Unit`),
is a bijection onto `ker D'`. -/
theorem exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective (q : Puncture)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ₁ : ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (B C : ℝ) :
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
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
        (hQ : Function.RightInverse Q
          ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL)),
        ‖Q‖ ≤ C →
        Function.Bijective fun k :
            ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker ×
            ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker ↦
          ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal
              cylindricalWeight).subtypeL).projKerOfRightInverse Q hQ
              (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
                (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  -- The right inverses and the kernels of the pieces stabilized by the zero maps on `Unit`.
  have := ContinuousLinearMap.finiteDimensional_ker_coprod ((jetOperator 2
    (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL)
    (0 : Unit →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal))
  have := ContinuousLinearMap.finiteDimensional_ker_coprod
    ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL)
    (0 : Unit →L[ℝ] Lp W 2 stripMeasure)
  obtain ⟨δ, hδ, R₀, hbij⟩ := exists_forall_ge_forall_endGluingKerMap_bijective q hM hN hMG hNG
    (T := 0) (fun _ ↦ (Lp.coeFn_zero W 2 _).mono fun z hz _ ↦ by
      rw [zero_apply]; exact hz)
    (fun σ ↦ ae_zero_apply_eq_zero σ)
    ((ContinuousLinearMap.coprod_zero_comp_prod_zero (M₂ := Unit) _ Q₁).trans hQ₁)
    ((ContinuousLinearMap.coprod_zero_comp_prod_zero (M₂ := Unit) _ Q₂).trans hQ₂) B C
  refine ⟨δ, hδ, R₀, fun R hR M' hM' hMB hcore hend Q hQ hQn ↦ ?_⟩
  have hQ' : Function.RightInverse (Q.prod (0 : _ →L[ℝ] Unit × Unit))
      (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ((positiveEndBandChart q).endGluedStabilizer
            (0 : Unit →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal))
            (0 : Unit →L[ℝ] Lp W 2 stripMeasure) R)) := fun y ↦ by
    simpa using hQ y
  exact (bijective_endGluingKerMap_iff_bijective_projKerOfRightInverse_endPreglue q R hQ hQ').1
    (hbij R hR M' hM' hMB hcore hend _ hQ' (by rwa [ContinuousLinearMap.opNorm_prod_zero]))

variable [CompleteSpace V]

/-- **Index additivity for a cylinder glued into an end of the pair of pants.** Let `D` be a
first-order operator on the pair of pants `S = ℂ ∖ {0, 1}`, from `W^{1,2}_0(S, V)` to `L²(S, W)`,
with an essentially bounded coefficient field `M`, and `D_N` a first-order operator on the cylinder
`ℝ × S¹`, from `W^{1,2}` to `L²`, with an essentially bounded coefficient field `N`, whose ends
match at the end `q`: read along the positive end chart `φ'_q`, the coefficient field of `D`
converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`.
Suppose that `D` and `D_N` are Fredholm.

Then for every bound `B` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every
first-order operator `D'` on `S` whose coefficient field `M'` is bounded by `B`, is within `δ` of
`M` where the height on the end `q` is below `R`, and, read along `φ'_q`, is within `δ` of the
translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, `D'` is Fredholm and
`ind D' = ind D + ind D_N`. -/
theorem exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq (q : Puncture)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).IsFredholm ∧
      ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).index =
        ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).index +
        ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).index := by
  obtain ⟨S₁, S₂, -, -, hS₁, hS₂, T, hι₁, hι₂, Q₁, Q₂, hQ₁, hQ₂, -⟩ :=
    exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm q hM hN hMG hNG
      hD hDN
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    (positiveEndBandChart q).exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq
      measurable_cylindricalWeight (contDiff_positiveEndBandChart_chart q)
      (fun _ hKS hK ↦ (exists_forall_le_abs_positiveEndBandChart_chart_notMem q hKS hK).imp
        fun _ hN ζ hζ ↦ hN ζ (hζ.trans (le_abs_self _)))
      (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun ζ _ ↦ by linarith [Real.two_le_pi,
        two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ]) hM hN
      (by simpa only [positiveEndBandChart_chart] using hMG) hNG hD hDN
      (by simpa only [positiveEndBandChart_bandCoord, endBandCoord_apply] using
        fun σ ↦ (hι₁ σ).mono fun z hz ↦ hz q) hι₂ hQ₁ hQ₂ B

end TauCeti.Floer
