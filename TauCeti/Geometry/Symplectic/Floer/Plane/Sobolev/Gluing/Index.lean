/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer

/-!
# The index of a cylinder operator glued into the end of a PSS-plane operator

At the ends of the unit families of the pair-of-pants product and at the long-neck end of the
comparison family of multiplicative PSS, a PSS plane breaks off a Floer cylinder at its end. This
file proves that the Fredholm index of the linearized operators is additive under this
degeneration: gluing the operator of a cylinder into the end of the operator of a plane along a
long neck adds the indices. So the index of the linearized operator along a PSS plane with any
asymptotic orbit follows from one reference computation, such as the quadratic model plane
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`), and
the indices of cylinders.

The setting is that of `TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing`. The operator `D`
of the plane acts from `W^{1,2}(ℂ, V)` to `L²(ℂ, W)` through an essentially bounded coefficient
field `M` on the conformal jets of the cylindrical weight
`TauCeti.Floer.PSSPlane.cylindricalWeight`, and the operator `D_N` of the cylinder `ℝ × S¹` from
`W^{1,2}` to `L²` through an essentially bounded coefficient field `N`. Their ends match: read
along the end lift `φ(s, t) = exp (2π (s + i t))`, the coefficient field of `D` converges to `G(t)`
as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`. A first-order
operator `D'` on the plane is *glued along the neck `R`* when its coefficient field is close to `M`
below the height `log ‖w‖ / 2π = R` (the first end coordinate
`TauCeti.Floer.PSSPlane.endLiftCoord`) and, read along `φ`, to the translated cylinder field
`N(s - 2R, t)` beyond it. All four results below are the instances, for the end lift as a band
chart of the plane (`TauCeti.Floer.PSSPlane.endLiftBandChart`) and the far-end transfer
`TauCeti.Floer.PSSPlane.farEndTransfer`, of the results of
`TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index` for any domain with a band chart.

* **Stabilizers.** If `D` and `D_N` are Fredholm, they have finite-dimensional stabilizers `S₁` and
  `S₂`, topological complements of their ranges, whose sections vanish beyond a common height on
  the plane and for `s < -T` on the cylinder; with these, the stabilized glued operators
  `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` have right inverses bounded independently of the neck
  (`exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm`, in the
  namespace `TauCeti.Floer.PSSPlane`). The stabilizer of the plane vanishes where the height
  exceeds a bound, by the general
  `ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero_of_measurable` applied to
  the height of the band chart.
* **Kernels.** For stabilizers vanishing in this way whose stabilized operators are onto with
  finite-dimensional kernels `E₁` and `E₂`, the kernel `E'` of the stabilized glued operator has
  dimension `dim E₁ + dim E₂` for long necks
  (`TauCeti.Floer.PSSPlane.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`): this
  combines the upper bound from cutting
  (`TauCeti.Floer.PSSPlane.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`) with
  the lower bound from pregluing
  (`TauCeti.Floer.PSSPlane.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`). Hence
  the gluing map `E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) along any uniformly
  bounded right inverse is a linear isomorphism
  (`TauCeti.Floer.PSSPlane.exists_forall_ge_forall_endGluingKerMap_bijective`). When `D` and `D_N`
  are onto with finite-dimensional kernels, the kernel of `D'` itself is a copy of
  `ker D × ker D_N`, through the pregluing followed by the projection `p ↦ p - Q (D' p)` along any
  uniformly bounded right inverse `Q` of `D'`
  (`TauCeti.Floer.PSSPlane.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective`).
* **The index.** If `D` and `D_N` are Fredholm, every operator `D'` glued along a long neck is
  Fredholm with `ind D' = ind D + ind D_N`
  (`TauCeti.Floer.PSSPlane.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`). The
  index is read off as `ind = dim E - dim Λ` from a surjective stabilization by a space `Λ` of
  parameters (`ContinuousLinearMap.isFredholm_and_index_eq_add_of_surjective_coprod`), with
  `Λ = S₁ × S₂` for the glued operator.

This is the analogue, for a cylinder glued into the end of a PSS plane, of the additivity of the
index for a cylinder glued into an end of the pair of pants
(`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`).

## Main results

* `exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm`, in the
  namespace `TauCeti.Floer.PSSPlane`: Fredholm pieces have stabilizers of bounded support that
  stabilize every glued operator, with right inverses bounded independently of the neck.
* `TauCeti.Floer.PSSPlane.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`: for
  long necks the kernel of the stabilized glued operator has dimension `dim E₁ + dim E₂`.
* `TauCeti.Floer.PSSPlane.exists_forall_ge_forall_endGluingKerMap_bijective`: for long necks the
  gluing map of the stabilized kernels along a uniformly bounded right inverse is bijective.
* `TauCeti.Floer.PSSPlane.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective`: the
  same without stabilizers, for operators that are onto.
* `TauCeti.Floer.PSSPlane.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`: an
  operator glued from Fredholm pieces along a long neck is Fredholm, of index `ind D + ind D_N`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator) and Chapter 10 (linear gluing, and the kernel of the glued
  operator through pregluing and cutting).
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Module
open TauCeti.Complex (realChart)
open scoped ENNReal Topology

namespace TauCeti.Floer.PSSPlane

open StripSobolev

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- **The kernel of an operator glued into the end of a PSS plane.** Let `D` be a first-order
operator on the plane, realized from `W^{1,2}(ℂ, V)` to `L²(ℂ, W)` through an essentially bounded
coefficient field `M` on the conformal jets of the cylindrical weight, and let `D_N` be a
first-order operator on the cylinder `ℝ × S¹` with an essentially bounded coefficient field `N`.
Suppose that their ends match: read along the end lift `φ(s, t) = exp (2π (s + i t))`, the
coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as
`s → -∞`, uniformly in `t`. Let `ι₁ : S₁ → L²(ℂ)` and `ι₂ : S₂ → L²` be bounded linear maps, the
sections `ι₁ σ₁` vanishing beyond the height `log ‖w‖ / 2π = T` and the sections `ι₂ σ₂` for
`s < -T`, such that the stabilized operators `(ξ, σ) ↦ D ξ + ι₁ σ` and `(ξ, σ) ↦ D_N ξ + ι₂ σ` have
bounded linear right inverses and finite-dimensional kernels `E₁` and `E₂`.

Then for every bound `B` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every
first-order operator `D'` on the plane whose coefficient field `M'` is bounded by `B`, is within `δ`
of `M` where the height is below `R`, and, read along `φ`, is within `δ` of the translate
`N(s - 2R, t)` where `s ≥ R`, almost everywhere, the kernel `E'` of the stabilized operator
`(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` (`TauCeti.ConformalBandChart.endGluedStabilizer`) is
finite-dimensional, with `dim E' = dim E₁ + dim E₂`. -/
theorem exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      T < (endLiftCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      FiniteDimensional ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
          (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)).ker ∧
      finrank ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
          (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)).ker =
        finrank ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
          (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).ker +
          finrank ℝ (((jetOperator 2 stripMeasure N).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq
      continuous_cylindricalWeight.measurable contDiff_endLiftBandChart_chart
      (fun K _ hK ↦ exists_forall_le_fst_endLiftBandChart_chart_notMem K hK)
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG
      (by simpa only [endLiftBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂ hQ₁ hQ₂ B

/-- **The gluing isomorphism of the stabilized kernels at the end of a PSS plane.** Under the
hypotheses of
`TauCeti.Floer.PSSPlane.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`, for every
bound `B` and every bound `C` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every
operator `D'` glued along the neck `R` as there, with coefficient field bounded by `B`, the gluing
map `E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) along the far-end transfer
`TauCeti.Floer.PSSPlane.farEndTransfer`, which preglues and corrects along the range of a right
inverse `Q` of `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)`, is a linear isomorphism whenever `‖Q‖ ≤ C`.
Right inverses bounded independently of `R` exist
(`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`). -/
theorem exists_forall_ge_forall_endGluingKerMap_bijective
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      T < (endLiftCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
          M').comp (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
            (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → Function.Bijective (endLiftBandChart.endGluingKerMap farEndTransfer M N hQ) := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_forall_endGluingKerMap_bijective
      continuous_cylindricalWeight.measurable contDiff_endLiftBandChart_chart
      (fun K _ hK ↦ exists_forall_le_fst_endLiftBandChart_chart_notMem K hK)
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG
      (by simpa only [endLiftBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂ hQ₁ hQ₂ B C

/-- **The gluing isomorphism of the kernels at the end of a PSS plane, without stabilizers.** Let
`D` and `D_N` be as in `TauCeti.Floer.PSSPlane.exists_forall_ge_forall_endGluingKerMap_bijective`,
onto with right inverses `Q₁` and `Q₂` and with finite-dimensional kernels, as for regular pieces.
Then for every bound `B` and every bound `C` there are `δ > 0` and `R₀` such that for every
`R ≥ R₀`, every operator `D'` glued along the neck `R` as there, with coefficient field bounded by
`B`, and every right inverse `Q` of `D'` with `‖Q‖ ≤ C`, the map sending
`(ξ₁, ξ₂) ∈ ker D × ker D_N` to `p - Q (D' p)`, for the pregluing
`p = ξ₁ + transfer (β_R ξ₂(· - 2R, ·))` (`TauCeti.ConformalBandChart.endPreglue` along the far-end
transfer `TauCeti.Floer.PSSPlane.farEndTransfer`, with the zero stabilizers on `Unit`), is a
bijection onto `ker D'`. -/
theorem exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective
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
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight)
        (hQ : Function.RightInverse Q
          ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
            (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL)),
        ‖Q‖ ≤ C →
        Function.Bijective fun k :
            ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
              (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).ker ×
            ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker ↦
          ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
            (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).projKerOfRightInverse Q hQ
              (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
                (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective
      continuous_cylindricalWeight.measurable contDiff_endLiftBandChart_chart
      (fun K _ hK ↦ exists_forall_le_fst_endLiftBandChart_chart_notMem K hK)
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG hQ₁ hQ₂ B C

variable [CompleteSpace V]

/-- **Gluing Fredholm pieces into the end of a PSS plane.** Let `D` be a first-order operator on
the plane, realized from `W^{1,2}(ℂ, V)` to `L²(ℂ, W)` through an essentially bounded coefficient
field `M` on the conformal jets of the cylindrical weight, and let `D_N` be a first-order operator
on the cylinder `ℝ × S¹` with an essentially bounded coefficient field `N`, from `W^{1,2}` to `L²`.
Suppose that their ends match: read along the end lift `φ(s, t) = exp (2π (s + i t))`, the
coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as
`s → -∞`, uniformly in `t`. Suppose that `D` and `D_N` are Fredholm.

Then there are finite-dimensional stabilizers `S₁` and `S₂`, topological complements of the ranges
of `D` and `D_N`, and a height `T`, such that the sections of `S₁` vanish beyond the height
`log ‖w‖ / 2π = T`, those of `S₂` vanish for `s < -T`, and the stabilized operators
`(ξ, σ) ↦ D ξ + σ` and `(ξ, σ) ↦ D_N ξ + σ` have bounded linear right inverses `Q₁` and `Q₂`. With
these stabilizers, for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀`
and every first-order operator `D'` on the plane whose coefficient field `M'` is bounded by `B`, is
within `δ` of `M` where the height is below `R`, and, read along `φ`, is within `δ` of the
translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, the stabilized operator
`(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` with the glued stabilizer
`j_R (σ₁, σ₂) = σ₁ + σ₂(· - 2R, ·)` (`TauCeti.ConformalBandChart.endGluedStabilizer`) has a
bounded linear right inverse of norm at most `C`. No surjectivity of the pieces is assumed. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm) :
    ∃ (S₁ : Submodule ℝ (Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))))
      (S₂ : Submodule ℝ (Lp W 2 stripMeasure)),
      S₁.IsTopCompl ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).range ∧
      S₂.IsTopCompl ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).range ∧
      FiniteDimensional ℝ S₁ ∧ FiniteDimensional ℝ S₂ ∧
      ∃ T : ℝ, (∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
          T < (endLiftCoord z).1 → S₁.subtypeL σ z = 0) ∧
        (∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → S₂.subtypeL σ ζ = 0) ∧
      ∃ (Q₁ : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight × S₁)
        (Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂),
        (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
          (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod S₁.subtypeL).comp Q₁ =
            ContinuousLinearMap.id ℝ _ ∧
        (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
          S₂.subtypeL).comp Q₂ = ContinuousLinearMap.id ℝ _ ∧
        ∀ B : ℝ, ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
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
                (endLiftBandChart.endGluedStabilizer S₁.subtypeL S₂.subtypeL R)).comp Q =
              ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      hM hN (by simpa only [endLiftBandChart_chart] using hMG) hNG hD hDN

/-- **Index additivity for a cylinder glued into the end of a PSS plane.** Let `D` be a first-order
operator on the plane, from `W^{1,2}(ℂ, V)` to `L²(ℂ, W)`, with an essentially bounded coefficient
field `M` on the conformal jets of the cylindrical weight, and `D_N` a first-order operator on the
cylinder `ℝ × S¹`, from `W^{1,2}` to `L²`, with an essentially bounded coefficient field `N`, whose
ends match: read along the end lift `φ(s, t) = exp (2π (s + i t))`, the coefficient field of `D`
converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`.
Suppose that `D` and `D_N` are Fredholm.

Then for every bound `B` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every
first-order operator `D'` on the plane whose coefficient field `M'` is bounded by `B`, is within `δ`
of `M` where the height `log ‖w‖ / 2π` is below `R`, and, read along `φ`, is within `δ` of the
translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, `D'` is Fredholm and
`ind D' = ind D + ind D_N`. -/
theorem exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).IsFredholm ∧
      ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).index =
        ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
          (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).index +
        ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).index := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq
      continuous_cylindricalWeight.measurable contDiff_endLiftBandChart_chart
      (fun K _ hK ↦ exists_forall_le_fst_endLiftBandChart_chart_notMem K hK)
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG hD hDN B

end TauCeti.Floer.PSSPlane
