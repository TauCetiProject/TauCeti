/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Kernel
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer

/-!
# The kernels of a cylinder operator glued into the end of a PSS-plane operator

At the ends of the unit families of the pair-of-pants product and at the long-neck end of the
comparison family of multiplicative PSS, a PSS plane breaks off a Floer cylinder at its end, and
gluing reverses the breaking. The glued planes near a broken configuration are parametrized by the
kernels of the linearized operators of the pieces, through the gluing map of the stabilized kernels
(`TauCeti.ConformalBandChart.endGluingKerMap`). This file proves, for first-order operators on the
plane into whose end the operator of a cylinder is glued, that this map is injective for long necks,
so that the kernel of the glued operator is at least as large as the kernels of the pieces
together.

The setting is that of `TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing`. The operator `D`
of the plane acts from `W^{1,2}(ℂ, V)` to `L²(ℂ, W)` through an essentially bounded coefficient
field `M` on the conformal jets of the cylindrical weight `ρ`
(`TauCeti.Floer.PSSPlane.cylindricalWeight`), the operator `D_N` of the cylinder through an
essentially bounded coefficient field `N`, and their ends match along the end lift
`φ(s, t) = exp (2π (s + i t))`. They are stabilized by bounded linear maps `ι₁ : S₁ → L²(ℂ)` and
`ι₂ : S₂ → L²`, the sections `ι₂ σ` vanishing for `s < -T`, with finite-dimensional kernels `E₁` and
`E₂` of the stabilized operators `(ξ, σ) ↦ D ξ + ι₁ σ` and `(ξ, σ) ↦ D_N ξ + ι₂ σ`. A first-order
operator `D'` on the plane whose coefficient field is close to `M` below the height
`log ‖w‖ / 2π = R` and to the translated cylinder field `N(s - 2R, t)` beyond it is stabilized by
the glued stabilizer `j_R` (`TauCeti.ConformalBandChart.endGluedStabilizer`), with kernel `E'`.

Both results are those of a domain with a conformal band chart,
`TauCeti.ConformalBandChart.exists_forall_ge_forall_endGluingKerMap_injective` and
`TauCeti.ConformalBandChart.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`, for the
end lift as a band chart of the plane (`TauCeti.Floer.PSSPlane.endLiftBandChart`) and the far-end
transfer with the end cutoff at the height `1` (`TauCeti.Floer.PSSPlane.farEndTransfer`), whose
jet coefficient is that of the cutoff `1` beyond the height `2`
(`TauCeti.Floer.PSSPlane.transferCoeff_endCutoff_of_add_one_le`). Near the pole the conformal scale
`r` of the end lift tends to `0` while the weight stays bounded, but on the part `s ≥ 0` of the end
`r √ρ ≥ 1` (`TauCeti.Floer.PSSPlane.one_le_endLiftScale_mul_sqrt_cylindricalWeight`), so the
transfer with the cutoff `1` loses at most a factor `2` where the cylinder piece of the pregluing
lives.

## Main results

* `TauCeti.Floer.PSSPlane.exists_forall_ge_forall_endGluingKerMap_injective`: the gluing map is
  injective for long necks and uniformly bounded right inverses.
* `TauCeti.Floer.PSSPlane.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`: for long
  necks the kernel of the stabilized glued operator has dimension at least `dim E₁ + dim E₂`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on linear gluing and the kernel of the glued operator through pregluing.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open TauCeti.Complex (realChart)
open scoped ENNReal Topology

namespace TauCeti.Floer.PSSPlane

open StripSobolev

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- On the part of the end beyond the height `2`, the conformal scale of the end lift and the
cylindrical weight satisfy `r √ρ ≥ 1`, read through the end lift as a band chart. -/
private theorem one_le_scale_mul_sqrt_endLiftBandChart {ζ : ℝ × ℝ} (hζ : 1 + 1 ≤ ζ.1) :
    1 ≤ endLiftBandChart.scale ζ * √(cylindricalWeight (endLiftBandChart.chart ζ)) := by
  rw [endLiftBandChart_scale, endLiftBandChart_chart]
  exact one_le_endLiftScale_mul_sqrt_cylindricalWeight (by linarith)

/-- **The gluing map at the end of a PSS plane is injective for long necks.** Let `D` be a
first-order operator on the plane, realized from `W^{1,2}(ℂ, V)` to `L²(ℂ, W)` through an
essentially bounded coefficient field `M` on the conformal jets of the cylindrical weight, and let
`D_N` be a first-order operator on the cylinder `ℝ × S¹` with an essentially bounded coefficient
field `N`. Suppose that their ends match: read along the end lift `φ(s, t) = exp (2π (s + i t))`,
the coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as
`s → -∞`, uniformly in `t`. Let `ι₁ : S₁ → L²(ℂ)` and `ι₂ : S₂ → L²` be bounded linear maps, the
sections `ι₂ σ₂` vanishing for `s < -T`, and suppose that the kernels `E₁` and `E₂` of the
stabilized operators `(ξ, σ) ↦ D ξ + ι₁ σ` and `(ξ, σ) ↦ D_N ξ + ι₂ σ` are finite-dimensional.

Then for every bound `B` and every bound `C` there are `δ > 0` and `R₀` such that for every
`R ≥ R₀` and every first-order operator `D'` on the plane whose coefficient field `M'` is bounded
by `B`, is within `δ` of `M` where the height `log ‖w‖ / 2π` is below `R`, and, read along `φ`, is
within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, the gluing map
`E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) along the far-end transfer
`TauCeti.Floer.PSSPlane.farEndTransfer`, into the kernel `E'` of the stabilized operator
`(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)`, along any right inverse of norm at most `C`, is injective.
Right inverses bounded independently of `R` exist when the stabilized pieces are onto
(`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`). -/
theorem exists_forall_ge_forall_endGluingKerMap_injective
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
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
        ‖Q‖ ≤ C → Function.Injective (endLiftBandChart.endGluingKerMap farEndTransfer M N hQ) := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_forall_endGluingKerMap_injective
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_scale_mul_sqrt_endLiftBandChart hζ) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG hι₂ B C

variable [CompleteSpace W] in
/-- **The kernel of an operator glued into the end of a PSS plane contains a copy of the kernels of
the pieces.** Under the hypotheses of
`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`, suppose
that the kernels `E₁` and `E₂` of the stabilized operators of the plane and of the cylinder are
finite-dimensional. Then for every bound `B` there are `δ > 0` and `R₀` such that for every
`R ≥ R₀` and every `D'` as there whose stabilized operator `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` has
a finite-dimensional kernel `E'`, `dim E₁ + dim E₂ ≤ dim E'`: the gluing map along a right inverse
bounded independently of `R` is injective
(`TauCeti.Floer.PSSPlane.exists_forall_ge_forall_endGluingKerMap_injective`). -/
theorem exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing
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
          (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)).ker →
      Module.finrank ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
          (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).ker +
        Module.finrank ℝ (((jetOperator 2 stripMeasure N).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker ≤
      Module.finrank ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
          (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)).ker := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_scale_mul_sqrt_endLiftBandChart hζ) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG hι₂ hQ₁ hQ₂ B

end TauCeti.Floer.PSSPlane
