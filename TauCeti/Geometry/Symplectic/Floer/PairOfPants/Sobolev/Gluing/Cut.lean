/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Cut
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction

/-!
# Cutting the kernel of a cylinder operator glued into an end of a pair-of-pants operator

At the boundary of a one-dimensional moduli space of Floer pairs of pants, a pair of pants breaks
off a Floer cylinder at one of its three ends. The Fredholm index of the linearized operator is
additive under this degeneration, and the linear part of the argument compares the kernel of the
operator glued along a long neck with the kernels of the two pieces. This file proves the upper
bound: for long necks the kernel of the glued operator is at most as large as the kernels of the
pieces together.

The setting is that of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing`. The operator
`D` of the pair of pants `S = ℂ ∖ {0, 1}` acts from `W^{1,2}_0(S, V)` to `L²(S, W)` through an
essentially bounded coefficient field `M`, the operator `D_N` of the cylinder `ℝ × S¹` through an
essentially bounded coefficient field `N`, and their ends match at the end `q`. They are stabilized
by bounded linear maps `ι₁ : S₁ → L²(S)` and `ι₂ : S₂ → L²`, with kernels `E₁` and `E₂` of the
stabilized operators `A₁ (ξ, σ) = D ξ + ι₁ σ` and `A₂ (ξ, σ) = D_N ξ + ι₂ σ`. A first-order operator
`D'` on `S` whose coefficient field is close to `M` below the height `R` of the end `q` and to the
translated cylinder field `N(s - 2R, t)` beyond it is stabilized by the glued stabilizer `j_R`
(`TauCeti.ConformalBandChart.endGluedStabilizer`), with kernel `E'` of
`A' (ξ, σ₁, σ₂) = D' ξ + j_R (σ₁, σ₂)`.

The result is that of a domain with a conformal band chart,
`TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`, which
cuts an element of `E'` into a piece on `S` and a piece on the cylinder read along the end chart,
for the positive end chart of `q` as a band chart (`TauCeti.Floer.positiveEndBandChart`) and the
far-end transfer (`TauCeti.Floer.farEndTransfer`). Its hypotheses on the chart hold for the end
chart: it is smooth (`TauCeti.Floer.contDiff_positiveEndBandChart_chart`), it leaves every compact
subset of `S` as `|s| → ∞` (`TauCeti.Floer.exists_forall_le_abs_positiveEndBandChart_chart_notMem`),
and its conformal scale `r` and the cylindrical weight satisfy `r √ρ ≥ 2π` on the whole end
(`TauCeti.Floer.two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`).

The reverse inequality comes from pregluing the kernels of the pieces
(`TauCeti.Floer.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Kernel`); together they make the index
additive when a cylinder is glued into an end.

## Main results

* `TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`: for long necks
  the kernel of the stabilized glued operator is finite-dimensional, of dimension at most
  `dim E₁ + dim E₂`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on linear gluing and the kernel of the glued operator through cutting.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture Module
open scoped ENNReal Topology

namespace TauCeti.Floer

open StripSobolev

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- **The kernel of a cylinder operator glued into an end of a pair-of-pants operator is at most as
large as the kernels of the pieces.** Let `D` be a first-order operator on the pair of pants
`S = ℂ ∖ {0, 1}`, realized from `W^{1,2}_0(S, V)` to `L²(S, W)` through an essentially bounded
coefficient field `M` on the conformal jets of the cylindrical weight, and let `D_N` be a
first-order operator on the cylinder `ℝ × S¹` with an essentially bounded coefficient field `N`.
Suppose that their ends match at the end `q` of `S`: read along the positive end chart `φ'_q`, the
coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as
`s → -∞`, uniformly in `t`. Let `ι₁ : S₁ → L²(S)` and `ι₂ : S₂ → L²` be bounded linear maps, the
sections `ι₁ σ₁` vanishing beyond the height `T` of the end `q` and the sections `ι₂ σ₂` for
`s < -T`, such that the stabilized operators `A₁ (ξ, σ) = D ξ + ι₁ σ` and `A₂ (ξ, σ) = D_N ξ + ι₂ σ`
have bounded linear right inverses and finite-dimensional kernels `E₁` and `E₂`.

Then there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every first-order operator `D'`
on `S` whose essentially bounded coefficient field `M'` is within `δ` of `M` where the height on
the end `q` is below `R` and, read along `φ'_q`, within `δ` of the translate `N(s - 2R, t)` where
`s ≥ R`, almost everywhere, the kernel `E'` of the stabilized operator
`(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` with the glued stabilizer
`j_R (σ₁, σ₂) = ι₁ σ₁ + (ι₂ σ₂)(· - 2R, ·)` (`TauCeti.ConformalBandChart.endGluedStabilizer`) is
finite-dimensional, with `dim E' ≤ dim E₁ + dim E₂`. -/
theorem exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le (q : Puncture)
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
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker] :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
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
          ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)).ker ≤
        finrank ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
            ι₁).ker +
          finrank ℝ
            (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
              ι₂).ker := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    (positiveEndBandChart q).exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le
      measurable_cylindricalWeight (contDiff_positiveEndBandChart_chart q)
      (fun _ hKS hK ↦ (exists_forall_le_abs_positiveEndBandChart_chart_notMem q
        (fun _ hz ↦ ne_endCenter (mem_thricePuncturedSphereReal_iff.1 (hKS hz)) q) hK).imp
          fun _ hN ζ hζ ↦ hN ζ (hζ.trans (le_abs_self _)))
      (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun ζ _ ↦ by linarith [two_le_pi,
        two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ]) hM hN
      (by simpa only [positiveEndBandChart_chart] using hMG) hNG
      (by simpa only [positiveEndBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂ hQ₁ hQ₂

end TauCeti.Floer
