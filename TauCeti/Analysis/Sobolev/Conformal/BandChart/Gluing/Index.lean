/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Kernel
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Cut

/-!
# The index of a cylinder operator glued into the end of an operator on a band-chart domain

At the boundary of a one-parameter family of Floer solutions on a punctured Riemann surface, a
solution breaks off a Floer cylinder at one of its ends. This file proves that the Fredholm index
of the linearized operators is additive under this degeneration, for first-order operators on a
domain `U` of the plane with a conformal band chart `φ` (`TauCeti.ConformalBandChart`) into whose
end the operator of a cylinder is glued along a long neck. The end charts of the pair of pants and
the end lift of the PSS planes are such charts.

The setting is that of `TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Cut`: the operator `D`
on `U` acts from `W^{1,2}_0(U, V)` to `L²(U, W)` through an essentially bounded coefficient field
`M` on the conformal jets of a weight `ρ`, the operator `D_N` of the cylinder through an
essentially bounded coefficient field `N`, their ends match along `φ`, and sections of the cylinder
are moved to `U` by a far-end transfer `Tr`. A first-order operator `D'` on `U` is *glued along the
neck `R`* when its coefficient field is close to `M` below the height `R` and, read along `φ`, to
the translated cylinder field `N(s - 2R, t)` beyond it.

* **Kernels.** For stabilizers `ι₁ : S₁ → L²(U)` and `ι₂ : S₂ → L²`, the sections `ι₁ σ₁`
  vanishing beyond the height `T` and `ι₂ σ₂` for `s < -T`, whose stabilized operators
  `(ξ, σ) ↦ D ξ + ι₁ σ` and `(ξ, σ) ↦ D_N ξ + ι₂ σ` are onto with finite-dimensional kernels `E₁`
  and `E₂`, the kernel `E'` of the stabilized glued operator `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)`
  (`TauCeti.ConformalBandChart.endGluedStabilizer`) has dimension `dim E₁ + dim E₂` for long necks
  (`TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`).
  This combines the lower bound from pregluing
  (`TauCeti.ConformalBandChart.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`) with
  the upper bound from cutting
  (`TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`).
  Hence the gluing map `E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) along any
  uniformly bounded right inverse is a linear isomorphism
  (`TauCeti.ConformalBandChart.exists_forall_ge_forall_endGluingKerMap_bijective`).
* **The index.** If `D` and `D_N` are Fredholm and the stabilizers above are finite-dimensional,
  the stabilized glued operators have right inverses bounded independently of the neck
  (`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`),
  so every operator `D'` glued along a long neck is Fredholm with `ind D' = ind D + ind D_N`
  (`TauCeti.ConformalBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`). The
  index is read off as `ind = dim E - dim Λ` from a surjective stabilization by a space `Λ` of
  parameters, with `Λ = S₁ × S₂` for the glued operator
  (`ContinuousLinearMap.isFredholm_and_index_eq_add_of_surjective_coprod`).

This is the analogue, for a cylinder glued into the end of a domain of the plane, of the additivity
of the index for two cylinder operators glued along a long neck. Stabilizers of bounded support
exist for Fredholm pieces once the height is measurable
(`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero_of_measurable`).

## Main results

* `TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`: for
  long necks the kernel of the stabilized glued operator has dimension `dim E₁ + dim E₂`.
* `TauCeti.ConformalBandChart.exists_forall_ge_forall_endGluingKerMap_bijective`: for long necks
  the gluing map of the stabilized kernels along a uniformly bounded right inverse is bijective.
* `TauCeti.ConformalBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`: an
  operator glued from Fredholm pieces along a long neck is Fredholm, of index `ind D + ind D_N`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator) and Chapter 10 (linear gluing, and the kernel of the glued
  operator through pregluing and cutting).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

open Set Function Filter MeasureTheory
open scoped ENNReal

namespace TauCeti

open StripSobolev Module

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
  {ρ β : ℝ × ℝ → ℝ} {Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ} {τ a : ℝ}

/-- **The kernel of an operator glued into the end of a band-chart domain.** Under the hypotheses
of `TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`
(a `C²` band chart `φ` of `U` leaving every compact subset of `U`, a measurable weight `ρ`, a
far-end transfer `Tr` with `r √ρ ≥ 1` beyond the height `a`, matching ends of `D` and `D_N`, and
stabilizers `ι₁`, `ι₂` supported away from the neck whose stabilized operators have right inverses
and finite-dimensional kernels `E₁` and `E₂`), for every bound `B` there are `δ > 0` and `R₀` such
that for every `R ≥ R₀` and every first-order operator `D'` on `U` whose coefficient field `M'` is
bounded by `B`, is within `δ` of `M` where the height is below `R`, and, read along `φ`, is within
`δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, the kernel `E'` of the
stabilized operator `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` (`endGluedStabilizer`) is
finite-dimensional, with `dim E' = dim E₁ + dim E₂`. -/
theorem exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq (hρm : Measurable ρ)
    (hφ : ContDiff ℝ 2 Φ.chart)
    (hφK : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → Φ.chart ζ ∉ K)
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hτ : ∀ ζ, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.transferCoeff ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict U), T < (Φ.bandCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict U) →
      (∀ᵐ z ∂(volume.restrict U), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) - N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      FiniteDimensional ℝ (((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)).ker ∧
      finrank ℝ (((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)).ker =
        finrank ℝ (((jetOperator 2 (volume.restrict U) M).comp
          (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker +
          finrank ℝ (((jetOperator 2 stripMeasure N).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker := by
  obtain ⟨δ₁, hδ₁, R₁, hR₁⟩ := Φ.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le
    hρm hφ hφK hTr hβN hτ hβ1 hρ hM hN hMG hNG hι₁ hι₂ hQ₁ hQ₂
  obtain ⟨δ₂, hδ₂, R₂, hR₂⟩ := Φ.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing
    hTr hβN hτ hβ1 hρ hM hN hMG hNG hι₂ hQ₁ hQ₂ B
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max R₁ R₂, fun R hR M' hM' hMB hcore hend ↦ ?_⟩
  obtain ⟨hfin, hle⟩ := hR₁ R (le_of_max_le_left hR) M' hM'
    (hcore.mono fun z h hz ↦ (h hz).trans (min_le_left δ₁ δ₂))
    (hend.mono fun ζ h hζ ↦ (h hζ).trans (min_le_left δ₁ δ₂))
  exact ⟨hfin, le_antisymm hle (hR₂ R (le_of_max_le_right hR) M' hM' hMB
    (hcore.mono fun z h hz ↦ (h hz).trans (min_le_right δ₁ δ₂))
    (hend.mono fun ζ h hζ ↦ (h hζ).trans (min_le_right δ₁ δ₂)) hfin)⟩

/-- **The gluing isomorphism of the stabilized kernels at the end of a band-chart domain.** Under
the hypotheses of
`TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`, for
every bound `B` and every bound `C` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and
every operator `D'` glued along the neck `R` as there, with coefficient field bounded by `B`, the
gluing map `E₁ × E₂ → E'` (`endGluingKerMap`) along the far-end transfer `Tr`, which preglues and
corrects along the range of a right inverse `Q` of `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)`, is a linear
isomorphism whenever `‖Q‖ ≤ C`. Right inverses bounded independently of `R` exist
(`exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`). -/
theorem exists_forall_ge_forall_endGluingKerMap_bijective (hρm : Measurable ρ)
    (hφ : ContDiff ℝ 2 Φ.chart)
    (hφK : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → Φ.chart ζ ∉ K)
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hτ : ∀ ζ, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.transferCoeff ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict U), T < (Φ.bandCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict U) →
      (∀ᵐ z ∂(volume.restrict U), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) - N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict U) M').comp
          (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → Function.Bijective (Φ.endGluingKerMap Tr M N hQ) := by
  obtain ⟨δ₁, hδ₁, R₁, hR₁⟩ := Φ.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq
    hρm hφ hφK hTr hβN hτ hβ1 hρ hM hN hMG hNG hι₁ hι₂ hQ₁ hQ₂ B
  obtain ⟨δ₂, hδ₂, R₂, hR₂⟩ := Φ.exists_forall_ge_forall_endGluingKerMap_injective hTr hβN hτ hβ1
    hρ hM hN hMG hNG (ι₁ := ι₁) hι₂ B C
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max R₁ R₂, fun R hR M' hM' hMB hcore hend Q hQ hQn ↦ ?_⟩
  obtain ⟨hfin, hrank⟩ := hR₁ R (le_of_max_le_left hR) M' hM' hMB
    (hcore.mono fun z h hz ↦ (h hz).trans (min_le_left δ₁ δ₂))
    (hend.mono fun ζ h hζ ↦ (h hζ).trans (min_le_left δ₁ δ₂))
  have hinj := hR₂ R (le_of_max_le_right hR) M' hM' hMB
    (hcore.mono fun z h hz ↦ (h hz).trans (min_le_right δ₁ δ₂))
    (hend.mono fun ζ h hζ ↦ (h hζ).trans (min_le_right δ₁ δ₂)) Q hQ hQn
  have := Module.Free.of_divisionRing ℝ (((jetOperator 2 (volume.restrict U) M).comp
    (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker
  have := Module.Free.of_divisionRing ℝ (((jetOperator 2 stripMeasure N).comp
    (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker
  -- An injective linear map between spaces of the same finite dimension is onto.
  have hr := LinearMap.finrank_range_of_inj
    (f := (Φ.endGluingKerMap Tr M N hQ).toLinearMap) hinj
  -- `hfin` is passed explicitly: instance search for it, and the instance paths of
  -- `LinearMap.injective_iff_surjective_of_finrank_eq_finrank`, time out on these kernels.
  exact ⟨hinj, LinearMap.range_eq_top.1 (@Submodule.eq_top_of_finrank_eq _ _ _ _ _ hfin _
    (hr.trans (finrank_prod.trans hrank.symm)))⟩

variable [CompleteSpace V] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂]

/-- **Index additivity for a cylinder glued into the end of a band-chart domain.** Under the
hypotheses of
`TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq` on the
chart, the weight, the far-end transfer and the ends, suppose that `D` and `D_N` are Fredholm and
that the stabilizers `ι₁ : S₁ → L²(U)` and `ι₂ : S₂ → L²`, the sections `ι₁ σ₁` vanishing beyond
the height `T` and `ι₂ σ₂` for `s < -T`, are finite-dimensional and make the stabilized operators
`(ξ, σ) ↦ D ξ + ι₁ σ` and `(ξ, σ) ↦ D_N ξ + ι₂ σ` onto, with bounded linear right inverses.

Then for every bound `B` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every
first-order operator `D'` on `U` whose coefficient field `M'` is bounded by `B`, is within `δ` of
`M` where the height is below `R`, and, read along `φ`, is within `δ` of the translate
`N(s - 2R, t)` where `s ≥ R`, almost everywhere, `D'` is Fredholm and `ind D' = ind D + ind D_N`.
Such stabilizers exist when the height is measurable
(`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero_of_measurable`). -/
theorem exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq (hρm : Measurable ρ)
    (hφ : ContDiff ℝ 2 Φ.chart)
    (hφK : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → Φ.chart ζ ∉ K)
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hτ : ∀ ζ, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.transferCoeff ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm)
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict U), T < (Φ.bandCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict U) →
      (∀ᵐ z ∂(volume.restrict U), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) - N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL).IsFredholm ∧
      ((jetOperator 2 (volume.restrict U) M').comp (ConformalSobolev.H1 V U ρ).subtypeL).index =
        ((jetOperator 2 (volume.restrict U) M).comp (ConformalSobolev.H1 V U ρ).subtypeL).index +
        ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).index := by
  have := hD.finite_ker
  have := hDN.finite_ker
  have := (hD.coprod_of_finiteDimensional ι₁).finite_ker
  have := (hDN.coprod_of_finiteDimensional ι₂).finite_ker
  obtain ⟨δ₁, hδ₁, R₁, hR₁⟩ := Φ.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq
    hρm hφ hφK hTr hβN hτ hβ1 hρ hM hN hMG hNG hι₁ hι₂ hQ₁ hQ₂ B
  obtain ⟨δ₂, hδ₂, R₂, _C, hR₂⟩ :=
    Φ.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing hTr hβN hτ hβ1 hM hN hMG
      hNG hι₂ hQ₁ hQ₂ B
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max R₁ R₂, fun R hR M' hM' hMB hcore hend ↦ ?_⟩
  obtain ⟨hfin, hrank⟩ := hR₁ R (le_of_max_le_left hR) M' hM' hMB
    (hcore.mono fun z h hz ↦ (h hz).trans (min_le_left δ₁ δ₂))
    (hend.mono fun ζ h hζ ↦ (h hζ).trans (min_le_left δ₁ δ₂))
  obtain ⟨Q, hQ, -⟩ := hR₂ R (le_of_max_le_right hR) M' hM' hMB
    (hcore.mono fun z h hz ↦ (h hz).trans (min_le_right δ₁ δ₂))
    (hend.mono fun ζ h hζ ↦ (h hζ).trans (min_le_right δ₁ δ₂))
  exact ContinuousLinearMap.isFredholm_and_index_eq_add_of_surjective_coprod
    (ContinuousLinearMap.rightInverse_of_comp hQ₁).surjective
    (ContinuousLinearMap.rightInverse_of_comp hQ₂).surjective
    (ContinuousLinearMap.rightInverse_of_comp hQ).surjective hfin hrank

end ConformalBandChart

end TauCeti
