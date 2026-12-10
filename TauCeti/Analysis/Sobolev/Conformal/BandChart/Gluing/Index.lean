/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Kernel
public import Mathlib.Topology.Algebra.Module.Complement
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Analysis.Fredholm.VanishingStabilizer
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Cut
import TauCeti.Analysis.Sobolev.Strip.Stabilizer
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The index of a cylinder operator glued into the end of an operator on a domain with a band chart

At the boundary of a one-parameter family of Floer solutions on a punctured Riemann surface, a
solution breaks off a Floer cylinder at one of its ends. This file proves that the Fredholm index
of the linearized operators is additive under this degeneration, for any domain `U` of the plane
with a conformal band chart `φ` of an end: gluing the operator of a cylinder into the end of an
operator on `U` along a long neck adds the indices. The pair of pants and the PSS plane instantiate
these results with their end charts.

The setting is that of `TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing`. The operator `D` on
`U` acts from `W^{1,2}_0(U, V)` to `L²(U, W)` through an essentially bounded coefficient field `M`
on the conformal jets of a weight `ρ`, the operator `D_N` of the cylinder `ℝ × S¹` from `W^{1,2}` to
`L²` through an essentially bounded coefficient field `N`, and their ends match: read along `φ`, the
coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as
`s → -∞`, uniformly in `t`. A first-order operator `D'` on `U` is *glued along the neck `R`* when
its coefficient field is close to `M` below the height `R` of the end and, read along `φ`, to the
translated cylinder field `N(s - 2R, t)` beyond it.

* **Kernels.** For stabilizers `ι₁` of `D` vanishing beyond a height of the end and `ι₂` of `D_N`
  vanishing for `s < -T`, whose stabilized operators are onto with finite-dimensional kernels `E₁`
  and `E₂`, the kernel `E'` of the stabilized glued operator has dimension `dim E₁ + dim E₂` for
  long necks
  (`TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq`):
  this combines the upper bound from cutting
  (`TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`)
  with the lower bound from pregluing
  (`TauCeti.ConformalBandChart.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`).
  Hence the gluing map `E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) along any
  uniformly bounded right inverse is a linear isomorphism
  (`TauCeti.ConformalBandChart.exists_forall_ge_forall_endGluingKerMap_bijective`). When `D` and
  `D_N` are onto with finite-dimensional kernels, the zero stabilizers on `Unit` can be used, and
  the kernel of `D'` itself is a copy of `ker D × ker D_N`, through the pregluing followed by the
  projection `p ↦ p - Q (D' p)` along any uniformly bounded right inverse `Q` of `D'`
  (`TauCeti.ConformalBandChart.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective`).
  When `ker D = 0` and `ker D_N` is a line, `ker D'` is the line spanned by the glued section of
  its generator (in the namespace `TauCeti.ConformalBandChart`,
  `ker_eq_span_singleton_projKerOfRightInverse_endPreglue_of_surjective`).
* **Stabilizers.** If `D` and `D_N` are Fredholm, they have finite-dimensional stabilizers `S₁` and
  `S₂`, topological complements of their ranges, whose sections vanish beyond a common height of
  the end and for `s < -T` on the cylinder; with these, the stabilized glued operators have right
  inverses bounded independently of the neck
  (`exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm`, in the
  namespace `TauCeti.ConformalBandChart`).
* **The index.** If `D` and `D_N` are Fredholm, every operator `D'` glued along a long neck is
  Fredholm with `ind D' = ind D + ind D_N`
  (`TauCeti.ConformalBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`).
  The index is read off as `ind = dim E - dim Λ` from a surjective stabilization by a space `Λ` of
  parameters (`ContinuousLinearMap.isFredholm_and_index_eq_add_of_surjective_coprod`), with
  `Λ = S₁ × S₂` for the glued operator.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator) and Chapter 10 (linear gluing, and the kernel of the glued
  operator through pregluing and cutting).
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real Module
open scoped ENNReal

namespace TauCeti

open StripSobolev

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
  {ρ β : ℝ × ℝ → ℝ} {Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ} {τ a : ℝ}

/-- **The kernel of a cylinder operator glued into the end of an operator on a band-chart domain.**
Under the hypotheses of
`TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`, for
every bound `B` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every first-order
operator `D'` on `U` whose essentially bounded coefficient field `M'` is bounded by `B`, is within
`δ` of `M` where the height is below `R` and, read along `φ`, within `δ` of the translate
`N(s - 2R, t)` where `s ≥ R`, almost everywhere, the kernel `E'` of the stabilized operator
`(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` (`TauCeti.ConformalBandChart.endGluedStabilizer`) is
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
gluing map `E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) along the far-end transfer
`Tr`, which preglues and corrects along the range of a right inverse `Q` of
`(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)`, is a linear isomorphism whenever `‖Q‖ ≤ C`. Right inverses
bounded independently of `R` exist
(`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`). -/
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
  -- `hfin` is passed explicitly: instance search for it times out.
  exact ⟨hinj, LinearMap.range_eq_top.1 (@Submodule.eq_top_of_finrank_eq _ _ _ _ _ hfin _
    (hr.trans (finrank_prod.trans hrank.symm)))⟩

omit [CompleteSpace W] in
/-- With the zero stabilizers on `Unit`, the gluing map of the stabilized kernels at an end is a
bijection exactly when the pregluing followed by the projection `p ↦ p - Q (D' p)`, from
`ker D × ker D_N` to `ker D'`, is one: an element `(ξ, ())` lies in a stabilized kernel exactly when
`ξ` lies in the kernel, and the gluing map reads the projection on the first component. -/
theorem bijective_endGluingKerMap_iff_bijective_projKerOfRightInverse_endPreglue (R : ℝ)
    {M N M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    {Q : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ : Function.RightInverse Q
      ((jetOperator 2 (volume.restrict U) M').comp (ConformalSobolev.H1 V U ρ).subtypeL))
    (hQ' : Function.RightInverse (Q.prod (0 : _ →L[ℝ] Unit × Unit))
      (((jetOperator 2 (volume.restrict U) M').comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
        (Φ.endGluedStabilizer (0 : Unit →L[ℝ] Lp W 2 (volume.restrict U))
          (0 : Unit →L[ℝ] Lp W 2 stripMeasure) R))) :
    Function.Bijective (Φ.endGluingKerMap Tr M N hQ') ↔
      Function.Bijective fun k :
          ((jetOperator 2 (volume.restrict U) M).comp (ConformalSobolev.H1 V U ρ).subtypeL).ker ×
          ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker ↦
        ((jetOperator 2 (volume.restrict U) M').comp
          (ConformalSobolev.H1 V U ρ).subtypeL).projKerOfRightInverse Q hQ
            (endPreglue (S₁ := Unit) (S₂ := Unit) Tr R (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  -- On the first component, the stabilized gluing map is the map of the statement.
  have hcoe : ∀ (k₁ : ConformalSobolev.H1 V U ρ) (k₂ : CylinderSobolev.H1 V) h₁ h₂,
      (Φ.endGluingKerMap Tr M N hQ' (⟨(k₁, ()), h₁⟩, ⟨(k₂, ()), h₂⟩) :
        ConformalSobolev.H1 V U ρ × (Unit × Unit)).1 =
      ((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL).projKerOfRightInverse Q hQ
          (endPreglue (S₁ := Unit) (S₂ := Unit) Tr R ((k₁, ()), (k₂, ()))).1 := by
    intro k₁ k₂ h₁ h₂
    rw [coe_endGluingKerMap_apply, ContinuousLinearMap.coe_projKerOfRightInverse_apply]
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
      rw [endGluedStabilizer_zero]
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
  · rw [endGluedStabilizer_zero] at hη
    obtain ⟨k, hk⟩ := h.2 ⟨η, ContinuousLinearMap.mem_ker_coprod_zero_iff.1 hη⟩
    exact ⟨(⟨((k.1 : _), ()), ContinuousLinearMap.mem_ker_coprod_zero_iff.2 k.1.property⟩,
      ⟨((k.2 : _), ()), ContinuousLinearMap.mem_ker_coprod_zero_iff.2 k.2.property⟩),
        Subtype.ext (Prod.ext ((hcoe _ _ _ _).trans (congrArg Subtype.val hk))
          (Subsingleton.elim _ _))⟩

/-- **The gluing isomorphism of the kernels at an end, without stabilizers.** Let `D` and `D_N` be
as in `TauCeti.ConformalBandChart.exists_forall_ge_forall_endGluingKerMap_bijective`, onto with
right inverses `Q₁` and `Q₂` and with finite-dimensional kernels, as for regular pieces. Then for
every bound `B` and every bound `C` there are `δ > 0` and `R₀` such that for every `R ≥ R₀`, every
operator `D'` glued along the neck `R` as there, with coefficient field bounded by `B`, and every
right inverse `Q` of `D'` with `‖Q‖ ≤ C`, the map sending `(ξ₁, ξ₂) ∈ ker D × ker D_N` to
`p - Q (D' p)`, for the pregluing `p = ξ₁ + Tr (β_R ξ₂(· - 2R, ·))`
(`TauCeti.ConformalBandChart.endPreglue`, with the zero stabilizers on `Unit`), is a bijection onto
`ker D'`. -/
theorem exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective (hρm : Measurable ρ)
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
    {Q₁ : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ₁ : ((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict U) →
      (∀ᵐ z ∂(volume.restrict U), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) - N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ)
        (hQ : Function.RightInverse Q
          ((jetOperator 2 (volume.restrict U) M').comp (ConformalSobolev.H1 V U ρ).subtypeL)),
        ‖Q‖ ≤ C →
        Function.Bijective fun k :
            ((jetOperator 2 (volume.restrict U) M).comp (ConformalSobolev.H1 V U ρ).subtypeL).ker ×
            ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker ↦
          ((jetOperator 2 (volume.restrict U) M').comp
            (ConformalSobolev.H1 V U ρ).subtypeL).projKerOfRightInverse Q hQ
              (endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
                (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  -- The right inverses and the kernels of the pieces stabilized by the zero maps on `Unit`.
  have := ContinuousLinearMap.finiteDimensional_ker_coprod ((jetOperator 2
    (volume.restrict U) M).comp (ConformalSobolev.H1 V U ρ).subtypeL)
    (0 : Unit →L[ℝ] Lp W 2 (volume.restrict U))
  have := ContinuousLinearMap.finiteDimensional_ker_coprod
    ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL)
    (0 : Unit →L[ℝ] Lp W 2 stripMeasure)
  obtain ⟨δ, hδ, R₀, hbij⟩ := Φ.exists_forall_ge_forall_endGluingKerMap_bijective hρm hφ hφK hTr
    hβN hτ hβ1 hρ hM hN hMG hNG (T := 0)
    (fun _ ↦ (Lp.coeFn_zero W 2 _).mono fun z hz _ ↦ by rw [zero_apply]; exact hz)
    (fun σ ↦ ae_zero_apply_eq_zero σ)
    ((ContinuousLinearMap.coprod_zero_comp_prod_zero (M₂ := Unit) _ Q₁).trans hQ₁)
    ((ContinuousLinearMap.coprod_zero_comp_prod_zero (M₂ := Unit) _ Q₂).trans hQ₂) B C
  refine ⟨δ, hδ, R₀, fun R hR M' hM' hMB hcore hend Q hQ hQn ↦ ?_⟩
  have hQ' : Function.RightInverse (Q.prod (0 : _ →L[ℝ] Unit × Unit))
      (((jetOperator 2 (volume.restrict U) M').comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
        (Φ.endGluedStabilizer (0 : Unit →L[ℝ] Lp W 2 (volume.restrict U))
          (0 : Unit →L[ℝ] Lp W 2 stripMeasure) R)) := fun y ↦ by
    simpa using hQ y
  exact (Φ.bijective_endGluingKerMap_iff_bijective_projKerOfRightInverse_endPreglue R hQ hQ').1
    (hbij R hR M' hM' hMB hcore hend _ hQ' (by rwa [ContinuousLinearMap.opNorm_prod_zero]))

/-- **A glued kernel spanned by one glued section.** Let `Q` be a right inverse of an operator
`D'` on `W^{1,2}_0(U, V)`, and `K₁`, `K₂` subspaces of `W^{1,2}_0(U, V)` and of `W^{1,2}` of the
cylinder such that the map sending `(ξ₁, ξ₂) ∈ K₁ × K₂` to `p - Q (D' p)`, for the pregluing
`p = ξ₁ + Tr (β_R ξ₂(· - 2R, ·))` (`TauCeti.ConformalBandChart.endPreglue`), is onto `ker D'`, as it
is for the kernels of regular pieces and long necks
(`TauCeti.ConformalBandChart.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective`).
If `K₁ = 0` and `K₂` is the line spanned by `ξ`, then `ker D'` is the line spanned by the glued
section of `ξ`, the projection of the pregluing of `(0, ξ)`. This is the kernel along a rigid
regular piece glued to a regular cylinder whose kernel is spanned by its infinitesimal
translation. -/
theorem ker_eq_span_singleton_projKerOfRightInverse_endPreglue_of_surjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D' : ConformalSobolev.H1 V U ρ →L[ℝ] E} {Q : E →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ : Function.RightInverse Q D') (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ)
    (R : ℝ) {K₁ : Submodule ℝ (ConformalSobolev.H1 V U ρ)} {K₂ : Submodule ℝ (CylinderSobolev.H1 V)}
    {ξ : CylinderSobolev.H1 V} (h₁ : K₁ = ⊥) (h₂ : K₂ = ℝ ∙ ξ)
    (h : Function.Surjective fun k : K₁ × K₂ ↦ D'.projKerOfRightInverse Q hQ
      (endPreglue (S₁ := Unit) (S₂ := Unit) Tr R (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    D'.ker = ℝ ∙ (D'.projKerOfRightInverse Q hQ
      (endPreglue (S₁ := Unit) (S₂ := Unit) Tr R ((0, ()), (ξ, ()))).1 :
        ConformalSobolev.H1 V U ρ) := by
  refine le_antisymm (fun η hη ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 (Subtype.mem _))
  -- Every element of the kernel is glued from `(0, c ξ)`, since `K₁ = 0` and `K₂ = ℝ ξ`.
  obtain ⟨k, hk⟩ := h ⟨η, hη⟩
  have hk₁ : (k.1 : ConformalSobolev.H1 V U ρ) = 0 := by
    simpa [h₁] using k.1.property
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (by rw [← h₂]; exact k.2.property)
  refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
  have hk' : _ = η := congrArg Subtype.val hk
  beta_reduce at hk'
  rw [← hk', hk₁, ← hc]
  have hsmul : (((0 : ConformalSobolev.H1 V U ρ), ()), (c • ξ, ())) =
      c • (((0 : ConformalSobolev.H1 V U ρ), ()), (ξ, ())) := by
    simp
  rw [hsmul, map_smul, Prod.smul_fst, map_smul, Submodule.coe_smul]

variable [CompleteSpace V]

/-- **Gluing Fredholm pieces into the end of a band-chart domain.** Under the hypotheses of
`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`,
suppose that `D` and `D_N` are Fredholm. Then there are finite-dimensional stabilizers `S₁` and
`S₂`, topological complements of the ranges of `D` and `D_N`, and a height `T`, such that the
sections of `S₁` vanish beyond the height `T` of the end, those of `S₂` vanish for `s < -T`, and
the stabilized operators `(ξ, σ) ↦ D ξ + σ` and `(ξ, σ) ↦ D_N ξ + σ` have bounded linear right
inverses `Q₁` and `Q₂`. With these stabilizers, for every bound `B` there are `δ > 0`, `R₀` and
`C` such that for every `R ≥ R₀` and every first-order operator `D'` on `U` whose coefficient field
`M'` is bounded by `B`, is within `δ` of `M` where the height is below `R`, and, read along `φ`, is
within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, the stabilized
operator `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` with the glued stabilizer
`j_R (σ₁, σ₂) = σ₁ + σ₂(· - 2R, ·)` (`TauCeti.ConformalBandChart.endGluedStabilizer`) has a
bounded linear right inverse of norm at most `C`. No surjectivity of the pieces is assumed. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hτ : ∀ ζ, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.transferCoeff ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm) :
    ∃ (S₁ : Submodule ℝ (Lp W 2 (volume.restrict U))) (S₂ : Submodule ℝ (Lp W 2 stripMeasure)),
      S₁.IsTopCompl ((jetOperator 2 (volume.restrict U) M).comp
        (ConformalSobolev.H1 V U ρ).subtypeL).range ∧
      S₂.IsTopCompl ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).range ∧
      FiniteDimensional ℝ S₁ ∧ FiniteDimensional ℝ S₂ ∧
      ∃ T : ℝ, (∀ σ, ∀ᵐ z ∂(volume.restrict U), T < (Φ.bandCoord z).1 → S₁.subtypeL σ z = 0) ∧
        (∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → S₂.subtypeL σ ζ = 0) ∧
      ∃ (Q₁ : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × S₁)
        (Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂),
        (((jetOperator 2 (volume.restrict U) M).comp
          (ConformalSobolev.H1 V U ρ).subtypeL).coprod S₁.subtypeL).comp Q₁ =
            ContinuousLinearMap.id ℝ _ ∧
        (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
          S₂.subtypeL).comp Q₂ = ContinuousLinearMap.id ℝ _ ∧
        ∀ B : ℝ, ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
          MemLp M' ∞ (volume.restrict U) →
          (∀ᵐ z ∂(volume.restrict U), ‖M' z‖ ≤ B) →
          (∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
          (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
            ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) -
              N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
          ∃ Q : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × (S₁ × S₂),
            (((jetOperator 2 (volume.restrict U) M').comp
              (ConformalSobolev.H1 V U ρ).subtypeL).coprod
                (Φ.endGluedStabilizer S₁.subtypeL S₂.subtypeL R)).comp Q =
              ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  -- The stabilizer on `U` vanishes beyond a height of the end, that of the cylinder for `|s|`
  -- large.
  obtain ⟨S₁, hc₁, hS₁, ⟨T₁, hT₁⟩, Q₁, hQ₁⟩ :=
    hD.exists_isTopCompl_forall_ae_eq_zero_of_measurable Φ.measurable_bandCoord.fst
      ENNReal.ofNat_ne_top
  obtain ⟨S₂, hc₂, hS₂, ⟨T₂, hT₂⟩, Q₂, hQ₂⟩ :=
    hDN.exists_isTopCompl_forall_ae_eq_zero ENNReal.ofNat_ne_top
  have hι₁ (σ : S₁) : ∀ᵐ z ∂(volume.restrict U),
      max T₁ T₂ < (Φ.bandCoord z).1 → S₁.subtypeL σ z = 0 := by
    filter_upwards [hT₁ σ σ.property] with z hz hzT using
      hz ((le_max_left T₁ T₂).trans_lt hzT)
  exact ⟨S₁, S₂, hc₁, hc₂, hS₁, hS₂, max T₁ T₂, hι₁,
    ae_subtypeL_eq_zero_of_lt_neg hT₂ (le_max_right T₁ T₂), Q₁, Q₂, hQ₁, hQ₂,
    Φ.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing hTr hβN hτ hβ1 hM hN hMG
      hNG (ae_subtypeL_eq_zero_of_lt_neg hT₂ (le_max_right T₁ T₂)) hQ₁ hQ₂⟩

/-- **Index additivity for a cylinder glued into the end of a band-chart domain.** Under the
hypotheses of
`TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`
on the chart, the weight and the far-end transfer, let `D` be a first-order operator on `U`, from
`W^{1,2}_0(U, V)` to `L²(U, W)`, and `D_N` one on the cylinder `ℝ × S¹`, with essentially bounded
coefficient fields `M` and `N` whose ends match along `φ`. Suppose that `D` and `D_N` are
Fredholm.

Then for every bound `B` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every
first-order operator `D'` on `U` whose coefficient field `M'` is bounded by `B`, is within `δ` of
`M` where the height of the end is below `R`, and, read along `φ`, is within `δ` of the translate
`N(s - 2R, t)` where `s ≥ R`, almost everywhere, `D'` is Fredholm and
`ind D' = ind D + ind D_N`. -/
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
  obtain ⟨S₁, S₂, -, -, hS₁, hS₂, T, hι₁, hι₂, Q₁, Q₂, hQ₁, hQ₂, hglue⟩ :=
    Φ.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing_of_isFredholm hTr hβN hτ
      hβ1 hM hN hMG hNG hD hDN
  have := hD.finite_ker
  have := hDN.finite_ker
  have := (hD.coprod_of_finiteDimensional S₁.subtypeL).finite_ker
  have := (hDN.coprod_of_finiteDimensional S₂.subtypeL).finite_ker
  obtain ⟨δ₁, hδ₁, R₁, hR₁⟩ := Φ.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_eq
    hρm hφ hφK hTr hβN hτ hβ1 hρ hM hN hMG hNG hι₁ hι₂ hQ₁ hQ₂ B
  obtain ⟨δ₂, hδ₂, R₂, _C, hR₂⟩ := hglue B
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
