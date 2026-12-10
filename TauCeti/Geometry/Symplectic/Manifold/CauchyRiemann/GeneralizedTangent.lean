/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Linearization
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.TangentialLinearization

/-!
# The linearization along a curve preserves its generalized tangent bundle

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface,
and `D_u` the normalized linearization of the Cauchy–Riemann operator along `u`
(`TauCeti.normalizedManifoldCauchyRiemannLinearization`), acting on sections of `u*TN`. Its
generalized tangent bundle `T_u ⊆ u*TN` (`TauCeti.generalizedTangentSpace`) is the image of `du`
at regular points and the line of the leading factor of `du` at critical points.

This file shows that `D_u` maps sections of `T_u` to one-forms with values in `T_u`, critical points
included (`TauCeti.normalizedManifoldCauchyRiemannLinearization_apply_mem_generalizedTangentSpace`),
and that it commutes with the almost complex structure on these sections, `D_u (J ξ) = J D_u ξ`
(`TauCeti.normalizedManifoldCauchyRiemannLinearization_commutes_on_generalizedTangentSpace`).
These are the facts that make the restriction `D_u^T` of `D_u` to `T_u` a complex-linear operator,
and the operator that `D_u` induces on the generalized normal bundle `u*TN / T_u` well defined;
neither operator is constructed here.

In the preferred charts at `x` and `u x`, the derivative of the coordinate expression of `u`
factors as `F z ∘ (z - a) ^ k` near the chart image `a` of `x`
(`TauCeti.exists_fderiv_writtenInExtChartAt_eq_comp_lsmul_sub_pow`), and the coordinates of `T_u`
are the ranges of `F` (`TauCeti.mem_generalizedTangentSpace_iff_trivializationAt`). The two claims
are then the coordinate statements
`TauCeti.normalizedCauchyRiemannLinearization_range_le_of_fderiv_eq` and
`TauCeti.normalizedCauchyRiemannLinearization_commutes_on_tangent`, for the coordinate reading of
the section in the trivialization of the tangent bundle at `u x`.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in
  dimension four*, Comment. Math. Helv. 85 (2010), Section 3.3.
* S. Ivashkovich and V. Shevchishin, *Structure of the moduli space in a neighborhood of a cusp
  curve and meromorphic hulls*, Invent. Math. 136 (1999), Section 1.
-/

public section

open Bundle ContinuousLinearMap Filter Metric Set TopologicalSpace
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [IsManifold 𝓘(ℂ) ∞ S] [PreconnectedSpace S]
  (f : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯)

local notation "V" => ((f : S → N) *ᵖ (TangentSpace I))

local notation "j" => (lsmul ℝ ℂ Complex.I : ℂ →L[ℝ] ℂ)

/-- The coordinate data behind both theorems of this file. In the preferred charts at `x` and
`f x`, write `g` for the coordinate expression of `f` and `σ` for the coordinate reading of a
section `ξ` lying in the generalized tangent bundle near `x`. On an open set `Ω` about the chart
image `a` of `x`, `g` is a `C²` solution of the Cauchy–Riemann equation for the structure read in
the chart, `σ` is `C¹`, the derivative of `g` factors as `F z ∘ (z - a) ^ k` with `F z` injective,
and `σ` takes values in the ranges of `F`, whose value at `a` is the generalized tangent space. -/
private theorem exists_opens_chart_generalizedTangentSpace (J : SmoothAlmostComplexStructure I N)
    (hJf : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)
    (hne : ∃ x₁ x₂, f x₁ ≠ f x₂) {ξ : ∀ y : S, V y} {x : S}
    (hξ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) y)
    (ht : ∀ᶠ y in 𝓝 x, ξ y ∈ generalizedTangentSpace I f y) :
    ∃ (Ω : Opens ℂ) (F : ℂ → ℂ →L[ℝ] E) (k : ℕ), extChartAt 𝓘(ℝ, ℂ) x x ∈ Ω ∧
      (∀ z ∈ Ω, z ∈ (extChartAt 𝓘(ℝ, ℂ) x).target ∧
        f ((extChartAt 𝓘(ℝ, ℂ) x).symm z) ∈ (extChartAt I (f x)).source) ∧
      ContDiffOn ℝ 2 (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f) Ω ∧
      (∀ z ∈ Ω, ContDiffAt ℝ 1 (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f z)) ∧
      ContDiffOn ℝ 1 (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm)
        Ω ∧
      (∀ z ∈ Ω, cauchyRiemannOperator j (J.inChart (f x)) (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f) z
        = 0) ∧
      ContinuousAt F (extChartAt 𝓘(ℝ, ℂ) x x) ∧ (∀ z ∈ Ω, Function.Injective (F z)) ∧
      (∀ z ∈ Ω, fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) I x f) z =
        F z ∘L lsmul ℝ ℂ ((z - extChartAt 𝓘(ℝ, ℂ) x x) ^ k)) ∧
      (∀ z ∈ Ω, (Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) z ∈
        (F z).toLinearMap.range) ∧
      ∀ w : TangentSpace I (f x),
        w ∈ generalizedTangentSpace I f x ↔ w ∈ (F (extChartAt 𝓘(ℝ, ℂ) x x)).toLinearMap.range := by
  set φ := extChartAt 𝓘(ℝ, ℂ) x
  set g := writtenInExtChartAt 𝓘(ℝ, ℂ) I x f
  obtain ⟨k, r, hr, hs, F, hFc, hinj, -, hfac⟩ :=
    exists_fderiv_writtenInExtChartAt_eq_comp_lsmul_sub_pow f.contMDiff hJf hne x
  obtain ⟨hUo, -, hUg, hUmaps⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt f.contMDiff x
  have hsym : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    simpa only [φ, extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) x).tendsto
  -- Collect, near the chart image of `x`, every property the coordinate statements use.
  have hall : ∀ᶠ z in 𝓝 (φ x), (z ∈ φ.target ∧ z ∈ φ.symm ⁻¹' (f ⁻¹' (extChartAt I (f x)).source))
      ∧ z ∈ ball (φ x) r ∧ cauchyRiemannOperator j (J.inChart (f x)) g z = 0 ∧
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
        (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) (φ.symm z) ∧
      ξ (φ.symm z) ∈ generalizedTangentSpace I f (φ.symm z) := by
    have hcr := eventually_cauchyRiemannOperator_writtenInExtChartAt_eq_zero (x := x)
      (Eventually.of_forall hJf.isPseudoholomorphicAt)
    filter_upwards [hUo.mem_nhds ⟨mem_extChartAt_target x, by
        simpa only [mem_preimage, φ, extChartAt_to_inv] using mem_extChartAt_source (f x)⟩,
      ball_mem_nhds (φ x) hr, hcr, extChartAt_target_mem_nhds (I := 𝓘(ℝ, ℂ)) x,
      hsym.eventually hξ, hsym.eventually ht] with z hU hz hcrz hzt hξz htz
    refine ⟨hU, hz, ?_, hξz, htz⟩
    rwa [SmoothAlmostComplexStructure.inChart_ofComplexManifold hzt] at hcrz
  obtain ⟨Ω, hΩ, hΩo, haΩ⟩ := _root_.eventually_nhds_iff.1 hall
  have hΩU (z : ℂ) (hz : z ∈ Ω) := (hΩ z hz).1
  have hΩr (z : ℂ) (hz : z ∈ Ω) := (hΩ z hz).2.1
  refine ⟨⟨Ω, hΩo⟩, F, k, haΩ, hΩU, (hUg.mono hΩU).of_le (by norm_num),
    fun z hz ↦ (J.contDiffAt_inChart (x := f x) (hUmaps (hΩU z hz))).of_le (by norm_num),
    fun z hz ↦ (Manifold.contDiffAt_sectionCoord_comp_extChartAt_symm_of_contMDiffAt_pullback f
      (hΩU z hz).1 (f.contMDiff.contMDiffAt.of_le (by simp)) (hΩ z hz).2.2.2.1 (by
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
        exact (hΩU z hz).2)).contDiffWithinAt,
    fun z hz ↦ (hΩ z hz).2.2.1, hFc.continuousOn.continuousAt (ball_mem_nhds _ hr),
    fun z hz ↦ hinj z (hΩr z hz), fun z hz ↦ hfac z (hΩr z hz), fun z hz ↦ ?_,
    mem_generalizedTangentSpace_iff_of_fderiv_eq hr hFc.continuousOn hinj hfac⟩
  -- In the trivialization at `f x`, the section lies in the range of `F`.
  have hφz : φ (φ.symm z) = z := φ.right_inv (hΩU z hz).1
  have h := (mem_generalizedTangentSpace_iff_trivializationAt (f.contMDiff.of_le (by simp)) hr
    hs hFc.continuousOn hinj hfac (φ.map_target (hΩU z hz).1)
    (by rw [hφz]; exact hΩr z hz) _).1 (hΩ z hz).2.2.2.2
  rw [hφz] at h
  rw [Function.comp_apply,
    Manifold.sectionCoord_apply (𝕜 := ℝ) (F := E) (f : S → N) ξ (f x) (φ.symm z)]
  exact h

/-- **The linearization preserves the generalized tangent bundle.** Along a nonconstant smooth
pseudoholomorphic curve `f` on a connected Riemann surface, the normalized linearization at `x` of
a section of `f*TN` that is `C¹` near `x` and lies in the generalized tangent bundle near `x` takes
values in the generalized tangent space at `x`, also when `x` is a critical point of `f`. -/
theorem normalizedManifoldCauchyRiemannLinearization_apply_mem_generalizedTangentSpace
    (J : SmoothAlmostComplexStructure I N)
    (hJf : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)
    (hne : ∃ x₁ x₂, f x₁ ≠ f x₂) {ξ : ∀ y : S, V y} {x : S}
    (hξ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) y)
    (ht : ∀ᶠ y in 𝓝 x, ξ y ∈ generalizedTangentSpace I f y) (v : ℂ) :
    normalizedManifoldCauchyRiemannLinearization f J ξ x v ∈ generalizedTangentSpace I f x := by
  obtain ⟨Ω, F, k, haΩ, -, hg, hJ, hσ, hcr, hF, hinj, hfac, hσF, hT⟩ :=
    exists_opens_chart_generalizedTangentSpace f J hJf hne hξ ht
  refine (hT _).2 ?_
  rw [normalizedManifoldCauchyRiemannLinearization_apply]
  exact normalizedCauchyRiemannLinearization_range_le_of_fderiv_eq haΩ hg hJ hσ hcr hF
    (hinj _ haΩ) hfac (fun z hz _ ↦ hσF z hz) (LinearMap.mem_range_self _ v)

/-- **The linearization is complex linear on the generalized tangent bundle.** Along a nonconstant
smooth pseudoholomorphic curve `f` on a connected Riemann surface, the normalized linearization at
`x` commutes with the almost complex structure on sections of `f*TN` that are `C¹` near `x` and
lie in the generalized tangent bundle near `x`, also when `x` is a critical point of `f`:
`D_f (J ξ) = J D_f ξ`. -/
theorem normalizedManifoldCauchyRiemannLinearization_commutes_on_generalizedTangentSpace
    (J : SmoothAlmostComplexStructure I N)
    (hJf : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)
    (hne : ∃ x₁ x₂, f x₁ ≠ f x₂) {ξ : ∀ y : S, V y} {x : S}
    (hξ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) y)
    (ht : ∀ᶠ y in 𝓝 x, ξ y ∈ generalizedTangentSpace I f y) :
    normalizedManifoldCauchyRiemannLinearization f J (fun y ↦ J.toEndomorphism (f y) (ξ y)) x =
      J.toEndomorphism (f x) ∘L normalizedManifoldCauchyRiemannLinearization f J ξ x := by
  obtain ⟨Ω, F, k, haΩ, hΩ, hg, hJ, hσ, hcr, -, hinj, hfac, hσF, -⟩ :=
    exists_opens_chart_generalizedTangentSpace f J hJf hne hξ ht
  set φ := extChartAt 𝓘(ℝ, ℂ) x
  set g := writtenInExtChartAt 𝓘(ℝ, ℂ) I x f
  set σ := Manifold.sectionCoord ℝ (F := E) f ξ (f x) ∘ φ.symm
  set τ := trivializationAt E (TangentSpace I) (f x)
  -- In the chart, the coordinate reading of `J ξ` is the structure read in the chart applied to
  -- the coordinate reading of `ξ`.
  have hJσ : Manifold.sectionCoord ℝ (F := E) f (fun y ↦ J.toEndomorphism (f y) (ξ y)) (f x) ∘
      φ.symm =ᶠ[𝓝 (φ x)] fun z ↦ J.inChart (f x) (g z) (σ z) := by
    filter_upwards [Ω.isOpen.mem_nhds haΩ] with z hz
    have hsrc := (hΩ z hz).2
    have hbase : f (φ.symm z) ∈ τ.baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
    have h₁ : (Manifold.sectionCoord ℝ (F := E) f (fun y ↦ J.toEndomorphism (f y) (ξ y)) (f x) ∘
        φ.symm) z = τ.continuousLinearMapAt ℝ (f (φ.symm z))
          (J.toEndomorphism (f (φ.symm z)) (ξ (φ.symm z))) :=
      Manifold.sectionCoord_apply (𝕜 := ℝ) (F := E) (f : S → N) _ (f x) (φ.symm z)
    have h₂ : σ z = τ.continuousLinearMapAt ℝ (f (φ.symm z)) (ξ (φ.symm z)) :=
      Manifold.sectionCoord_apply (𝕜 := ℝ) (F := E) (f : S → N) ξ (f x) (φ.symm z)
    -- The coordinate expression of `f` at `z` is the chart at `f x` applied to `f (φ.symm z)`.
    have h₃ : g z = extChartAt I (f x) (f (φ.symm z)) := rfl
    have hsymm : τ.symm (f (φ.symm z)) (τ.continuousLinearMapAt ℝ (f (φ.symm z)) (ξ (φ.symm z)))
        = ξ (φ.symm z) :=
      (τ.symmL_apply (R := ℝ) hbase _).symm.trans (τ.symmL_continuousLinearMapAt hbase _)
    rw [h₁, h₂, h₃, J.inChart_extChartAt_apply (f x) hsrc, hsymm,
      τ.continuousLinearMapAt_apply_of_mem (R := ℝ) hbase]
  have hfx : g (φ x) = extChartAt I (f x) (f x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  -- Off the critical point the derivative is injective with the range of `F`.
  have htan (z : ℂ) (hz : z ∈ Ω) (hza : z ≠ φ x) :
      Function.Injective (fderiv ℝ g z) ∧ σ z ∈ (fderiv ℝ g z).toLinearMap.range := by
    have hpow : (z - φ x) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hza)
    refine ⟨?_, ?_⟩
    · rw [hfac z hz, ContinuousLinearMap.coe_comp]
      exact (hinj z hz).comp (smul_right_injective ℂ hpow)
    · rw [hfac z hz, range_comp_lsmul _ hpow]
      exact hσF z hz
  ext v
  refine (normalizedManifoldCauchyRiemannLinearization_apply f J _ x v).trans ?_
  refine Eq.trans ?_ (congrArg (J.toEndomorphism (f x))
    (normalizedManifoldCauchyRiemannLinearization_apply f J ξ x v)).symm
  rw [hJσ.normalizedCauchyRiemannLinearization_eq,
    normalizedCauchyRiemannLinearization_commutes_on_tangent haΩ hg hJ hσ hcr htan v, hfx,
    SmoothAlmostComplexStructure.inChart_extChartAt_self]
  -- The two sides differ only by the local abbreviations `φ`, `g` and `σ`.
  rfl

end TauCeti
