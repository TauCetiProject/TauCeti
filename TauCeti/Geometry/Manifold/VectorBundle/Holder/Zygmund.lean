/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Besov
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.BaseSetChart
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalBesov.OfSection
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.VectorBundle.Section
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.Atlas

/-!
# The Hölder–Zygmund spaces of sections are the Hölder spaces

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre `F` over a smooth
manifold without boundary modelled on a finite-dimensional real inner product space `E`, and let
`A` be a finite bundle atlas of `V`, so that `M` is compact. A section `s` of `V` has two kinds of
fractional regularity:

* it lies in the Hölder space `C^{k,α}(V)` when its readings in the charts of `A` are `C^{k,α}`
  (`TauCeti.FiniteBundleAtlas.MemHolderSection`): `C^k` on the chart images with bounded
  derivatives and `α`-Hölder `k`-th derivative;
* its distributional section `TauCeti.BundleDistribution.ofSection` lies in the Hölder–Zygmund
  space `𝒞^{k+α} = B^{k+α}_{∞,∞}` with respect to a square chart partition `B` of the dual-density
  bundle `V →L |Λ|` (`TauCeti.SquareChartPartition.MemBesov`), defined from the dyadic
  Littlewood–Paley blocks of its localizations.

For `0 < α < 1` and a continuous section these agree
(`TauCeti.FiniteBundleAtlas.memBesov_ofSection_iff_memHolderSection`). This is the bundle form of
the identification `𝒞^{k+α} = C^{k,α}` of the Euclidean Zygmund spaces
(`TauCeti.BesovSpace.ckHolderSpaceEquiv`), which turns mapping and regularity theorems on the
Hölder–Zygmund scale of a compact manifold into Schauder statements for sections. The inclusion
`C^{k,α}(V) ⊆ 𝒞^{k+α}` holds for every `α ≤ 1`
(`TauCeti.FiniteBundleAtlas.MemHolderSection.memBesov_ofSection`). Conversely, for `0 < α < 1`
every `𝒞^{k+α}` distributional section is the distributional section of a section in
`C^{k,α}(V)` (`TauCeti.FiniteBundleAtlas.exists_memHolderSection_ofSection_eq`), so the
Hölder–Zygmund distributional sections are exactly those of the sections in `C^{k,α}(V)`
(`TauCeti.FiniteBundleAtlas.memBesov_iff_exists_memHolderSection_ofSection_eq`).

Continuity is what makes the converse a statement about `s` itself: the Zygmund regularity of
`ofSection s` sees `s` only almost everywhere, and a section in `C^{k,α}(V)` is continuous
(`TauCeti.FiniteBundleAtlas.MemHolderSection.continuous`).

## The argument

Both sides are local. Being `𝒞^{k+α}` with respect to `B` is being `𝒞^{k+α}` near every point
(`TauCeti.SquareChartPartition.memBesov_iff_forall_isLocallyMemBesovAt`), whatever the chart in
which this is read. Read in the chart `baseSetChart` at the centre of chart `i` of `A`, which is
the chart of `A` and is defined on the closure of its domain
(`TauCeti.FiniteBundleAtlas.closure_dom_subset_baseSetChart_source`), it says that the reading
`A.coord i s` is `C^k` near the point with `α`-Hölder `k`-th derivative
(`TauCeti.BundleDistribution.isLocallyMemBesovAt_ofSection_iff_contDiffOn`). Near every point
of the compact closure of the chart image these local bounds glue into the `C^{k,α}` bound on the
chart image (`TauCeti.FiniteBundleAtlas.exists_eq_coord_of_forall_mem_closure`). Conversely, a
`C^{k,α}` reading on the open chart image is such a local bound at each of its points.

To produce a section from a `𝒞^{k+α}` distributional section `T`, reconstruct `T` from its
localizations `χᵢ Tᵢⱼ` for the square chart partition built from `A` and a partition of unity
(`TauCeti.FiniteBundleAtlas.dualDensitySquareChartPartition`). They lie in `𝒞^{k+α} ⊆ 𝒞^α`, so
each is a bounded `α`-Hölder function `gᵢⱼ`
(`TemperedDistribution.memBesov_iff_exists_holderSpace`).
The section reading as `χᵢ c⁻¹ ∑ⱼ Re gᵢⱼ eⱼ` in chart `i` and vanishing off its domain is
continuous, where `eⱼ` is the predual basis of the model fibre and `c` the factor between two Haar
measures. Computing the distributional section of a section supported in one chart as an integral
over the chart image (`TauCeti.FiniteBundleAtlas.ofSection_apply_of_forall_notMem_eq_zero`) shows
that the sum of these sections has distributional section `T`. Being continuous, it lies in
`C^{k,α}(V)` by the first part.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (3.32)–(3.34) (the Zygmund spaces and the Hölder spaces).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped NNReal ENNReal Manifold ContDiff Topology

universe u

namespace TauCeti.FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} {κ : Type*} [Fintype κ]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (φ : ContDiffBump (0 : E)) {k : ℕ} {α : ℝ≥0} {s : ∀ x, V x}

/-- **Hölder sections are Hölder–Zygmund.** For `α ≤ 1`, the distributional section of a section
with `C^{k,α}` readings in the charts of `A` is `B^{k+α}_{∞,∞}`, that is in the Hölder–Zygmund
space `𝒞^{k+α}`, with respect to every square chart partition `B` of the dual-density bundle. -/
theorem MemHolderSection.memBesov_ofSection (hα : α ≤ 1) (h : A.MemHolderSection k α s) :
    B.MemBesov φ (k + α) ∞ ∞ (BundleDistribution.ofSection 𝓘(ℝ, E) F s) := by
  have hs := h.continuous
  rw [B.memBesov_iff_forall_isLocallyMemBesovAt]
  intro x
  obtain ⟨i, hi⟩ := A.exists_mem_dom x
  obtain ⟨f, hf⟩ := memHolderSection_iff.1 h i
  set c := baseSetChart (F →L[ℝ] ℝ) 𝓘(ℝ, E) (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
    (A.center i)
  have hcα : ∀ y ∈ c.source, c y = extChartAt 𝓘(ℝ, E) (A.center i) y := fun y _ ↦ by
    rw [coe_baseSetChart]
  have hx : x ∈ c.source := A.dom_subset_baseSetChart_source i hi
  have hcx : c x = A.chart i x := by
    rw [coe_baseSetChart, extChartAt_model_apply_eq_chartAt_apply]
  rw [BundleDistribution.isLocallyMemBesovAt_ofSection_iff (contMDiffOn_baseSetChart _ _)
    (contMDiffOn_baseSetChart_symm _ _) (baseSetChart_source_subset _ _) hcα
    (hs.locallyIntegrableSection _) hx]
  intro ℓ
  refine (Distribution.IsLocallyCkHolderAt.isLocallyMemBesovAt φ ?_)
  -- The reading `A.coord i s` is `C^{k,α}` on the open chart image, a neighbourhood of `c x`.
  refine (Distribution.forall_isLocallyCkHolderAt_ofFun_iff
    (((hs.locallyIntegrableSection _).locallyIntegrableOn_target c (baseSetChart_source_subset _ _)
      hcα).of_isAddHaarMeasure _) (c.open_target.mem_nhds (c.map_source hx))
    ((hs.continuousOn_localRep _ _).mono (target_subset_inter_preimage_baseSet c
      (baseSetChart_source_subset _ _) hcα)) (c.map_source hx) hα).2 ?_ ℓ
  rw [A.localRep_center, hcx]
  exact ⟨A.image i, (A.image i).isOpen.mem_nhds (A.mem_image.2 ⟨x, hi, rfl⟩),
    f.contDiffOn fun y ↦ (hf y).symm, _, f.holderOnWith_iteratedFDeriv fun y ↦ (hf y).symm⟩

/-- **The Hölder–Zygmund space of sections is the Hölder space.** For `0 < α < 1`, the
distributional section of a continuous section `s` is `B^{k+α}_{∞,∞}`, that is in the
Hölder–Zygmund space `𝒞^{k+α}`, with respect to a square chart partition `B` of the dual-density
bundle exactly when the readings of `s` in the charts of the finite bundle atlas `A` are
`C^{k,α}`. -/
theorem memBesov_ofSection_iff_memHolderSection (hα0 : 0 < α) (hα1 : α < 1)
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) :
    B.MemBesov φ (k + α) ∞ ∞ (BundleDistribution.ofSection 𝓘(ℝ, E) F s) ↔
      A.MemHolderSection k α s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.memBesov_ofSection B φ hα1.le⟩
  rw [B.memBesov_iff_forall_isLocallyMemBesovAt] at h
  -- Near every point of the closure of the image of chart `i`, the reading is `C^k` with
  -- `α`-Hölder `k`-th derivative; these local bounds glue on the chart image.
  refine memHolderSection_iff.2 fun i ↦ exists_eq_coord_of_forall_mem_closure (B := A) i
    fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := A.closure_image_subset_chart_image_closure_dom i hy
  set c := baseSetChart (F →L[ℝ] ℝ) 𝓘(ℝ, E) (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
    (A.center i)
  have hcx : c x = A.chart i x := by
    rw [coe_baseSetChart, extChartAt_model_apply_eq_chartAt_apply]
  obtain ⟨N, hN, hcd, L, hL⟩ :=
    (BundleDistribution.isLocallyMemBesovAt_ofSection_iff_contDiffOn
      (contMDiffOn_baseSetChart _ _) (contMDiffOn_baseSetChart_symm _ _)
      (baseSetChart_source_subset _ _) (fun y _ ↦ by rw [coe_baseSetChart]) hα0 hα1 hs
      (A.closure_dom_subset_baseSetChart_source i hx)).1 (h x)
  rw [hcx] at hN
  rw [A.localRep_center] at hcd hL
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  exact ⟨Metric.ball _ r, Metric.isOpen_ball, Metric.mem_ball_self hr, hcd.mono hrN, r, hr, L,
    hL.mono hrN⟩

/-! ### Every Hölder–Zygmund distributional section comes from a section -/

section Surjective

open MeasureTheory Module
open scoped SchwartzMap Distributions BoundedContinuousFunction

variable (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, E) M univ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- The section `x ↦ ρᵢ(x) • σ(x)`, for the section `σ` reading as `G` in chart `i`, is
continuous when `G` is and `ρᵢ` is supported in the domain of chart `i`. -/
private theorem continuous_sqrtNormalized_smul_chartSection (hρ : ρ.IsSubordinate A.dom)
    (i : Fin A.n) {G : E → F} (hG : Continuous G) :
    Continuous fun x ↦
      TotalSpace.mk' F x (ρ.sqrtNormalized i x • A.chartSection i G x) := by
  refine ContinuousOn.smul_section_of_tsupport (ρ.sqrtNormalized i).contMDiff.continuous
    (A.isOpen_dom i) (hρ.tsupport_sqrtNormalized_subset i) ?_
  rw [(A.triv i).continuousOn_section_iff (A.dom_subset_baseSet i)]
  exact (hG.comp_continuousOn ((A.chart i).continuousOn.mono
    (A.dom_subset_chart_source i))).congr fun x hx ↦ triv_chartSection G hx

/-- The chart reading `y ↦ c • ∑ⱼ Re (gⱼ y) • eⱼ` assembled from the real parts of complex
functions `gⱼ`, one for each vector of the fixed basis of `F →L[ℝ] ℝ`, against the predual basis
`eⱼ` of `F`. -/
private def chartReading (c : ℝ) (g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → E → ℂ) (y : E) : F :=
  c • ∑ j, (g j y).re • (finBasis ℝ (F →L[ℝ] ℝ)).predualVector j

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_chartReading (c : ℝ) {g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → E → ℂ}
    (hg : ∀ j, Continuous (g j)) : Continuous (chartReading c g) :=
  continuous_const.smul (continuous_finsetSum _ fun j _ ↦
    (Complex.continuous_re.comp (hg j)).smul continuous_const)

variable (hρ : ρ.IsSubordinate A.dom)

local notation "𝒫" => A.dualDensitySquareChartPartition ρ hρ

/-- **Reconstruction in one chart.** Let `c` be the factor between the Haar measure of the fixed
basis of `E` and `volume`. For bounded continuous functions `gⱼ`, the section supported in chart
`i` that reads as `ρᵢ • c⁻¹ • ∑ⱼ Re gⱼ • eⱼ` pairs a test `ψ` as the sum over `j` of the real
parts of the regular distributions of `gⱼ` at the localizations `ψᵢⱼ`. -/
private theorem ofSection_sqrtNormalized_smul_chartSection_apply (i : Fin A.n)
    (g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → E →ᵇ ℂ) (ψ : DualDensityTest 𝓘(ℝ, E) M F V) :
    BundleDistribution.ofSection 𝓘(ℝ, E) F (fun x ↦ ρ.sqrtNormalized i x •
      A.chartSection i (chartReading
        (Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E) : ℝ)⁻¹
        fun j y ↦ g j y) x) ψ =
      ∑ j, (((BoundedContinuousFunction.toLpTop volume ℂ (g j) : Lp ℂ ∞ volume) : 𝓢'(E, ℂ))
        ((𝒫).testLocalization i j ψ)).re := by
  set c := Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E)
  have hc : c ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
    (finBasis ℝ E).addHaar volume).ne'
  have hμ : (finBasis ℝ E).addHaar = c • (volume : Measure E) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hs := continuous_sqrtNormalized_smul_chartSection ρ hρ i
    (continuous_chartReading (c : ℝ)⁻¹ fun j ↦ (g j).continuous)
  have hint (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) :
      Integrable (fun y ↦ ((𝒫).testLocalization i j ψ y •
        (BoundedContinuousFunction.toLpTop volume ℂ (g j) : Lp ℂ ∞ volume) y).re) volume :=
    (Lp.integrable_schwartzMap_smul ((𝒫).testLocalization i j ψ)
      (BoundedContinuousFunction.toLpTop volume ℂ (g j))).re
  -- Both sides are integrals over the image of chart `i`.
  rw [A.ofSection_apply_of_forall_notMem_eq_zero (hs.locallyIntegrableSection _) (fun x hx ↦ by
      rw [chartSection_eq_zero fun h ↦ absurd h hx, smul_zero]) ψ, hμ, Measure.restrict_smul,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← integral_const_mul]
  have hre (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) :
      (((BoundedContinuousFunction.toLpTop volume ℂ (g j) : Lp ℂ ∞ volume) : 𝓢'(E, ℂ))
        ((𝒫).testLocalization i j ψ)).re = ∫ y, ((𝒫).testLocalization i j ψ y •
          (BoundedContinuousFunction.toLpTop volume ℂ (g j) : Lp ℂ ∞ volume) y).re := by
    rw [Lp.toTemperedDistribution_apply]
    exact (integral_re (Lp.integrable_schwartzMap_smul ((𝒫).testLocalization i j ψ)
      (BoundedContinuousFunction.toLpTop volume ℂ (g j)))).symm
  simp_rw [hre]
  rw [← integral_finsetSum _ fun j _ ↦ hint j]
  conv_rhs => rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    fun y hy ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [(𝒫).testLocalization_apply_eq_zero i j ψ fun hyc ↦
        A.dualDensitySquareChartPartition_cutoff_symm_eq_zero ρ hρ i hyc hy, zero_smul,
        Complex.zero_re]]
  refine setIntegral_congr_ae (A.image i).isOpen.measurableSet ?_
  filter_upwards [ae_all_iff.2 fun j ↦ BoundedContinuousFunction.coeFn_toLpTop
    (μ := (volume : Measure E)) (𝕜 := ℂ) (g j)] with y hy hyi
  have hyc : y ∈ ((𝒫).chartData i).chart.target := by
    simpa using A.image_subset_dualDensityCenterChart_target i hyi
  rw [A.coord_fun_smul i _ _ hyi, coord_chartSection _ hyi, chartReading]
  simp only [map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(𝒫).testLocalization_apply_of_mem i j ψ hyc, hy j,
    FiniteBundleAtlas.dualDensitySquareChartPartition_chartData_chart,
    A.dualDensityCenterChart_symm_apply i (by simpa using hyc)]
  simp only [Module.Basis.apply_predualVector, Complex.re_ofReal_mul,
    FiniteBundleAtlas.dualDensitySquareChartPartition_cutoff,
    FiniteBundleAtlas.dualDensitySquareChartPartition_chartData_trivialization]
  field_simp

end Surjective

open MeasureTheory Module in
/-- **Hölder–Zygmund distributional sections come from Hölder sections.** For `0 < α < 1`, a
distributional section of `V` that is `B^{k+α}_{∞,∞}`, that is in the Hölder–Zygmund space
`𝒞^{k+α}`, with respect to a square chart partition `B` of the dual-density bundle is the
distributional section of a section whose readings in the charts of the finite bundle atlas `A` are
`C^{k,α}`. -/
theorem exists_memHolderSection_ofSection_eq (hα0 : 0 < α) (hα1 : α < 1)
    {T : BundleDistribution 𝓘(ℝ, E) M F V} (hT : B.MemBesov φ (k + α) ∞ ∞ T) :
    ∃ s : ∀ x, V x, A.MemHolderSection k α s ∧ BundleDistribution.ofSection 𝓘(ℝ, E) F s = T := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ A.dom
    A.isOpen_dom fun x _ ↦ A.iUnion_dom.symm ▸ mem_univ x
  -- The localizations of `T` are `𝒞^α`, so they are bounded `α`-Hölder functions `gᵢⱼ`.
  have hP : (A.dualDensitySquareChartPartition ρ hρ).MemBesov φ α ∞ ∞ T :=
    ((B.memBesov_iff_memBesov φ _).1 hT).mono (le_add_of_nonneg_left k.cast_nonneg) le_rfl
  choose g hg using fun i j ↦
    (TemperedDistribution.memBesov_iff_exists_holderSpace φ hα0 hα1).1 (hP.localization i j)
  -- The section `∑ᵢ uᵢ`, where `uᵢ` reads as `ρᵢ • c⁻¹ • ∑ⱼ Re gᵢⱼ • eⱼ` in chart `i`.
  set c := Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E)
  let u (i : Fin A.n) : ∀ x, V x := fun x ↦ ρ.sqrtNormalized i x •
    A.chartSection i (chartReading (c : ℝ)⁻¹ fun j y ↦ (g i j).toBoundedContinuousFunction y) x
  have hu (i : Fin A.n) : Continuous fun x ↦ TotalSpace.mk' F x (u i x) :=
    continuous_sqrtNormalized_smul_chartSection ρ hρ i
      (continuous_chartReading _ fun j ↦ (g i j).toBoundedContinuousFunction.continuous)
  have hs : Continuous fun x ↦ TotalSpace.mk' F x (∑ i, u i x) :=
    continuous_iff_continuousAt.2 fun x ↦ ContinuousAt.sum_section ℝ fun i _ ↦ (hu i).continuousAt
  -- It reconstructs `T` from its localizations.
  have hsT : BundleDistribution.ofSection 𝓘(ℝ, E) F (fun x ↦ ∑ i, u i x) = T := by
    ext ψ
    rw [BundleDistribution.ofSection_sum _ fun i _ ↦ (hu i).locallyIntegrableSection _,
      ← (A.dualDensitySquareChartPartition ρ hρ).reconstruction_localization T,
      SquareChartPartition.reconstruction_apply, Fintype.sum_prod_type]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofSection_sqrtNormalized_smul_chartSection_apply ρ hρ i]
    simp_rw [hg i]
  exact ⟨_, (memBesov_ofSection_iff_memHolderSection B φ hα0 hα1 hs).1 (hsT ▸ hT), hsT⟩

/-- **The Hölder–Zygmund distributional sections are the Hölder sections.** For `0 < α < 1`, a
distributional section of `V` is `B^{k+α}_{∞,∞}`, that is in the Hölder–Zygmund space `𝒞^{k+α}`,
with respect to a square chart partition `B` of the dual-density bundle exactly when it is the
distributional section of a section whose readings in the charts of the finite bundle atlas `A`
are `C^{k,α}`. -/
theorem memBesov_iff_exists_memHolderSection_ofSection_eq (hα0 : 0 < α) (hα1 : α < 1)
    {T : BundleDistribution 𝓘(ℝ, E) M F V} :
    B.MemBesov φ (k + α) ∞ ∞ T ↔
      ∃ s : ∀ x, V x, A.MemHolderSection k α s ∧ BundleDistribution.ofSection 𝓘(ℝ, E) F s = T :=
  ⟨exists_memHolderSection_ofSection_eq B φ hα0 hα1, fun ⟨_, hs, hsT⟩ ↦
    hsT ▸ hs.memBesov_ofSection B φ hα1.le⟩

end TauCeti.FiniteBundleAtlas
