/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.BaseSetChart
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.BundleDistribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Besov
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalBesov.OfSection
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Algebra.OpenMapping.FSpace
import TauCeti.Topology.VectorBundle.Section.Basic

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
(`TauCeti.FiniteBundleAtlas.memBesov_iff_exists_memHolderSection_ofSection_eq`), equivalently
the distributional sections that are `𝒞^{k+α}` near every point
(`TauCeti.FiniteBundleAtlas.exists_memHolderSection_ofSection_eq_iff_forall_isLocallyMemBesovAt`).

Continuity is what makes the converse a statement about `s` itself: the Zygmund regularity of
`ofSection s` sees `s` only almost everywhere, and a section in `C^{k,α}(V)` is continuous
(`TauCeti.FiniteBundleAtlas.MemHolderSection.continuous`).

The identification holds with equivalent norms. An element `w` of `C^{k,α}(V)` acts on tests as the
distributional section of its section (`TauCeti.HolderSection.toBundleDistribution`), which
determines `w` (`TauCeti.HolderSection.toBundleDistribution_injective`), and each evaluation
`w ↦ toBundleDistribution w ψ` is continuous
(`TauCeti.HolderSection.continuous_toBundleDistribution_apply`). For `0 < α < 1`, sending `w` to
the element of `B^{k+α}_{∞,∞}` representing its distributional section is therefore an isomorphism
of Banach spaces `C^{k,α}(V) ≃ B^{k+α}_{∞,∞}`
(`TauCeti.FiniteBundleAtlas.holderSectionEquivBesovSpace`), by the closed graph theorem.

## The argument

Both sides are local. Being `𝒞^{k+α}` with respect to `B` is being `𝒞^{k+α}` near every point
(`TauCeti.SquareChartPartition.memBesov_iff_forall_isLocallyMemBesovAt`), whatever the chart in
which this is read. The chart `A.dualDensityCenterChart i` is defined on the closure of `A.dom i`
(`TauCeti.FiniteBundleAtlas.closure_dom_subset_dualDensityCenterChart_source`) and agrees there
with `A.chart i`. In this chart, the local condition says that the reading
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
measures. Each of them pairs a test as the sum of the real parts of the `gᵢⱼ` at its localizations
(`TauCeti.FiniteBundleAtlas.ofSection_apply_eq_sum_re_testLocalization`), so the sum of these
sections has distributional section `T`. Being continuous, it lies in `C^{k,α}(V)` by the first
part. The same construction gives a `Cⁿ` section when the localizations are `Cⁿ` functions
(`TauCeti.FiniteBundleAtlas.exists_contMDiff_ofSection_eq_of_localization_eq`).

For the norms, the evaluation of the distributional section of `w` at a test `ψ` is bounded by a
multiple of the supremum of the readings of `w` in the charts of `A`
(`TauCeti.FiniteBundleAtlas.exists_abs_ofSection_apply_le`), which is at most `‖w‖`. The linear
bijection `C^{k,α}(V) → B^{k+α}_{∞,∞}` thus has a closed graph, since both spaces map test by test
continuously and injectively into the distributional sections
(`LinearMap.continuous_of_injective_comp_eq`), and its inverse is continuous by the open mapping
theorem.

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

namespace TauCeti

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

namespace FiniteBundleAtlas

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
  have hx : x ∈ c.source := A.dom_subset_dualDensityCenterChart_source i hi
  have hcx : c x = A.chart i x := by
    rw [coe_baseSetChart, extChartAt_model_apply_eq_chartAt_apply]
  rw [BundleDistribution.isLocallyMemBesovAt_ofSection_iff (contMDiffOn_baseSetChart _ _)
    (contMDiffOn_baseSetChart_symm _ _) (baseSetChart_source_subset _ _) hcα
    (hs.locallyIntegrableSection _) hx]
  intro ℓ
  refine (Distribution.IsLocallyCkHolderAt.isLocallyMemBesovAt φ ?_)
  -- The reading `A.coord i s` is `C^{k,α}` on the open chart image, a neighbourhood of `c x`.
  have ht := baseSetChart_target_dualDensity (I := 𝓘(ℝ, E)) (G := F) (W := V) (A.center i)
  refine (Distribution.forall_isLocallyCkHolderAt_ofFun_iff
    ((((hs.locallyIntegrableSection _).locallyIntegrableOn _).mono_set ht.le).of_isAddHaarMeasure _)
    (c.open_target.mem_nhds (c.map_source hx))
    ((hs.continuousOn_localRep _ _).mono ht.le) (c.map_source hx) hα).2 ?_ ℓ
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
      (A.closure_dom_subset_dualDensityCenterChart_source i hx)).1 (h x)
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

variable (hρ : ρ.IsSubordinate A.dom)

local notation "𝒫" => A.dualDensitySquareChartPartition ρ hρ

/-- **Reconstruction in one chart.** Let `c` be the factor between the Haar measure of the fixed
basis of `E` and `volume`. For bounded continuous functions `gⱼ`, the section supported in chart
`i` that reads as `ρᵢ • c⁻¹ • ∑ⱼ Re gⱼ • eⱼ` pairs a test `ψ` as the sum over `j` of the real
parts of the regular distributions of `gⱼ` at the localizations `ψᵢⱼ`. -/
private theorem ofSection_sqrtNormalized_smul_chartSection_apply (i : Fin A.n)
    (g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → E →ᵇ ℂ)
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (ρ.sqrtNormalized i x •
      A.chartSection i ((finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector
        (Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E) : ℝ)⁻¹
        fun j y ↦ g j y) x))
    (ψ : DualDensityTest 𝓘(ℝ, E) M F V) :
    BundleDistribution.ofSection 𝓘(ℝ, E) F (fun x ↦ ρ.sqrtNormalized i x •
      A.chartSection i ((finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector
        (Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E) : ℝ)⁻¹
        fun j y ↦ g j y) x) ψ =
      ∑ j, (((BoundedContinuousFunction.toLpTop volume ℂ (g j) : Lp ℂ ∞ volume) : 𝓢'(E, ℂ))
        ((𝒫).testLocalization i j ψ)).re := by
  refine A.ofSection_apply_eq_sum_re_testLocalization ρ hρ (hs.locallyIntegrableSection _)
    (fun x hx ↦ by rw [chartSection_eq_zero fun h ↦ absurd h hx, smul_zero]) ?_ ψ
  filter_upwards [ae_restrict_of_ae (ae_all_iff.2 fun j ↦ BoundedContinuousFunction.coeFn_toLpTop
    (μ := (volume : Measure E)) (𝕜 := ℂ) (g j)),
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y hy hyi
  rw [A.coord_sqrtNormalized_smul_chartSection ρ hρ _ hyi]
  simp only [Basis.sumReSmulPredualVector_apply, hy]

/-- **Sections from regular localizations.** Let `T` be a distributional section of `V` whose
localizations, for the square chart partition built from the finite bundle atlas `A` and a
subordinate partition of unity, are the tempered distributions of bounded continuous functions
`gᵢⱼ` of class `Cⁿ`. Then `T` is the distributional section of a `Cⁿ` section. -/
theorem exists_contMDiff_ofSection_eq_of_localization_eq {n : ℕ∞}
    {T : BundleDistribution 𝓘(ℝ, E) M F V} {g : Fin A.n → Fin (finrank ℝ (F →L[ℝ] ℝ)) → E →ᵇ ℂ}
    (hg : ∀ i j, (𝒫).localization i j T =
      ((BoundedContinuousFunction.toLpTop volume ℂ (g i j) : Lp ℂ ∞ volume) : 𝓢'(E, ℂ)))
    (hgn : ∀ i j, ContDiff ℝ n (g i j)) :
    ∃ s : ∀ x, V x, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n
      (fun x ↦ TotalSpace.mk' F x (s x)) ∧ BundleDistribution.ofSection 𝓘(ℝ, E) F s = T := by
  -- The section `∑ᵢ uᵢ`, where `uᵢ` reads as `ρᵢ • c⁻¹ • ∑ⱼ Re gᵢⱼ • eⱼ` in chart `i`.
  set c := Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E)
  let u (i : Fin A.n) : ∀ x, V x := fun x ↦ ρ.sqrtNormalized i x •
    A.chartSection i
      ((finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector (c : ℝ)⁻¹ fun j y ↦ g i j y) x
  have := IsManifold.of_le (I := 𝓘(ℝ, E)) (M := M) (m := n) (n := ∞) (by exact_mod_cast le_top)
  have := ContMDiffVectorBundle.of_le (F := F) (E := V) (IB := 𝓘(ℝ, E)) (m := n) (n := ∞)
    (by exact_mod_cast le_top)
  have hG (i : Fin A.n) : ContDiff ℝ n
      ((finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector (c : ℝ)⁻¹ fun j y ↦ g i j y) := by
    rw [funext (Basis.sumReSmulPredualVector_apply _ _ _)]
    exact contDiff_const.smul (.sum fun j _ ↦
      (Complex.reCLM.contDiff.comp (hgn i j)).smul contDiff_const)
  have hu (i : Fin A.n) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n
      fun x ↦ TotalSpace.mk' F x (u i x) :=
    A.contMDiff_smul_chartSection ((ρ.sqrtNormalized i).contMDiff.of_le (by exact_mod_cast le_top))
      (A.image i).isOpen
      ((hρ.tsupport_sqrtNormalized_subset i).trans (A.dom_subset_dom_inter_preimage_image i))
      (hG i).contDiffOn
  refine ⟨fun x ↦ ∑ i, u i x, .sum_section fun i _ ↦ hu i, ?_⟩
  -- It reconstructs `T` from its localizations.
  ext ψ
  rw [BundleDistribution.ofSection_sum _ fun i _ ↦ (hu i).continuous.locallyIntegrableSection _,
    ← (𝒫).reconstruction_localization T,
    SquareChartPartition.reconstruction_apply, Fintype.sum_prod_type]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ofSection_sqrtNormalized_smul_chartSection_apply ρ hρ i _ (hu i).continuous]
  simp_rw [hg i]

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
  obtain ⟨s, hs, hsT⟩ := A.exists_contMDiff_ofSection_eq_of_localization_eq ρ hρ (n := 0)
    (g := fun i j ↦ (g i j).toBoundedContinuousFunction) (fun i j ↦ (hg i j).symm)
    fun i j ↦ contDiff_zero.2 (g i j).toBoundedContinuousFunction.continuous
  exact ⟨s, (memBesov_ofSection_iff_memHolderSection B φ hα0 hα1
    (contMDiff_zero_iff.1 hs)).1 (hsT ▸ hT), hsT⟩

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

variable (A) in
/-- **The Hölder distributional sections are the locally Hölder–Zygmund ones.** For `0 < α < 1`,
a distributional section of `V` is the distributional section of a section whose readings in the
charts of the finite bundle atlas `A` are `C^{k,α}` exactly when it is `B^{k+α}_{∞,∞}`, that is in
the local Hölder–Zygmund space `𝒞^{k+α}_loc`, near every point. -/
theorem exists_memHolderSection_ofSection_eq_iff_forall_isLocallyMemBesovAt (hα0 : 0 < α)
    (hα1 : α < 1) {T : BundleDistribution 𝓘(ℝ, E) M F V} :
    (∃ s : ∀ x, V x, A.MemHolderSection k α s ∧ BundleDistribution.ofSection 𝓘(ℝ, E) F s = T) ↔
      ∀ x, BundleTest.IsLocallyMemBesovAt φ (k + α) ∞ ∞ T x := by
  have := A.compactSpace
  -- A square chart partition of the dual-density bundle, on which the Besov spaces are read.
  obtain ⟨_, ⟨C⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, E)) (M := M) (F := F →L[ℝ] ℝ)
    (V := fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  rw [← memBesov_iff_exists_memHolderSection_ofSection_eq C φ hα0 hα1,
    C.memBesov_iff_forall_isLocallyMemBesovAt φ]

end FiniteBundleAtlas

/-! ### The Banach space isomorphism `C^{k,α}(V) ≃ 𝒞^{k+α}` -/

namespace HolderSection

/-- **Hölder sections are Hölder–Zygmund.** For `α ≤ 1`, the distributional section of an element
of `C^{k,α}(V)` is `B^{k+α}_{∞,∞}` with respect to every square chart partition `B` of the
dual-density bundle. -/
theorem memBesov_toBundleDistribution (hα : α ≤ 1) (w : HolderSection A k α) :
    B.MemBesov φ (k + α) ∞ ∞ (toBundleDistribution A k α w) := by
  rw [toBundleDistribution_apply]
  exact (FiniteBundleAtlas.memHolderSection_toSection w).memBesov_ofSection B φ hα

end HolderSection

namespace FiniteBundleAtlas

/-- The element of `B^{k+α}_{∞,∞}` representing the distributional section of an element of
`C^{k,α}(V)`, as a linear map. -/
private def holderSectionLinearMap (hα : α ≤ 1) :
    HolderSection A k α →ₗ[ℝ] B.besovSpace φ (k + α) ∞ ∞ where
  toFun w := B.ofMemBesov φ (HolderSection.memBesov_toBundleDistribution B φ hα w)
  map_add' w w' := B.besovToDistribution_injective φ (by
    simp only [map_add, SquareChartPartition.besovToDistribution_ofMemBesov])
  map_smul' c w := B.besovToDistribution_injective φ (by
    simp only [map_smul, SquareChartPartition.besovToDistribution_ofMemBesov, RingHom.id_apply])

private theorem besovToDistribution_holderSectionLinearMap (hα : α ≤ 1) (w : HolderSection A k α) :
    B.besovToDistribution φ (k + α) ∞ ∞ (holderSectionLinearMap B φ hα w) =
      HolderSection.toBundleDistribution A k α w :=
  B.besovToDistribution_ofMemBesov φ _

/-- For `0 < α < 1` the linear map `C^{k,α}(V) → B^{k+α}_{∞,∞}` is bijective: it is injective since
continuous sections are determined by their distributional sections, and surjective since every
Hölder–Zygmund distributional section comes from a Hölder section. -/
private theorem bijective_holderSectionLinearMap (hα0 : 0 < α) (hα1 : α < 1) :
    Function.Bijective (holderSectionLinearMap (A := A) (k := k) B φ hα1.le) := by
  refine ⟨fun w w' h ↦ HolderSection.toBundleDistribution_injective ?_, fun u ↦ ?_⟩
  · rw [← besovToDistribution_holderSectionLinearMap B φ hα1.le w, h,
      besovToDistribution_holderSectionLinearMap]
  · obtain ⟨s, hs, hsu⟩ :=
      exists_memHolderSection_ofSection_eq (A := A) B φ hα0 hα1
        (B.memBesov_besovToDistribution φ u)
    refine ⟨HolderSection.ofSection s hs, B.besovToDistribution_injective φ ?_⟩
    rw [besovToDistribution_holderSectionLinearMap, HolderSection.toBundleDistribution_apply,
      HolderSection.toSection_ofSection, hsu]

/-- For `0 < α < 1`, the linear map `C^{k,α}(V) → B^{k+α}_{∞,∞}` as a linear equivalence. -/
private def holderSectionLinearEquiv (hα0 : 0 < α) (hα1 : α < 1) :
    HolderSection A k α ≃ₗ[ℝ] B.besovSpace φ (k + α) ∞ ∞ :=
  LinearEquiv.ofBijective _ (bijective_holderSectionLinearMap B φ hα0 hα1)

private theorem besovToDistribution_holderSectionLinearEquiv (hα0 : 0 < α) (hα1 : α < 1)
    (w : HolderSection A k α) :
    B.besovToDistribution φ (k + α) ∞ ∞ (holderSectionLinearEquiv B φ hα0 hα1 w) =
      HolderSection.toBundleDistribution A k α w := by
  rw [holderSectionLinearEquiv, LinearEquiv.ofBijective_apply,
    besovToDistribution_holderSectionLinearMap]

variable (A) in
/-- **`C^{k,α}(V) = 𝒞^{k+α}` with equivalent norms.** For `0 < α < 1`, the Hölder space
`C^{k,α}(V)` of a finite bundle atlas `A` and the Hölder–Zygmund space `B^{k+α}_{∞,∞}` of a square
chart partition `B` of the dual-density bundle `V →L |Λ|` are isomorphic as Banach spaces, through
the map sending an element of `C^{k,α}(V)` to the element of `B^{k+α}_{∞,∞}` representing its
distributional section
(`TauCeti.FiniteBundleAtlas.besovToDistribution_holderSectionEquivBesovSpace_apply`). So the
`C^{k,α}(V)` norm of `w` and the `B^{k+α}_{∞,∞}` norm of its distributional section are
equivalent. -/
def holderSectionEquivBesovSpace (hα0 : 0 < α) (hα1 : α < 1) :
    HolderSection A k α ≃L[ℝ] B.besovSpace φ (k + α) ∞ ∞ :=
  (holderSectionLinearEquiv B φ hα0 hα1).toContinuousLinearEquivOfContinuous
    ((holderSectionLinearEquiv B φ hα0 hα1).toLinearMap.continuous_of_injective_comp_eq
      (continuous_pi HolderSection.continuous_toBundleDistribution_apply)
      (continuous_pi (B.continuous_besovToDistribution_apply φ (k + α) ∞ ∞))
      (DFunLike.coe_injective.comp (B.besovToDistribution_injective φ))
      fun w ↦ congrArg DFunLike.coe (besovToDistribution_holderSectionLinearEquiv B φ hα0 hα1 w))

/-- The isomorphism `C^{k,α}(V) ≃ B^{k+α}_{∞,∞}` keeps the distributional section. -/
@[simp]
theorem besovToDistribution_holderSectionEquivBesovSpace_apply (hα0 : 0 < α) (hα1 : α < 1)
    (w : HolderSection A k α) :
    B.besovToDistribution φ (k + α) ∞ ∞ (A.holderSectionEquivBesovSpace B φ hα0 hα1 w) =
      HolderSection.toBundleDistribution A k α w := by
  rw [holderSectionEquivBesovSpace, LinearEquiv.coeFn_toContinuousLinearEquivOfContinuous,
    besovToDistribution_holderSectionLinearEquiv]

/-- The inverse isomorphism `B^{k+α}_{∞,∞} ≃ C^{k,α}(V)` keeps the distributional section. -/
@[simp]
theorem toBundleDistribution_holderSectionEquivBesovSpace_symm_apply (hα0 : 0 < α) (hα1 : α < 1)
    (u : B.besovSpace φ (k + α) ∞ ∞) :
    HolderSection.toBundleDistribution A k α ((A.holderSectionEquivBesovSpace B φ hα0 hα1).symm u) =
      B.besovToDistribution φ (k + α) ∞ ∞ u := by
  rw [← besovToDistribution_holderSectionEquivBesovSpace_apply B φ hα0 hα1,
    ContinuousLinearEquiv.apply_symm_apply]

end FiniteBundleAtlas

end TauCeti
