/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AEZeroOff
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.BesselPotential
import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Local
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.BaseSetChart
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.OfSection
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# `H^{k,p}` distributional sections are `W^{k,p}` sections

Let `M` be a smooth Hausdorff manifold without boundary modelled on a finite-dimensional real inner
product space `E`, let `V → M` be a smooth real vector bundle with finite-dimensional model fibre
`F`, and let `A` be a finite bundle atlas, so that `M` is compact. Let `1 < p < ∞` and let `k` be a
natural number. The distributional section of an element of the Sobolev space `W^{k,p}(V)` of
`TauCeti.SobolevSection` is `H^{k,p}` with respect to every square chart partition `B` of the
dual-density bundle `V →L |Λ|` (`TauCeti.SobolevSection.memBesselPotential_toBundleDistribution`).
This file proves the converse: every distributional section that is `H^{k,p}` with respect to `B`
is the distributional section of an element of `W^{k,p}(V)`
(`TauCeti.SobolevSection.exists_toBundleDistribution_eq`). So the two scales agree at integer
orders: the embedding `W^{k,p}(V) → H^{k,p}(V)` of `TauCeti.SobolevSection.toBesselPotentialSpace`
is an isomorphism of Banach spaces (`TauCeti.SobolevSection.toBesselPotentialSpaceEquiv`), and the
`W^{k,p}` norm of a section is bounded by a constant multiple of its `H^{k,p}` norm
(`TauCeti.SobolevSection.exists_norm_le_mul_norm_ofMemBesselPotential`). For `p = 2` the
distributional sections that are `H^k` are exactly those of `W^{k,2}(V)`
(`TauCeti.SobolevSection.memSobolev_iff_exists_toBundleDistribution_eq`).

## The argument

**A section.** A distributional section `T` that is `H^{0,p}` comes from a locally integrable
section (`TauCeti.FiniteBundleAtlas.exists_ofSection_eq_of_memBesselPotential`). Take the square
chart partition built from `A` and a partition of unity `ρ`
(`TauCeti.FiniteBundleAtlas.dualDensitySquareChartPartition`), with cutoffs `χᵢ`. The
localizations `χᵢ Tᵢⱼ` of `T` lie in `H^{0,p}(E, ℂ) = Lᵖ`, so they are `Lᵖ` functions `gᵢⱼ`. The
section supported in chart `i` that reads as `χᵢ c⁻¹ ∑ⱼ Re gᵢⱼ eⱼ` there, where `eⱼ` is the
predual basis of the model fibre and `c` the factor between the Haar measure of the fixed basis of
`E` and `volume`, is locally integrable: its reading in chart `i` is an `Lᵖ` function, and it
vanishes off the support of the cutoff, a closed subset of the domain of chart `i`. It pairs a test
as the sum of the real parts of the `gᵢⱼ` at the localizations of the test
(`TauCeti.FiniteBundleAtlas.ofSection_apply_eq_sum_re_testLocalization`), so the sum of these
sections over the charts reconstructs `T`.

**Its readings are `W^{k,p}`.** If `T = ofSection s` is moreover `H^{k,p}`, it is `H^{k,p}` near
every point of `M`
(`TauCeti.SquareChartPartition.memBesselPotential_iff_forall_isLocallyMemSobolevAt`).
Read in the chart at the centre of chart `i` of `A`, which is defined on the closure of the domain
of chart `i`, every real component of the reading of `s` is then `H^{k,p}` near every point of the
compact closure of the chart image
(`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_iff`). By the local form of Calderón's
theorem, glued over that compact set
(`Distribution.forall_isLocallyMemSobolevAt_ofFun_iff_exists_wkp`), the component agrees on a
neighbourhood of the closure with an element of `W^{k,p}`, whose restriction to the chart image is
the chart datum of an element of `W^{k,p}(V)` with distributional section `T`.

The isomorphism then follows from the open mapping theorem.

## Main results

* `TauCeti.SobolevSection.toBundleDistribution_apply_of_mem_aeZeroOff`: chart evaluation
  of a Sobolev section whose support lies inside one chart.
* `TauCeti.FiniteBundleAtlas.exists_ofSection_eq_of_memBesselPotential`: an `H^{0,p}`
  distributional section is the distributional section of a locally integrable section.
* `TauCeti.SquareChartPartition.exists_ofSection_eq_besselPotentialToDistribution` and
  `TauCeti.SquareChartPartition.exists_ofSection_eq_toDistribution`: its consequence that every
  element of `H^{s,p}(V)`, respectively of `H^s(V)`, with `s ≥ 0` is given by a locally integrable
  section.
* `TauCeti.SobolevSection.exists_toBundleDistribution_eq`: an `H^{k,p}` distributional section is
  the distributional section of an element of `W^{k,p}(V)`, and
  `TauCeti.SobolevSection.memBesselPotential_iff_exists_toBundleDistribution_eq` the resulting
  characterization; `TauCeti.SobolevSection.memSobolev_iff_exists_toBundleDistribution_eq` is its
  case `p = 2`.
* `TauCeti.SobolevSection.toBesselPotentialSpaceEquiv`: the isomorphism `W^{k,p}(V) ≃ H^{k,p}(V)`.
* `TauCeti.SobolevSection.exists_norm_le_mul_norm_ofMemBesselPotential`: the norm estimate
  `‖w‖_{W^{k,p}} ≤ C ‖w‖_{H^{k,p}}`.

## References

* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture II (the spaces `H^{s,p}` and their identification with `W^{k,p}` at integer orders).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set Filter TopologicalSpace
open scoped ENNReal NNReal ContDiff Manifold Distributions SchwartzMap

universe u

namespace TauCeti.SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V)

/-- For a Sobolev section vanishing almost everywhere off a subset of the domain of chart `i`,
its distributional evaluation at `φ` is the integral over the chart image, for the Haar measure of
the fixed basis of `E`, of the reading of `φ` in the preferred trivialization at the centre applied
to the chart data of `w`. -/
theorem toBundleDistribution_apply_of_mem_aeZeroOff
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {L : Set M} {i : Fin A.n}
    (hL : L ⊆ A.dom i) {w : SobolevSection A μ p k} (hw : w ∈ aeZeroOff A μ p k L)
    (φ : DualDensityTest 𝓘(ℝ, E) M F V) :
    toBundleDistribution A μ p k w φ = ∫ y in A.image i,
      (trivializationAt (F →L[ℝ] ℝ)
        (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)
        ⟨(A.chart i).symm y, φ ((A.chart i).symm y)⟩).2
        (A.sectionChartData.chartValueL μ p k i w y) ∂(finBasis ℝ E).addHaar := by
  have := A.compactSpace
  obtain ⟨s, hs, hs0⟩ := exists_ae_eq_coord_eq_zero_off hw
  rw [toBundleDistribution_eq_ofSection hs, A.ofSection_apply_of_forall_notMem_eq_zero
    (locallyIntegrableSection hs) fun x hx ↦ hs0 x fun h ↦ hx (hL h)]
  refine integral_congr_ae ?_
  filter_upwards [((Measure.absolutelyContinuous_isAddHaarMeasure (finBasis ℝ E).addHaar
    μ).restrict _).ae_le (hs i)] with y hy
  rw [hy]

end TauCeti.SobolevSection

/-! ### `H^{0,p}` distributional sections come from sections -/

namespace TauCeti.FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V)

section Reconstruction

variable (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, E) M univ) (hρ : ρ.IsSubordinate A.dom)

local notation "𝒫" => A.dualDensitySquareChartPartition ρ hρ

/-- The section supported in chart `i` that reads as `ρᵢ^{1/2} • G` there. -/
private def chartPiece (i : Fin A.n) (G : E → F) : ∀ x, V x :=
  fun x ↦ ρ.sqrtNormalized i x • A.chartSection i G x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem chartPiece_eq_zero {i : Fin A.n} (G : E → F) {x : M}
    (hx : x ∉ tsupport (ρ.sqrtNormalized i)) : chartPiece A ρ i G x = 0 := by
  rw [chartPiece, image_eq_zero_of_notMem_tsupport hx, zero_smul]

omit [T2Space M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- The section `chartPiece` is locally integrable when its reading `χᵢ • G` is locally integrable
on the image of chart `i`: it vanishes off the support of `ρᵢ`, a closed subset of the domain of
chart `i`. -/
private theorem locallyIntegrableSection_chartPiece (i : Fin A.n) {G : E → F}
    (hG : LocallyIntegrableOn (fun y ↦ ((𝒫).chartCutoff i y).re • G y) (A.image i) volume) :
    LocallyIntegrableSection 𝓘(ℝ, E) F (chartPiece A ρ i G) := by
  let K := tsupport (ρ.sqrtNormalized i)
  let D : Option (Fin A.n) → Set M := fun o ↦ o.elim (A.dom i) fun i' ↦ A.dom i' ∩ Kᶜ
  let β : Option (Fin A.n) → M := fun o ↦ A.center (o.getD i)
  have hD (i' : Fin A.n) : IsOpen (A.dom i' ∩ Kᶜ) :=
    (A.isOpen_dom i').inter (isClosed_tsupport _).isOpen_compl
  refine (locallyIntegrableSection_iff_of_iUnion_eq_univ 𝓘(ℝ, E) F β D ?_ ?_ ?_ volume).2 ?_
  · rintro (_ | i')
    exacts [A.isOpen_dom i, hD i']
  · rintro (_ | i')
    exacts [A.dom_subset_firstJetBaseSet i,
      inter_subset_left.trans (A.dom_subset_firstJetBaseSet i')]
  · refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
    by_cases hx : x ∈ K
    · exact ⟨none, hρ.tsupport_sqrtNormalized_subset i hx⟩
    · obtain ⟨i', hi'⟩ := A.exists_mem_dom x
      exact ⟨some i', hi', hx⟩
  · rintro (_ | i')
    -- `change` unfolds the local `β none` and `D none` (`Option.getD` and `Option.elim` on `none`)
    -- to the center and domain of chart `i`, the form `localRep_center` rewrites.
    · change LocallyIntegrableOn (FirstJetBundle.localRep 𝓘(ℝ, E) F (chartPiece A ρ i G)
        (A.center i)) (extChartAt 𝓘(ℝ, E) (A.center i) '' A.dom i) volume
      rw [A.localRep_center, A.image_extChartAt_center]
      exact hG.congr ((ae_restrict_iff' (A.image i).isOpen.measurableSet).2
        (ae_of_all _ fun y hy ↦ (A.coord_sqrtNormalized_smul_chartSection ρ hρ G hy).symm))
    -- Off the support of `ρᵢ` the section vanishes, and so do its readings. As above, `change`
    -- unfolds the local `β (some i')` and `D (some i')` to the center of chart `i'` and the part
    -- of its domain off that support.
    · change LocallyIntegrableOn (FirstJetBundle.localRep 𝓘(ℝ, E) F (chartPiece A ρ i G)
        (A.center i')) (extChartAt 𝓘(ℝ, E) (A.center i') '' (A.dom i' ∩ Kᶜ)) volume
      have himage : extChartAt 𝓘(ℝ, E) (A.center i') '' (A.dom i' ∩ Kᶜ) =
          A.chart i' '' (A.dom i' ∩ Kᶜ) :=
        image_congr fun x _ ↦ extChartAt_model_apply_eq_chartAt_apply x
      have hopen : IsOpen (A.chart i' '' (A.dom i' ∩ Kᶜ)) :=
        (A.chart i').isOpen_image_of_subset_source (hD i')
          (inter_subset_left.trans (A.dom_subset_chart_source i'))
      have hzero : ∀ y ∈ A.chart i' '' (A.dom i' ∩ Kᶜ), A.coord i' (chartPiece A ρ i G) y = 0 := by
        rintro _ ⟨x, ⟨hxi, hxK⟩, rfl⟩
        unfold chartPiece
        rw [A.coord_fun_smul i' _ _ (A.mem_image.2 ⟨x, hxi, rfl⟩),
          (A.chart i').left_inv (A.dom_subset_chart_source i' hxi),
          image_eq_zero_of_notMem_tsupport hxK, zero_smul]
      rw [himage, A.localRep_center]
      exact locallyIntegrableOn_zero.congr ((ae_restrict_iff' hopen.measurableSet).2
        (ae_of_all _ fun y hy ↦ (hzero y hy).symm))

omit [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- For `Lᵖ` functions `gⱼ`, the function `χᵢ • c • ∑ⱼ Re gⱼ • eⱼ` is `Lᵖ`. -/
private theorem memLp_chartCutoff_smul_sumReSmulPredualVector {p : ℝ≥0∞}
    (i : Fin A.n) (c : ℝ) (g : Fin (finrank ℝ (F →L[ℝ] ℝ)) → Lp ℂ p (volume : Measure E)) :
    MemLp (fun y ↦ ((𝒫).chartCutoff i y).re •
      (finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector c (fun j ↦ g j) y) p volume := by
  have hcut : MemLp (fun y ↦ ((𝒫).chartCutoff i y).re) ⊤ (volume : Measure E) :=
    Complex.reCLM.comp_memLp' (((𝒫).chartCutoff i).continuous.memLp_top_of_hasCompactSupport
      ((𝒫).chartCutoff i).hasCompactSupport volume)
  have hmem (j : Fin (finrank ℝ (F →L[ℝ] ℝ))) :
      MemLp (fun y ↦ ((𝒫).chartCutoff i y).re * (c * (g j y).re)) p (volume : Measure E) :=
    hcut.mul ((Complex.reCLM.comp_memLp (g j)).const_mul c)
  have heq : (fun y ↦ ((𝒫).chartCutoff i y).re •
      (finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector c (fun j ↦ g j) y) = fun y ↦ ∑ j,
      (((𝒫).chartCutoff i y).re * (c * (g j y).re)) • (finBasis ℝ (F →L[ℝ] ℝ)).predualVector j := by
    ext y
    simp only [Basis.sumReSmulPredualVector_apply, Finset.smul_sum, smul_smul]
  rw [heq]
  exact memLp_finsetSum _ fun j _ ↦
    ((ContinuousLinearMap.id ℝ ℝ).smulRight
      ((finBasis ℝ (F →L[ℝ] ℝ)).predualVector j)).comp_memLp' (hmem j)

end Reconstruction

include A in
/-- **`H^{0,p}` distributional sections come from sections.** Let `1 < p < ∞`. A distributional
section of `V` that is `H^{0,p}` with respect to a square chart partition `B` of the dual-density
bundle is the distributional section of a locally integrable section. -/
theorem exists_ofSection_eq_of_memBesselPotential [SigmaCompactSpace M] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {κ : Type*} [Fintype κ]
    (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    {T : BundleDistribution 𝓘(ℝ, E) M F V} (hT : B.MemBesselPotential 0 p T) :
    ∃ s : ∀ x, V x, LocallyIntegrableSection 𝓘(ℝ, E) F s ∧
      BundleDistribution.ofSection 𝓘(ℝ, E) F s = T := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ A.dom
    A.isOpen_dom fun x _ ↦ A.iUnion_dom.symm ▸ mem_univ x
  -- The localizations of `T` are `Lᵖ` functions `gᵢⱼ`.
  choose g hg using fun i j ↦ TemperedDistribution.memSobolev_zero_iff.1
    (((B.memBesselPotential_iff_memBesselPotential (A.dualDensitySquareChartPartition ρ hρ) hp
      hp_top).1 hT).localization i j)
  -- The section `∑ᵢ uᵢ`, where `uᵢ` reads as `χᵢ • c⁻¹ • ∑ⱼ Re gᵢⱼ • eⱼ` in chart `i`.
  set c := Measure.addHaarScalarFactor (finBasis ℝ E).addHaar (volume : Measure E)
  let G (i : Fin A.n) : E → F :=
    (finBasis ℝ (F →L[ℝ] ℝ)).sumReSmulPredualVector (c : ℝ)⁻¹ fun j ↦ g i j
  have hu (i : Fin A.n) : LocallyIntegrableSection 𝓘(ℝ, E) F (chartPiece A ρ i (G i)) :=
    locallyIntegrableSection_chartPiece A ρ hρ i
      (((memLp_chartCutoff_smul_sumReSmulPredualVector A ρ hρ i _ (g i)).locallyIntegrable
        Fact.out).locallyIntegrableOn _)
  refine ⟨fun x ↦ ∑ i, chartPiece A ρ i (G i) x, .sum _ fun i _ ↦ hu i, ?_⟩
  -- It reconstructs `T` from its localizations.
  ext ψ
  rw [BundleDistribution.ofSection_sum _ fun i _ ↦ hu i,
    ← (A.dualDensitySquareChartPartition ρ hρ).reconstruction_localization T,
    SquareChartPartition.reconstruction_apply, Fintype.sum_prod_type]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [A.ofSection_apply_eq_sum_re_testLocalization ρ hρ (hu i)
    (fun x hx ↦ chartPiece_eq_zero A ρ (G i)
      fun h ↦ hx (hρ.tsupport_sqrtNormalized_subset i h))
    ((ae_restrict_iff' (A.image i).isOpen.measurableSet).2
      (ae_of_all _ fun y hy ↦ A.coord_sqrtNormalized_smul_chartSection ρ hρ (G i) hy)) ψ]
  simp_rw [hg i]

end TauCeti.FiniteBundleAtlas

namespace TauCeti.SquareChartPartition

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]

/-- **Elements of `H^{s,p}`, `s ≥ 0`, are sections.** On a compact manifold, for `1 < p < ∞`, the
distributional section of every element of `H^{s,p}(V)`, `s ≥ 0`, is that of a locally integrable
section. -/
theorem exists_ofSection_eq_besselPotentialToDistribution {κ : Type*} [Fintype κ]
    (P : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    {s : ℝ} (hs : 0 ≤ s) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (u : P.besselPotentialSpace s p) :
    ∃ v : ∀ x, V x, LocallyIntegrableSection 𝓘(ℝ, E) F v ∧
      BundleDistribution.ofSection 𝓘(ℝ, E) F v = P.besselPotentialToDistribution s p u := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := E) (M := M) (F := F) (V := V)
  exact A.exists_ofSection_eq_of_memBesselPotential hp hp_top P
    ((P.memBesselPotential_besselPotentialToDistribution u).of_le hs)

/-- **Elements of `H^s`, `s ≥ 0`, are sections.** On a compact manifold the distributional section
of every element of `H^s(V)`, `s ≥ 0`, is that of a locally integrable section. -/
theorem exists_ofSection_eq_toDistribution {κ : Type*} [Fintype κ]
    (P : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    {s : ℝ} (hs : 0 ≤ s) (u : P.sobolevSpace s) :
    ∃ v : ∀ x, V x, LocallyIntegrableSection 𝓘(ℝ, E) F v ∧
      BundleDistribution.ofSection 𝓘(ℝ, E) F v = P.toDistribution s u := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := E) (M := M) (F := F) (V := V)
  rw [← P.toDistribution_inclusion hs u]
  exact A.exists_ofSection_eq_of_memBesselPotential ENNReal.one_lt_two ENNReal.ofNat_ne_top P
    (P.memBesselPotential_two_iff_memSobolev.2 (P.memSobolev_toDistribution _ _))

end TauCeti.SquareChartPartition

/-! ### `H^{k,p}` distributional sections are `W^{k,p}` sections -/

namespace TauCeti.SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
  {κ : Type*} [Fintype κ]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))

include hp hp_top in
/-- **`H^{k,p}` distributional sections are `W^{k,p}` sections.** Let `1 < p < ∞`. A distributional
section of `V` that is `H^{k,p}` with respect to a square chart partition `B` of the dual-density
bundle is the distributional section of an element of `W^{k,p}(V)`. -/
theorem exists_toBundleDistribution_eq {T : BundleDistribution 𝓘(ℝ, E) M F V}
    (hT : B.MemBesselPotential k p T) :
    ∃ w : SobolevSection A volume p k, toBundleDistribution A volume p k w = T := by
  have := A.compactSpace
  obtain ⟨s, hs, rfl⟩ :=
    A.exists_ofSection_eq_of_memBesselPotential hp hp_top B (hT.of_le k.cast_nonneg)
  have hloc := (B.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp hp_top).1 hT
  -- Every real component of the reading of `s` in chart `i` is `W^{k,p}` on the chart image.
  have hwkp (i : Fin A.n) (ℓ : F →L[ℝ] ℝ) : ∃ u : Wkp (volume : Measure E) (A.image i) p k,
      (Wkp.value k u : E → ℝ) =ᵐ[volume.restrict (A.image i)] fun y ↦ ℓ (A.coord i s y) := by
    have hcα : ∀ x ∈ (A.dualDensityCenterChart i).source,
        A.dualDensityCenterChart i x = extChartAt 𝓘(ℝ, E) (A.center i) x :=
      fun x _ ↦ A.dualDensityCenterChart_apply i x
    have ht := baseSetChart_target_dualDensity (I := 𝓘(ℝ, E)) (G := F) (W := V) (A.center i)
    have hf : LocallyIntegrableOn (fun y ↦ ℓ (FirstJetBundle.localRep 𝓘(ℝ, E) F s (A.center i) y))
        (A.dualDensityCenterChart i).target volume :=
      (ℓ.locallyIntegrableOn_comp ((hs.locallyIntegrableOn _).mono_set ht.le)).of_isAddHaarMeasure
        volume
    -- The component is `H^{k,p}` near every point of the compact closure of the chart image.
    obtain ⟨U, hKU, -, u, hu⟩ := (Distribution.forall_isLocallyMemSobolevAt_ofFun_iff_exists_wkp
      hp hp_top k hf (A.isCompact_closure_image i)).1 fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := A.closure_image_subset_chart_image_closure_dom i hy
        rw [← A.dualDensityCenterChart_apply_eq_chart]
        exact (BundleDistribution.isLocallyMemSobolevAt_ofSection_iff hp hp_top hs
          (contMDiffOn_baseSetChart _ _) (contMDiffOn_baseSetChart_symm _ _)
          (baseSetChart_source_subset _ _) hcα
          (A.closure_dom_subset_dualDensityCenterChart_source i hx)).1 (hloc x) ℓ
    have hiU : A.image i ≤ U := subset_closure.trans hKU
    refine ⟨Wkp.restrictL hiU k u, ?_⟩
    filter_upwards [Wkp.value_restrictL_ae hiU k u,
      ae_restrict_of_ae_restrict_of_subset hiU hu] with y h₁ h₂
    rw [h₁, h₂, A.localRep_center]
  choose u hu using fun i j ↦ hwkp i ((finBasis ℝ F).coord j).toContinuousLinearMap
  let w : A.sectionChartData.SobolevData volume p k := fun i j ↦ u i j
  have hrep (i : Fin A.n) : A.sectionChartData.chartValueL volume p k i w
      =ᵐ[volume.restrict (A.image i)] A.sectionChartData.coord i s :=
    A.sectionChartData.chartValueL_ae_eq_coord volume p k fun j ↦ by
      filter_upwards [hu i j, A.sectionChartData_coord_ae_eq volume i s] with y h₁ h₂
      exact h₁.trans (congrArg ((finBasis ℝ F).coord j) h₂).symm
  exact ⟨⟨w, (A.sectionChartData.mem_sobolevSections_iff volume p k).2 ⟨s, hrep⟩⟩,
    toBundleDistribution_eq_ofSection fun i ↦
      (hrep i).trans (A.sectionChartData_coord_ae_eq volume i s)⟩

include hp hp_top in
/-- **The `H^{k,p}` distributional sections are the `W^{k,p}` sections.** Let `1 < p < ∞`. A
distributional section of `V` is `H^{k,p}` with respect to a square chart partition `B` of the
dual-density bundle exactly when it is the distributional section of an element of
`W^{k,p}(V)`. -/
theorem memBesselPotential_iff_exists_toBundleDistribution_eq
    (T : BundleDistribution 𝓘(ℝ, E) M F V) :
    B.MemBesselPotential k p T ↔
      ∃ w : SobolevSection A volume p k, toBundleDistribution A volume p k w = T :=
  ⟨exists_toBundleDistribution_eq B hp hp_top, by
    rintro ⟨w, rfl⟩
    exact memBesselPotential_toBundleDistribution hp hp_top B w⟩

/-- **The `H^k` distributional sections are the `W^{k,2}` sections.** A distributional section of
`V` is `H^k` with respect to a square chart partition `B` of the dual-density bundle exactly when it
is the distributional section of an element of `W^{k,2}(V)`. This is the case `p = 2` of
`TauCeti.SobolevSection.memBesselPotential_iff_exists_toBundleDistribution_eq`. -/
theorem memSobolev_iff_exists_toBundleDistribution_eq (T : BundleDistribution 𝓘(ℝ, E) M F V) :
    B.MemSobolev k T ↔
      ∃ w : SobolevSection A volume 2 k, toBundleDistribution A volume 2 k w = T := by
  rw [← B.memBesselPotential_two_iff_memSobolev]
  exact memBesselPotential_iff_exists_toBundleDistribution_eq B ENNReal.one_lt_two
    ENNReal.ofNat_ne_top T

/-! ### The isomorphism `W^{k,p}(V) ≃ H^{k,p}(V)` -/

/-- The embedding `W^{k,p}(V) → H^{k,p}(V)` is onto. -/
theorem toBesselPotentialSpace_surjective :
    Function.Surjective (toBesselPotentialSpace B hp hp_top : SobolevSection A volume p k → _) :=
  fun v ↦ by
    obtain ⟨w, hw⟩ := exists_toBundleDistribution_eq (A := A) B hp hp_top
      (B.memBesselPotential_besselPotentialToDistribution v)
    exact ⟨w, B.besselPotentialToDistribution_injective (by
      rw [besselPotentialToDistribution_toBesselPotentialSpace, hw])⟩

/-- **The isomorphism `W^{k,p}(V) ≃ H^{k,p}(V)`.** Let `1 < p < ∞`. The embedding
`TauCeti.SobolevSection.toBesselPotentialSpace` of the Sobolev sections `W^{k,p}(V)` in the
Bessel-potential space of a square chart partition `B` of the dual-density bundle is an
isomorphism of Banach spaces, by the open mapping theorem. -/
def toBesselPotentialSpaceEquiv : SobolevSection A volume p k ≃L[ℝ] B.besselPotentialSpace k p :=
  ContinuousLinearEquiv.ofBijective (toBesselPotentialSpace B hp hp_top)
    (LinearMap.ker_eq_bot.2 (toBesselPotentialSpace_injective B hp hp_top))
    (LinearMap.range_eq_top.2 (toBesselPotentialSpace_surjective B hp hp_top))

/-- The isomorphism `W^{k,p}(V) ≃ H^{k,p}(V)` is the embedding
`TauCeti.SobolevSection.toBesselPotentialSpace`. -/
@[simp]
theorem coe_toBesselPotentialSpaceEquiv :
    ⇑(toBesselPotentialSpaceEquiv B hp hp_top : SobolevSection A volume p k ≃L[ℝ] _) =
      toBesselPotentialSpace B hp hp_top := by
  rw [toBesselPotentialSpaceEquiv, ContinuousLinearEquiv.coeFn_ofBijective]

/-- The inverse of the isomorphism `W^{k,p}(V) ≃ H^{k,p}(V)` sends an element of the
Bessel-potential space to the element of `W^{k,p}(V)` with the same distributional section. -/
@[simp]
theorem toBundleDistribution_toBesselPotentialSpaceEquiv_symm (v : B.besselPotentialSpace k p) :
    toBundleDistribution A volume p k ((toBesselPotentialSpaceEquiv B hp hp_top).symm v) =
      B.besselPotentialToDistribution k p v := by
  rw [← besselPotentialToDistribution_toBesselPotentialSpace B hp hp_top,
    ← coe_toBesselPotentialSpaceEquiv B hp hp_top, ContinuousLinearEquiv.apply_symm_apply]

include hp hp_top in
/-- **The `W^{k,p}` norm is bounded by the `H^{k,p}` norm.** Let `1 < p < ∞`. There is a constant
`C` such that every `w ∈ W^{k,p}(V)` has norm at most `C` times the `H^{k,p}` norm, with respect to
the square chart partition `B`, of its distributional section. Together with
`TauCeti.SobolevSection.exists_norm_ofMemBesselPotential_toBundleDistribution_le`, the two norms
are equivalent. -/
theorem exists_norm_le_mul_norm_ofMemBesselPotential :
    ∃ C, ∀ (w : SobolevSection A volume p k)
      (hw : B.MemBesselPotential k p (toBundleDistribution A volume p k w)),
      ‖w‖ ≤ C * ‖B.ofMemBesselPotential hw‖ := by
  let e : SobolevSection A volume p k ≃L[ℝ] B.besselPotentialSpace k p :=
    toBesselPotentialSpaceEquiv B hp hp_top
  refine ⟨‖(e.symm : B.besselPotentialSpace k p →L[ℝ] SobolevSection A volume p k)‖,
    fun w hw ↦ ?_⟩
  have hew : e w = B.ofMemBesselPotential hw := by
    simp only [e, coe_toBesselPotentialSpaceEquiv, toBesselPotentialSpace_apply]
  have h := (e.symm : B.besselPotentialSpace k p →L[ℝ] SobolevSection A volume p k).le_opNorm
    (e w)
  rwa [ContinuousLinearEquiv.coe_apply, ContinuousLinearEquiv.symm_apply_apply, hew] at h

end TauCeti.SobolevSection
