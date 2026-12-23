/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.MeasureTheory.Function.LpSection.Measurable.Basic
public import TauCeti.Topology.VectorBundle.CompactlySupportedSection
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.LpSection.Measurable.ModelFiber
import TauCeti.MeasureTheory.Integral.InnerSection
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.VectorValued
import TauCeti.MeasureTheory.Measure.Glue
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Compactness.Lindelof
import TauCeti.Topology.OpenPartialHomeomorph.Basic
import TauCeti.Topology.PartitionOfUnity.Basic
import TauCeti.Topology.VectorBundle.OrthonormalTrivialization
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.VectorBundle.Riemannian.Induced.Basic

/-!
# The Riesz representation theorem for sections of a Riemannian vector bundle

Let `E → B` be a continuous Riemannian vector bundle with finite-dimensional model fibre `F` over a
Hausdorff, second-countable topological manifold `B` modelled on a finite-dimensional real normed
space `H`, for instance the tangent bundle of a Riemannian manifold. Its compactly supported
continuous sections form the submodule `TauCeti.compactlySupportedSections F E`. A linear functional
`L` on them that is bounded on each compact set,

`sup { L X | ‖X x‖ ≤ 1 for all x, tsupport ‖X‖ ⊆ K } < ∞` for every compact `K ⊆ B`,

is integration against a measure with a unit section: there are a measure `‖L‖` on `B`, finite on
compact sets, and an a.e.-strongly measurable section `η` (`TauCeti.AEStronglyMeasurableSection`)
with `‖η x‖ = 1` for `‖L‖`-almost every `x`, such that

`L X = ∫ ⟪η x, X x⟫ d‖L‖(x)` for every compactly supported continuous section `X`,

and `‖L‖ (W) = sup { L X | ‖X x‖ ≤ 1 for all x, tsupport ‖X‖ ⊆ W }` for every open `W ⊆ B`
(`TauCeti.exists_apply_eq_integral_inner_section`). The measure is unique and the section is unique
almost everywhere (`TauCeti.measure_eq_and_ae_eq_of_apply_eq_integral_inner_section`), and
conversely every such representation bounds `L` on compact sets
(`TauCeti.exists_le_of_apply_eq_integral_inner_section`). This is the form of the Riesz
representation theorem in which the first variation of a varifold on a Riemannian manifold with
locally bounded first variation is a vector-valued Radon measure.

## The argument

Near each point, a chart of `B` and a linear trivialization of `E` with isometric fibre maps
(`OrthonormalBasis.exists_orthonormal_trivialization`) identify the sections supported in their
common domain with the compactly supported continuous vector fields on an open set of `H`, fibre
norms with Euclidean norms (`Bundle.Trivialization.localSectionₗ`). The Riesz representation
theorem for vector fields, `TauCeti.RealRMK.exists_apply_eq_integral_inner`, then gives the local
measure and unit section (`Bundle.Trivialization.exists_local_apply_eq_integral_inner`), and its
uniqueness gives uniqueness on each open subset of the domain
(`Bundle.Trivialization.restrict_eq_and_ae_eq_of_local_apply_eq_integral_inner`). Countably many
such domains cover `B`; the local pairs agree on overlaps, so they glue
(`TauCeti.existsUnique_restrict_eq`,
`TauCeti.exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter`). A partition of unity
subordinate to the cover splits each section into finitely many local ones, which gives the
representation. For the formula on an open set `W`, a cutoff of a compact `K ⊆ W` is split by the
partition of unity, and on each piece a nearly optimal local section exists by the local formula;
their weighted sum is a section of norm at most one supported in `W` with `L` at least
`‖L‖ (K) - ε`.

These steps use an inner product on the model fibre. A normed model fibre, as for the tangent bundle
of a manifold modelled on a normed space, is replaced by a Euclidean one of the same dimension; the
compactly supported continuous sections and the measurable sections are unchanged
(`Topology.IsInducing.mem_compactlySupportedSections_modelFiber_iff`,
`ContinuousLinearEquiv.aestronglyMeasurableSection_modelFiber_iff`).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Theorems 4.1 and 4.2 (the Riesz
  representation theorem for vector-valued functionals).
-/

public section

noncomputable section

open Bundle MeasureTheory Set TopologicalSpace Function Topology
open scoped ENNReal Topology InnerProductSpace RealInnerProductSpace CompactlySupported

namespace Bundle.Trivialization

open TauCeti

section Local

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
  {B F : Type*} [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] (e : Trivialization F (π F E)) [e.IsLinear ℝ] {Ω : Opens H} {ι : Ω → B}
  {L : compactlySupportedSections F E →ₗ[ℝ] ℝ}

/-- **The Riesz representation theorem for sections, local form.** Let `e` be a linear
trivialization with isometric fibre maps and `ι` an open embedding of an open set of a
finite-dimensional space into its base set. A linear functional `L` on the compactly supported
continuous sections that is bounded above on the sections of norm at most one supported in each
compact set is, on the sections supported in the range of `ι`, integration against a measure `μ`
carried by the range of `ι` with a unit section `η`: `L X = ∫ ⟪η x, X x⟫ dμ(x)`. On each open set
`W` in the range of `ι`, `μ W` is the supremum of `L X` over the sections of norm at most one
supported in `W`. -/
theorem exists_local_apply_eq_integral_inner
    (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖) (hι : IsOpenEmbedding ι)
    (hιe : range ι ⊆ e.baseSet)
    (hL : ∀ K : Set B, IsCompact K → ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L X ≤ C) :
    ∃ (μ : Measure B) (η : ∀ x, E x), μ (range ι)ᶜ = 0 ∧
      (∀ K, IsCompact K → K ⊆ range ι → μ K < ∞) ∧
      AEStronglyMeasurableSection ℝ F μ η ∧ (∀ᵐ x ∂μ, ‖η x‖ = 1) ∧
      (∀ X : compactlySupportedSections F E, tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι →
        L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ) ∧
      ∀ W : Set B, IsOpen W → W ⊆ range ι → μ W =
        ⨆ (X : compactlySupportedSections F E) (_ : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ W)
          (_ : ∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (L X) := by
  let S := e.localSectionₗ ι hι hιe
  have hSapply (f : C_c(Ω, F)) : (S f : ∀ x, E x) = e.localSection ι f :=
    e.coe_localSectionₗ_apply hι hιe f
  let coord := e.localCoordCompactlySupported ι hι hιe
  have hcoord (X : compactlySupportedSections F E)
      (hX : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι) :
      ⇑(coord X hX) = e.localCoord ι X := e.coe_localCoordCompactlySupported hι hιe X hX
  have hS (X : compactlySupportedSections F E)
      (hX : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι) : S (coord X hX) = X :=
    e.localSectionₗ_localCoordCompactlySupported hι hιe X hX
  have hSn (f : C_c(Ω, F)) (hf : ∀ y, ‖f y‖ ≤ 1) (x : B) : ‖(S f : ∀ x, E x) x‖ ≤ 1 :=
    hSapply f ▸ e.norm_localSection_le he hι.injective hιe zero_le_one hf x
  have hSs (f : C_c(Ω, F)) : tsupport (fun x ↦ ‖(S f : ∀ x, E x) x‖) ⊆ ι '' tsupport f :=
    hSapply f ▸ e.tsupport_norm_localSection_subset hι.continuous f.hasCompactSupport
  have hLΩ : ∀ K : Set Ω, IsCompact K → ∃ C : ℝ, ∀ f : C_c(Ω, F), tsupport f ⊆ K →
      (∀ y, ‖f y‖ ≤ 1) → (L ∘ₗ S) f ≤ C := by
    intro K hK
    obtain ⟨C, hC⟩ := hL _ (hK.image hι.continuous)
    exact ⟨C, fun f hfK hf ↦ hC _ ((hSs f).trans (image_mono hfK)) (hSn f hf)⟩
  obtain ⟨μ, η, hμ, hηm, hη, hrep, hU⟩ := TauCeti.RealRMK.exists_apply_eq_integral_inner hLΩ
  have hme := hι.measurableEmbedding
  refine ⟨μ.map ι, e.localSection ι η, by simp [hme.map_apply], fun K hK hKι ↦ ?_, ?_, ?_,
    fun X hX ↦ ?_, fun W hW hWι ↦ ?_⟩
  · rw [hme.map_apply]
    exact (hι.isInducing.isCompact_preimage' hK hKι).measure_lt_top
  · rw [e.localSection_def]
    exact e.aestronglyMeasurableSection_sectionFromCoordinates
      (hme.ae_map_iff.2 (ae_of_all _ fun y ↦ hιe (mem_range_self y)))
      (hme.measurable_extend hηm measurable_const).aestronglyMeasurable
  · rw [hme.ae_map_iff]
    filter_upwards [hη] with y hy
    rw [e.norm_localSection he hιe, hι.injective.extend_apply, hy]
  · rw [hme.integral_map, ← hS X hX]
    refine (hrep _).trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    dsimp only
    rw [hSapply, hcoord X hX, e.localSection_localCoord hι.injective hιe hX,
      e.inner_localSection_apply_left he hι.injective hιe]
  · rw [hme.map_apply, hU _ (hW.preimage hι.continuous)]
    refine le_antisymm (iSup₂_le fun f hfW ↦ iSup_le fun hf ↦ ?_)
      (iSup₂_le fun X hXW ↦ iSup_le fun hX ↦ ?_)
    · exact le_iSup₂_of_le (S f) ((hSs f).trans ((image_mono hfW).trans
        (image_preimage_subset ι W))) (le_iSup_of_le (hSn f hf) le_rfl)
    · refine le_iSup₂_of_le (coord X (hXW.trans hWι)) (hcoord X _ ▸
        (e.tsupport_localCoord_subset hι.continuous hιe X).trans (preimage_mono hXW))
        (le_iSup_of_le (fun y ↦ ?_) ?_)
      · rw [hcoord X (hXW.trans hWι), e.norm_localCoord he hιe]
        exact hX _
      · rw [LinearMap.comp_apply, hS X (hXW.trans hWι)]

omit [NormedSpace ℝ H] [FiniteDimensional ℝ H] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] in
/-- A representation of `L` on the sections supported in the range of `ι`, read in the coordinates
of `e` through `ι`, represents `L ∘ e.localSectionₗ ι` on `C_c(Ω, F)` against the pulled-back
measure. -/
private theorem apply_localSectionₗ_eq_integral_comap [SecondCountableTopology B]
    (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖) (hι : IsOpenEmbedding ι)
    (hιe : range ι ⊆ e.baseSet) {μ : Measure B} {η : ∀ x, E x}
    (hμ : ∀ K, IsCompact K → K ⊆ range ι → μ K < ∞) (hηm : AEStronglyMeasurableSection ℝ F μ η)
    (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1)
    (h : ∀ X : compactlySupportedSections F E, tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι →
      L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ) :
    IsFiniteMeasureOnCompacts (μ.comap ι) ∧ AEStronglyMeasurable (e.localCoord ι η) (μ.comap ι) ∧
      (∀ᵐ y ∂μ.comap ι, ‖e.localCoord ι η y‖ = 1) ∧ ∀ f : C_c(Ω, F),
        (L ∘ₗ e.localSectionₗ ι hι hιe) f = ∫ y, ⟪e.localCoord ι η y, f y⟫ ∂μ.comap ι := by
  have hme := hι.measurableEmbedding
  refine ⟨⟨fun K hK ↦ ?_⟩, ?_, ?_, fun f ↦ ?_⟩
  · rw [hme.comap_apply]
    exact hμ _ (hK.image hι.continuous) (image_subset_range _ _)
  · have hc : AEStronglyMeasurable (fun x ↦ (e ⟨x, η x⟩).2) ((μ.comap ι).map ι) := by
      rw [hme.map_comap]
      exact (hηm.aestronglyMeasurable_coord_of_isLinear e).mono_measure
        (Measure.restrict_mono hιe le_rfl)
    exact (hme.aestronglyMeasurable_map_iff.1 hc).congr
      (ae_of_all _ fun y ↦ (e.localCoord_apply η y).symm)
  · have : ∀ᵐ x ∂(μ.comap ι).map ι, ‖η x‖ = 1 := by
      rw [hme.map_comap]
      exact ae_restrict_of_ae hη
    filter_upwards [hme.ae_map_iff.1 this] with y hy
    rw [e.norm_localCoord he hιe, hy]
  · have hS := e.coe_localSectionₗ_apply hι hιe f
    have hsupp : tsupport (fun x ↦ ‖(e.localSectionₗ ι hι hιe f : ∀ x, E x) x‖) ⊆ range ι := by
      rw [hS]
      exact (e.tsupport_norm_localSection_subset hι.continuous f.hasCompactSupport).trans
        (image_subset_range _ _)
    rw [LinearMap.comp_apply, h _ hsupp,
      ← setIntegral_inner_eq_integral_of_tsupport_norm_subset hsupp, ← hme.map_comap,
      hme.integral_map]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [hS, e.inner_localSection_apply_right he hι.injective hιe]

omit [MeasurableSpace F] [BorelSpace F] in
/-- **Uniqueness in the local Riesz representation for sections.** Over a second-countable base,
two measures that are finite on the compact subsets of the range of `ι`, with a.e.-strongly
measurable sections of norm one almost everywhere, that represent `L` on the sections supported in
the range of `ι` agree on the range of `ι`, and so do the sections, almost everywhere. -/
theorem restrict_eq_and_ae_eq_of_local_apply_eq_integral_inner [SecondCountableTopology B]
    (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖) (hι : IsOpenEmbedding ι)
    (hιe : range ι ⊆ e.baseSet) {μ₁ μ₂ : Measure B} {η₁ η₂ : ∀ x, E x}
    (hμ₁ : ∀ K, IsCompact K → K ⊆ range ι → μ₁ K < ∞)
    (hμ₂ : ∀ K, IsCompact K → K ⊆ range ι → μ₂ K < ∞)
    (hη₁m : AEStronglyMeasurableSection ℝ F μ₁ η₁) (hη₂m : AEStronglyMeasurableSection ℝ F μ₂ η₂)
    (hη₁ : ∀ᵐ x ∂μ₁, ‖η₁ x‖ = 1) (hη₂ : ∀ᵐ x ∂μ₂, ‖η₂ x‖ = 1)
    (h₁ : ∀ X : compactlySupportedSections F E, tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι →
      L X = ∫ x, ⟪η₁ x, (X : ∀ x, E x) x⟫ ∂μ₁)
    (h₂ : ∀ X : compactlySupportedSections F E, tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ range ι →
      L X = ∫ x, ⟪η₂ x, (X : ∀ x, E x) x⟫ ∂μ₂) :
    μ₁.restrict (range ι) = μ₂.restrict (range ι) ∧
      ∀ᵐ x ∂μ₁.restrict (range ι), η₁ x = η₂ x := by
  have hme := hι.measurableEmbedding
  obtain ⟨hν₁, hτ₁m, hτ₁, hr₁⟩ :=
    apply_localSectionₗ_eq_integral_comap e he hι hιe hμ₁ hη₁m hη₁ h₁
  obtain ⟨hν₂, hτ₂m, hτ₂, hr₂⟩ :=
    apply_localSectionₗ_eq_integral_comap e he hι hιe hμ₂ hη₂m hη₂ h₂
  have hν := TauCeti.RealRMK.measure_eq_of_apply_eq_integral_inner hτ₁m hτ₂m hτ₁ hτ₂ hr₁ hr₂
  have hτ := TauCeti.RealRMK.ae_eq_of_apply_eq_integral_inner hτ₁m hτ₂m hτ₁ hτ₂ hr₁ hr₂
  refine ⟨by rw [← hme.map_comap, ← hme.map_comap, hν], ?_⟩
  rw [← hme.map_comap, hme.ae_map_iff]
  filter_upwards [hτ] with y hy
  rw [e.localCoord_apply, e.localCoord_apply] at hy
  rw [← e.symm_apply_apply_mk (hιe ⟨y, rfl⟩) (η₁ (ι y)),
    ← e.symm_apply_apply_mk (hιe ⟨y, rfl⟩) (η₂ (ι y)), hy]

end Local

end Bundle.Trivialization

namespace TauCeti

section Bound

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [MeasurableSpace B]
  {L : compactlySupportedSections F E →ₗ[ℝ] ℝ}

/-- A functional represented by a measure finite on compact sets and a section of norm at most one
almost everywhere is bounded on the sections of norm at most one supported in each compact set. -/
theorem exists_le_of_apply_eq_integral_inner_section {μ : Measure B} [IsFiniteMeasureOnCompacts μ]
    {η : ∀ x, E x} (hη : ∀ᵐ x ∂μ, ‖η x‖ ≤ 1)
    (h : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ)
    (K : Set B) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L X ≤ C := by
  refine ⟨μ.real K, fun X hXK hX ↦ ?_⟩
  rw [h X]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← toReal_eNorm]
  exact ENNReal.toReal_mono hK.measure_lt_top.ne (eNorm_integral_inner_le_measure hη hX hXK)

end Bound

section Global

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E] [FiniteDimensional ℝ F]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [ChartedSpace H B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  {L : compactlySupportedSections F E →ₗ[ℝ] ℝ}

variable (L) in
/-- The supremum of `L X` over the sections `X` of norm at most one supported in `W`. -/
private def supOn (W : Set B) : ℝ≥0∞ :=
  ⨆ (X : compactlySupportedSections F E) (_ : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ W)
    (_ : ∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (L X)

variable (L) in
/-- A pair `(μ, η)` represents `L` on the sections supported in `W`. -/
private structure IsRepOn (W : Set B) (μ : Measure B) (η : ∀ x, E x) : Prop where
  finite : ∀ K, IsCompact K → K ⊆ W → μ K < ∞
  meas : AEStronglyMeasurableSection ℝ F μ η
  norm : ∀ᵐ x ∂μ, ‖η x‖ = 1
  rep : ∀ X : compactlySupportedSections F E, tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ W →
    L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ

omit [IsContinuousRiemannianBundle F E] [FiniteDimensional ℝ F] [T2Space B] [BorelSpace B] in
private theorem IsRepOn.mono {W W' : Set B} {μ : Measure B} {η : ∀ x, E x}
    (h : IsRepOn L W μ η) (hW : W' ⊆ W) : IsRepOn L W' μ η :=
  ⟨fun K hK hKW ↦ h.finite K hK (hKW.trans hW), h.meas, h.norm,
    fun X hX ↦ h.rep X (hX.trans hW)⟩

include H in
/-- Every point has an open neighbourhood `U` on which `L` has a representation, with the
open-set formula, and on whose open subsets representations are unique. -/
private theorem exists_nhds_isRepOn [SecondCountableTopology B]
    (hL : ∀ K : Set B, IsCompact K → ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L X ≤ C)
    (x : B) :
    ∃ U : Set B, IsOpen U ∧ x ∈ U ∧
      (∃ (μ : Measure B) (η : ∀ x, E x), μ Uᶜ = 0 ∧ IsRepOn L U μ η ∧
        ∀ W, IsOpen W → W ⊆ U → μ W = supOn L W) ∧
      ∀ W, IsOpen W → W ⊆ U → ∀ (μ₁ μ₂ : Measure B) (η₁ η₂ : ∀ x, E x), IsRepOn L W μ₁ η₁ →
        IsRepOn L W μ₂ η₂ → μ₁.restrict W = μ₂.restrict W ∧ ∀ᵐ x ∂μ₁.restrict W, η₁ x = η₂ x := by
  borelize H F
  obtain ⟨e, _, hxe, he⟩ :=
    (stdOrthonormalBasis ℝ F).exists_orthonormal_trivialization (E := E) x
  let φ := chartAt H x
  let U := φ.source ∩ e.baseSet
  have hU : IsOpen U := φ.open_source.inter e.open_baseSet
  refine ⟨U, hU, ⟨mem_chart_source H x, hxe⟩, ?_, fun W hW hWU μ₁ μ₂ η₁ η₂ h₁ h₂ ↦ ?_⟩
  · obtain ⟨Ω, ι, hι, hιU⟩ := φ.exists_isOpenEmbedding_range_eq hU inter_subset_left
    obtain ⟨μ, η, hμc, hμK, hηm, hη, hrep, hsup⟩ := e.exists_local_apply_eq_integral_inner he hι
      (hιU ▸ inter_subset_right) hL
    rw [hιU] at hμc hμK hrep hsup
    exact ⟨μ, η, hμc, ⟨hμK, hηm, hη, hrep⟩, hsup⟩
  · obtain ⟨Ω, ι, hι, hιW⟩ := φ.exists_isOpenEmbedding_range_eq hW (hWU.trans inter_subset_left)
    have hWe : range ι ⊆ e.baseSet := hιW ▸ hWU.trans inter_subset_right
    rw [← hιW] at h₁ h₂ ⊢
    exact e.restrict_eq_and_ae_eq_of_local_apply_eq_integral_inner he hι hWe h₁.finite h₂.finite
      h₁.meas h₂.meas h₁.norm h₂.norm h₁.rep h₂.rep

include H in
/-- The local representations glue along a countable cover to a pair `(μ, η)` that represents `L`
on each set of the cover, with the open-set formula on its open subsets. -/
private theorem exists_glued [SecondCountableTopology B]
    [Nonempty B]
    (hL : ∀ K : Set B, IsCompact K → ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L X ≤ C) :
    ∃ (μ : Measure B) (η : ∀ x, E x) (V : ℕ → Set B), (∀ n, IsOpen (V n)) ∧ ⋃ n, V n = univ ∧
      (∀ n, IsRepOn L (V n) μ η) ∧ ∀ n W, IsOpen W → W ⊆ V n → μ W = supOn L W := by
  choose U hUo hxU hrep huniq using exists_nhds_isRepOn (H := H) hL
  choose μ η _ hrepμ hsup using hrep
  obtain ⟨s, hs⟩ := exists_seq_iUnion_eq_univ_of_mem_nhds fun x ↦ (hUo x).mem_nhds (hxU x)
  set V : ℕ → Set B := fun n ↦ U (s n)
  have hVo (n : ℕ) : IsOpen (V n) := hUo _
  have hVm (n : ℕ) : MeasurableSet (V n) := (hVo n).measurableSet
  have compat (m n : ℕ) := huniq (s m) _ ((hVo m).inter (hVo n)) inter_subset_left _ _ _ _
    ((hrepμ (s m)).mono inter_subset_left) ((hrepμ (s n)).mono inter_subset_right)
  obtain ⟨μ', hres, -⟩ := existsUnique_restrict_eq (μ := fun n ↦ μ (s n)) hVm countable_univ
    (by simpa using hs) fun m _ n ↦ (compat m n).1
  obtain ⟨η', hae⟩ := exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter (μ := μ') hVm
    (a := fun n ↦ η (s n)) fun m n ↦ by
      rw [← Measure.restrict_restrict_of_subset inter_subset_left, hres,
        Measure.restrict_restrict_of_subset inter_subset_left]
      exact (compat m n).2
  have hηm : AEStronglyMeasurableSection ℝ F μ' η' := by
    rw [← Measure.restrict_univ (μ := μ'), ← hs]
    refine aestronglyMeasurableSection_iUnion_iff.2 fun n ↦ ?_
    have hn := (hrepμ (s n)).meas.restrict (V n)
    rw [← hres] at hn
    exact hn.congr ((hae n).mono fun _ hx ↦ hx.symm)
  refine ⟨μ', η', V, hVo, hs, fun n ↦ ⟨fun K hK hKV ↦ ?_, hηm, ?_, fun X hX ↦ ?_⟩,
    fun n W hW hWV ↦ ?_⟩
  · rw [← Measure.restrict_eq_self _ hKV, hres]
    exact ((Measure.restrict_apply_le _ _).trans_lt ((hrepμ (s n)).finite K hK hKV))
  · rw [← Measure.restrict_univ (μ := μ'), ← hs]
    refine (ae_restrict_iUnion_iff _ _).2 fun k ↦ ?_
    filter_upwards [hae k, by rw [hres]; exact ae_restrict_of_ae (hrepμ (s k)).norm] with x hx h1
    rw [hx, h1]
  · rw [(hrepμ (s n)).rep X hX,
      ← setIntegral_inner_eq_integral_of_tsupport_norm_subset (μ := μ (s n)) hX,
      ← setIntegral_inner_eq_integral_of_tsupport_norm_subset (μ := μ') hX, ← hres]
    exact integral_congr_ae ((hae n).mono fun x hx ↦ by simp only [hx])
  · rw [← Measure.restrict_eq_self _ hWV, hres, Measure.restrict_eq_self _ hWV]
    exact hsup (s n) W hW hWV

omit [IsContinuousRiemannianBundle F E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
  [ChartedSpace H B] [T2Space B] [BorelSpace B] in
/-- On a set of finite measure with the open-set formula, some section of norm at most one
supported there has `L X` within `δ` of the measure. -/
private theorem exists_le_apply_add {μ : Measure B} {W : Set B} (hW : μ W = supOn L W)
    (hfin : μ W < ∞) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X : compactlySupportedSections F E, tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ W ∧
      (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) ∧ (μ W).toReal ≤ L X + δ := by
  by_cases h : (μ W).toReal ≤ δ
  · exact ⟨0, by simp, by simp, by simpa using h⟩
  · rw [not_le] at h
    have hlt : ENNReal.ofReal ((μ W).toReal - δ) < supOn L W := by
      rw [← hW]
      conv_rhs => rw [← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩
    simp only [supOn, lt_iSup_iff] at hlt
    obtain ⟨X, hXW, hX, hXL⟩ := hlt
    refine ⟨X, hXW, hX, ?_⟩
    have := (ENNReal.ofReal_lt_ofReal_iff'.1 hXL).1
    linarith

variable [SecondCountableTopology B] {μ : Measure B} {η : ∀ x, E x} {V : ℕ → Set B}

omit [FiniteDimensional ℝ H] [ChartedSpace H B] [FiniteDimensional ℝ F] in
/-- A pair that represents `L` on each set of an open cover represents `L`: a partition of unity
subordinate to the cover splits each section into finitely many sections supported in the sets of
the cover. -/
private theorem apply_eq_integral_of_isRepOn [LocallyCompactSpace B] [IsFiniteMeasureOnCompacts μ]
    (hVo : ∀ n, IsOpen (V n)) (hVu : ⋃ n, V n = univ) (hrep : ∀ n, IsRepOn L (V n) μ η)
    (X : compactlySupportedSections F E) : L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ := by
  classical
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hVo (hVu ▸ subset_rfl)
  have hXs := hasCompactSupport_of_mem_compactlySupportedSections X.property
  let Y (i : ℕ) : compactlySupportedSections F E :=
    ⟨fun x ↦ ρ i x • (X : ∀ x, E x) x,
      smul_mem_compactlySupportedSections (ρ i).continuous X.property⟩
  set t := (ρ.locallyFinite.finite_nonempty_inter_compact hXs).toFinset
  have hXY : X = ∑ i ∈ t, Y i := by
    refine Subtype.ext (funext fun x ↦ ?_)
    simp only [Submodule.coe_sum, Finset.sum_apply, Y, ← Finset.sum_smul]
    by_cases hx : x ∈ tsupport fun x ↦ ‖(X : ∀ x, E x) x‖
    · rw [ρ.sum_finite_inter_compact_eq_one hXs (mem_univ x) hx, one_smul]
    · rw [eq_zero_of_notMem_tsupport_norm hx, smul_zero]
  calc L X = ∑ i ∈ t, L (Y i) := by rw [← map_sum, ← hXY]
    _ = ∑ i ∈ t, ∫ x, ⟪η x, (Y i : ∀ x, E x) x⟫ ∂μ := Finset.sum_congr rfl fun i _ ↦
      (hrep i).rep _ ((tsupport_norm_smul_subset_left _ _).trans (hρ i))
    _ = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ := by
      rw [← integral_finsetSum _ fun i _ ↦
        integrable_inner_compactlySupportedSections (hrep 0).meas
          ((hrep 0).norm.mono fun _ h ↦ h.le) (Y i)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      conv_rhs => rw [hXY]
      simp only [Submodule.coe_sum, Finset.sum_apply, inner_sum]

omit [FiniteDimensional ℝ H] [ChartedSpace H B] [IsContinuousRiemannianBundle F E]
  [FiniteDimensional ℝ F] [SecondCountableTopology B] [T2Space B] [BorelSpace B] in
/-- A representing pair bounds `L` on the sections of norm at most one supported in `W` by
`μ W`. -/
private theorem supOn_le_of_apply_eq_integral (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1)
    (hrep : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ)
    (W : Set B) : supOn L W ≤ μ W :=
  iSup₂_le fun X hXW ↦ iSup_le fun hX ↦ hrep X ▸
    (Real.ofReal_le_eNorm _).trans
      (eNorm_integral_inner_le_measure (hη.mono fun _ h ↦ h.le) hX hXW)

omit [FiniteDimensional ℝ H] [ChartedSpace H B] [T2Space B] [FiniteDimensional ℝ F] in
/-- The loss in replacing the unit section `η` by a section `X` of norm at most one, weighted by a
cutoff `a ≤ 1` vanishing off `S`, is at most the loss `μ S - L X` on all of `S`. -/
private theorem integral_sub_apply_smul_le [IsFiniteMeasureOnCompacts μ]
    (hηm : AEStronglyMeasurableSection ℝ F μ η) (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1)
    (hrep : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ)
    {S : Set B} (hSfin : μ S < ∞) {a : B → ℝ} (ha : Continuous a)
    (hac : HasCompactSupport a) (ha1 : ∀ x, a x ≤ 1)
    (haS : ∀ x ∉ S, a x = 0) (X : compactlySupportedSections F E)
    (hXS : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ S) (hX : ∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) :
    ∫ x, a x ∂μ - L ⟨_, smul_mem_compactlySupportedSections ha X.property⟩ ≤ μ.real S - L X := by
  have hint := integrable_inner_compactlySupportedSections hηm (hη.mono fun _ h ↦ h.le)
  have hZ := hint ⟨_, smul_mem_compactlySupportedSections ha X.property⟩
  simp only [inner_smul_right] at hZ
  have hint_a : Integrable a μ := ha.integrable_of_hasCompactSupport hac
  have hfin : IntegrableOn (fun _ ↦ (1 : ℝ)) S μ := integrableOn_const hSfin.ne
  rw [hrep, hrep X, ← setIntegral_inner_eq_integral_of_tsupport_norm_subset hXS]
  simp only [inner_smul_right]
  rw [← integral_sub hint_a hZ, ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := S)
    (ae_of_all _ fun x hx ↦ by rw [haS x hx, zero_mul, sub_zero]),
    show μ.real S = ∫ _ in S, (1 : ℝ) ∂μ by rw [setIntegral_const, smul_eq_mul, mul_one],
    ← integral_sub hfin (hint X).integrableOn]
  refine setIntegral_mono_ae_restrict (hint_a.sub hZ).integrableOn
    (hfin.sub (hint X).integrableOn) ?_
  filter_upwards [ae_restrict_of_ae (ae_abs_inner_le_one (hη.mono fun _ h ↦ h.le) hX)] with x hx
  nlinarith [ha1 x, le_abs_self ⟪η x, (X : ∀ x, E x) x⟫]

omit [FiniteDimensional ℝ H] [ChartedSpace H B] [IsContinuousRiemannianBundle F E]
  [FiniteDimensional ℝ F] [SecondCountableTopology B] [T2Space B] [MeasurableSpace B]
  [BorelSpace B] in
/-- A sum `∑ aᵢ • Xᵢ` of sections of norm at most one, with nonnegative weights of sum at most one,
has norm at most one, and is supported in the union of the supports of the `Xᵢ`. -/
private theorem norm_le_one_and_tsupport_subset_of_sum (t : Finset ℕ) {a : ℕ → B → ℝ}
    (ha0 : ∀ i x, 0 ≤ a i x) (ha1 : ∀ x, ∑ i ∈ t, a i x ≤ 1)
    (X : ℕ → compactlySupportedSections F E) (hX : ∀ i x, ‖(X i : ∀ x, E x) x‖ ≤ 1)
    {Y : ∀ x, E x} (hYx : ∀ x, Y x = ∑ i ∈ t, a i x • (X i : ∀ x, E x) x) :
    (∀ x, ‖Y x‖ ≤ 1) ∧
      tsupport (fun x ↦ ‖Y x‖) ⊆ ⋃ i ∈ t, tsupport fun x ↦ ‖(X i : ∀ x, E x) x‖ := by
  refine ⟨fun x ↦ ?_, closure_minimal (fun x hx ↦ ?_)
    (isClosed_biUnion_finset fun i _ ↦ isClosed_tsupport _)⟩
  · rw [hYx]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans (ha1 x))
    rw [norm_smul, Real.norm_of_nonneg (ha0 i x)]
    exact mul_le_of_le_one_right (ha0 i x) (hX i x)
  · rw [mem_support, hYx, norm_ne_zero_iff] at hx
    obtain ⟨i, hi, hix⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    refine mem_iUnion₂.2 ⟨i, hi, subset_tsupport _ ?_⟩
    rw [mem_support, norm_ne_zero_iff]
    exact right_ne_zero_of_smul hix

omit [FiniteDimensional ℝ H] [ChartedSpace H B] [FiniteDimensional ℝ F] in
/-- A cutoff `χ` with values in `[0, 1]` and compact support in an open set `W'` of compact
closure is split by a partition of unity into finitely many pieces supported in sets of the cover;
on each piece a nearly optimal section exists by the local formula, and their weighted sum is a
section `Y` of norm at most one supported in `W'` with `∫ χ dμ - ε ≤ L Y`. -/
private theorem exists_integral_sub_le_apply [LocallyCompactSpace B] [IsFiniteMeasureOnCompacts μ]
    (hVo : ∀ n, IsOpen (V n)) (hVu : ⋃ n, V n = univ) (hrep : ∀ n, IsRepOn L (V n) μ η)
    (hsup : ∀ n W, IsOpen W → W ⊆ V n → μ W = supOn L W)
    (hrepX : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ)
    {W' : Set B} (hW'o : IsOpen W') (hW'c : IsCompact (closure W')) {χ : C(B, ℝ)}
    (hχc : HasCompactSupport χ) (hχW' : tsupport χ ⊆ W') (hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : compactlySupportedSections F E, tsupport (fun x ↦ ‖(Y : ∀ x, E x) x‖) ⊆ W' ∧
      (∀ x, ‖(Y : ∀ x, E x) x‖ ≤ 1) ∧ ∫ x, χ x ∂μ - ε ≤ L Y := by
  classical
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hVo (hVu ▸ subset_rfl)
  obtain ⟨t, ht, -⟩ := ρ.exists_finset_eq_sum_smul χ hχc (subset_univ _)
  have hSfin (i : ℕ) : μ (W' ∩ V i) < ∞ :=
    (measure_mono (inter_subset_left.trans subset_closure)).trans_lt hW'c.measure_lt_top
  set δ : ℝ := ε / (t.card + 1)
  choose X hXS hX1 hXL using fun i ↦ exists_le_apply_add (hsup i (W' ∩ V i)
    (hW'o.inter (hVo i)) inter_subset_right) (hSfin i) (δ := δ) (by positivity)
  set a : ℕ → B → ℝ := fun i x ↦ χ x * ρ i x
  have ha (i : ℕ) : Continuous (a i) := χ.continuous.mul (ρ i).continuous
  have ha0 (i : ℕ) (x : B) : 0 ≤ a i x := mul_nonneg (hχ01 x).1 (ρ.nonneg i x)
  have ha1 (i : ℕ) (x : B) : a i x ≤ 1 := by
    nlinarith [(hχ01 x).1, (hχ01 x).2, ρ.nonneg i x, ρ.le_one i x]
  have hsa (x : B) : ∑ i ∈ t, a i x = χ x := by
    simpa only [a, smul_eq_mul, mul_comm] using (congrFun ht x).symm
  have haS (i : ℕ) (x : B) (hx : x ∉ W' ∩ V i) : a i x = 0 := by
    by_contra h
    have hx' := subset_tsupport _ (mem_support.2 h)
    exact hx ⟨hχW' (tsupport_mul_subset_left hx'), hρ i (tsupport_mul_subset_right hx')⟩
  obtain ⟨hY1, hYW⟩ := norm_le_one_and_tsupport_subset_of_sum t ha0
    (fun x ↦ (hsa x).trans_le (hχ01 x).2) X hX1
    (Y := ((∑ i ∈ t, ⟨_, smul_mem_compactlySupportedSections (ha i) (X i).property⟩ :
      compactlySupportedSections F E) : ∀ x, E x))
    fun x ↦ by simp only [Submodule.coe_sum, Finset.sum_apply]
  refine ⟨_, hYW.trans (iUnion₂_subset fun i _ ↦ (hXS i).trans inter_subset_left), hY1, ?_⟩
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ t) ↦ (integral_sub_apply_smul_le (hrep 0).meas
    (hrep 0).norm hrepX (hSfin i) (ha i) hχc.mul_right (ha1 i) (haS i) (X i) (hXS i)
    (hX1 i)).trans (by rw [measureReal_def]; linarith [hXL i] : μ.real (W' ∩ V i) - L (X i) ≤ δ)
  rw [Finset.sum_sub_distrib, ← integral_finsetSum _ fun i _ ↦
    (ha i).integrable_of_hasCompactSupport hχc.mul_right, Finset.sum_const, nsmul_eq_mul,
    ← map_sum] at hsum
  simp only [hsa] at hsum
  have hcard : (t.card : ℝ) * δ ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

omit [FiniteDimensional ℝ H] [ChartedSpace H B] [FiniteDimensional ℝ F] in
/-- The open-set formula, inequality `μ K ≤ sup`: a cutoff `χ` of `K` supported in `W` has
integral at least `μ K`, and nearly optimal sections for it exist by
`exists_integral_sub_le_apply`. -/
private theorem measure_le_supOn [LocallyCompactSpace B] [IsFiniteMeasureOnCompacts μ]
    (hVo : ∀ n, IsOpen (V n)) (hVu : ⋃ n, V n = univ) (hrep : ∀ n, IsRepOn L (V n) μ η)
    (hsup : ∀ n W, IsOpen W → W ⊆ V n → μ W = supOn L W)
    (hrepX : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ)
    {W K : Set B} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) : μ K ≤ supOn L W := by
  obtain ⟨χ, hχK, hχc, hχW, hχ01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hW hKW
  obtain ⟨W', hW'o, hχW', hW'W, hW'c⟩ := exists_open_between_and_isCompact_closure hχc hW hχW
  have hχK' : μ.real K ≤ ∫ x, χ x ∂μ :=
    calc μ.real K = ∫ x in K, χ x ∂μ := by rw [setIntegral_congr_fun hK.measurableSet hχK]; simp
      _ ≤ ∫ x, χ x ∂μ := setIntegral_le_integral
        (χ.continuous.integrable_of_hasCompactSupport hχc) (ae_of_all _ fun x ↦ (hχ01 x).1)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨Y, hYW, hY1, hLY⟩ := exists_integral_sub_le_apply hVo hVu hrep hsup hrepX hW'o hW'c
    hχc hχW' hχ01 (NNReal.coe_pos.2 hε)
  calc μ K = ENNReal.ofReal (μ.real K) := (ENNReal.ofReal_toReal hK.measure_lt_top.ne).symm
    _ ≤ ENNReal.ofReal (L Y) + ε := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    _ ≤ supOn L W + ε := by
      gcongr
      exact le_iSup₂_of_le Y (hYW.trans (subset_closure.trans hW'W)) (le_iSup_of_le hY1 le_rfl)

include H in
/-- `TauCeti.exists_apply_eq_integral_inner_section` when the model fibre is an inner product
space. -/
private theorem exists_apply_eq_integral_inner_section_aux
    (hL : ∀ K : Set B, IsCompact K → ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L X ≤ C) :
    ∃ (μ : Measure B) (η : ∀ x, E x), IsFiniteMeasureOnCompacts μ ∧
      AEStronglyMeasurableSection ℝ F μ η ∧ (∀ᵐ x ∂μ, ‖η x‖ = 1) ∧
      (∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ) ∧
      ∀ W : Set B, IsOpen W → μ W =
        ⨆ (X : compactlySupportedSections F E) (_ : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ W)
          (_ : ∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (L X) := by
  rcases isEmpty_or_nonempty B with hB | hB
  · have hX (X : compactlySupportedSections F E) : X = 0 :=
      Subsingleton.elim _ _
    refine ⟨0, fun _ ↦ 0, inferInstance, .of_isEmpty _, by simp, fun X ↦ ?_, fun W _ ↦ ?_⟩
    · simp [hX X]
    · simp [hX]
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace H B
  obtain ⟨μ, η, V, hVo, hVu, hrep, hsup⟩ := exists_glued (H := H) hL
  have := isFiniteMeasureOnCompacts_of_iUnion_eq_univ hVo hVu fun n ↦ (hrep n).finite
  have hrepX := apply_eq_integral_of_isRepOn hVo hVu hrep
  refine ⟨μ, η, this, (hrep 0).meas, (hrep 0).norm, hrepX, fun W hW ↦ le_antisymm ?_
    (supOn_le_of_apply_eq_integral (hrep 0).norm hrepX W)⟩
  rw [hW.measure_eq_iSup_isCompact μ]
  exact iSup₂_le fun K hKW ↦ iSup_le fun hK ↦ measure_le_supOn hVo hVu hrep hsup hrepX hW hK hKW

include H in
/-- `TauCeti.measure_eq_and_ae_eq_of_apply_eq_integral_inner_section` when the model fibre is an
inner product space. -/
private theorem measure_eq_and_ae_eq_of_apply_eq_integral_inner_section_aux {μ₁ μ₂ : Measure B}
    [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μ₂] {η₁ η₂ : ∀ x, E x}
    (hη₁m : AEStronglyMeasurableSection ℝ F μ₁ η₁) (hη₂m : AEStronglyMeasurableSection ℝ F μ₂ η₂)
    (hη₁ : ∀ᵐ x ∂μ₁, ‖η₁ x‖ = 1) (hη₂ : ∀ᵐ x ∂μ₂, ‖η₂ x‖ = 1)
    (h₁ : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η₁ x, (X : ∀ x, E x) x⟫ ∂μ₁)
    (h₂ : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η₂ x, (X : ∀ x, E x) x⟫ ∂μ₂) :
    μ₁ = μ₂ ∧ ∀ᵐ x ∂μ₁, η₁ x = η₂ x := by
  classical
  rcases isEmpty_or_nonempty B with hB | hB
  · exact ⟨Subsingleton.elim _ _, ae_of_all _ fun x ↦ isEmptyElim x⟩
  have hL := exists_le_of_apply_eq_integral_inner_section (hη₁.mono fun _ h ↦ h.le) h₁
  choose U hUo hxU _ huniq using exists_nhds_isRepOn (H := H) hL
  obtain ⟨s, hs⟩ := exists_seq_iUnion_eq_univ_of_mem_nhds fun x ↦ (hUo x).mem_nhds (hxU x)
  have hrepOn {μ : Measure B} [IsFiniteMeasureOnCompacts μ] {η : ∀ x, E x}
      (hηm : AEStronglyMeasurableSection ℝ F μ η) (hη : ∀ᵐ x ∂μ, ‖η x‖ = 1)
      (h : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ)
      (W : Set B) : IsRepOn L W μ η :=
    ⟨fun K hK _ ↦ hK.measure_lt_top, hηm, hη, fun X _ ↦ h X⟩
  have key (n : ℕ) := huniq (s n) _ (hUo _) subset_rfl μ₁ μ₂ η₁ η₂
    (hrepOn hη₁m hη₁ h₁ _) (hrepOn hη₂m hη₂ h₂ _)
  refine ⟨(Measure.ext_iff_of_iUnion_eq_univ hs).2 fun n ↦ (key n).1, ?_⟩
  rw [← Measure.restrict_univ (μ := μ₁), ← hs]
  exact (ae_restrict_iUnion_iff _ _).2 fun n ↦ (key n).2

end Global

section NormedModel

/-! ### Normed model fibres

The inner product of the model fibre plays no role in the statements: a bundle with a normed model
fibre of finite dimension, such as the tangent bundle of a Riemannian manifold, is also a bundle
with a Euclidean model fibre, with the same sections. -/

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E] [FiniteDimensional ℝ F]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [ChartedSpace H B] [T2Space B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  {L : compactlySupportedSections F E →ₗ[ℝ] ℝ}

omit [T2Space B] [SecondCountableTopology B] [BorelSpace B] in
variable (F E) in
/-- A continuous Riemannian bundle with a normed model fibre of finite dimension is one with an
inner product space as model fibre, with the same compactly supported continuous sections and the
same a.e.-strongly measurable sections. -/
private theorem exists_euclidean_modelFiber :
    ∃ (F' : Type) (_ : NormedAddCommGroup F') (_ : InnerProductSpace ℝ F')
      (_ : FiniteDimensional ℝ F') (_ : TopologicalSpace (TotalSpace F' E))
      (_ : FiberBundle F' E) (_ : VectorBundle ℝ F' E) (_ : IsContinuousRiemannianBundle F' E),
      (∀ X : ∀ x, E x, X ∈ compactlySupportedSections F' E ↔ X ∈ compactlySupportedSections F E) ∧
      ∀ (μ : Measure B) (η : ∀ x, E x),
        AEStronglyMeasurableSection ℝ F' μ η ↔ AEStronglyMeasurableSection ℝ F μ η := by
  let F' := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  let φ : F ≃L[ℝ] F' := toEuclidean
  let := totalSpaceModelFiberInduced F F' E
  have hi := isInducing_totalSpaceModelFiberInduced F F' E
  let := FiberBundle.ofModelFiberHomeomorph F φ.toHomeomorph hi
  let := VectorBundle.ofModelFiberContinuousLinearEquiv F φ hi
  have := hi.continuous.continuousFiberNorm
  exact ⟨F', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ContinuousFiberNorm.isContinuousRiemannianBundle (F := F') (E := E),
    fun _ ↦ hi.mem_compactlySupportedSections_modelFiber_iff,
    fun _ _ ↦ φ.aestronglyMeasurableSection_modelFiber_iff hi⟩

include H in
/-- **The Riesz representation theorem for sections of a Riemannian vector bundle.** Let `E` be a
continuous Riemannian vector bundle of finite rank over a Hausdorff, second-countable manifold `B`
modelled on a finite-dimensional space. A linear functional `L` on the compactly supported
continuous sections of `E` that is bounded above on the sections of norm at most one supported in
each compact set is integration against a measure `μ`, finite on compact sets, with an
a.e.-strongly measurable section `η` of norm one `μ`-almost everywhere:
`L X = ∫ ⟪η x, X x⟫ dμ(x)`. On each open set `W`, `μ W` is the supremum of `L X` over the sections
`X` of norm at most one supported in `W`. -/
theorem exists_apply_eq_integral_inner_section
    (hL : ∀ K : Set B, IsCompact K → ∃ C : ℝ, ∀ X : compactlySupportedSections F E,
      tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ K → (∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1) → L X ≤ C) :
    ∃ (μ : Measure B) (η : ∀ x, E x), IsFiniteMeasureOnCompacts μ ∧
      AEStronglyMeasurableSection ℝ F μ η ∧ (∀ᵐ x ∂μ, ‖η x‖ = 1) ∧
      (∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η x, (X : ∀ x, E x) x⟫ ∂μ) ∧
      ∀ W : Set B, IsOpen W → μ W =
        ⨆ (X : compactlySupportedSections F E) (_ : tsupport (fun x ↦ ‖(X : ∀ x, E x) x‖) ⊆ W)
          (_ : ∀ x, ‖(X : ∀ x, E x) x‖ ≤ 1), ENNReal.ofReal (L X) := by
  obtain ⟨F', _, _, _, _, _, _, _, hmem, hmeas⟩ := exists_euclidean_modelFiber F E
  let L' : compactlySupportedSections F' E →ₗ[ℝ] ℝ :=
    L ∘ₗ Submodule.inclusion fun _ hX ↦ (hmem _).1 hX
  obtain ⟨μ, η, hμ, hηm, hη, hrep, hsup⟩ := exists_apply_eq_integral_inner_section_aux
    (H := H) (L := L') fun K hK ↦ (hL K hK).imp fun C hC X ↦ hC ⟨X, (hmem _).1 X.property⟩
  refine ⟨μ, η, hμ, (hmeas μ η).1 hηm, hη,
    fun X ↦ hrep ⟨X, (hmem _).2 X.property⟩, fun W hW ↦ (hsup W hW).trans (le_antisymm ?_ ?_)⟩
  · exact iSup_le fun X ↦
      le_iSup_of_le (⟨X, (hmem _).1 X.property⟩ : compactlySupportedSections F E) le_rfl
  · exact iSup_le fun X ↦
      le_iSup_of_le (⟨X, (hmem _).2 X.property⟩ : compactlySupportedSections F' E) le_rfl

include H in
/-- **Uniqueness in the Riesz representation theorem for sections.** Two measures finite on
compact sets, with a.e.-strongly measurable sections of norm one almost everywhere, that represent
the same functional on the compactly supported continuous sections are equal, and the sections
agree almost everywhere. -/
theorem measure_eq_and_ae_eq_of_apply_eq_integral_inner_section {μ₁ μ₂ : Measure B}
    [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μ₂] {η₁ η₂ : ∀ x, E x}
    (hη₁m : AEStronglyMeasurableSection ℝ F μ₁ η₁) (hη₂m : AEStronglyMeasurableSection ℝ F μ₂ η₂)
    (hη₁ : ∀ᵐ x ∂μ₁, ‖η₁ x‖ = 1) (hη₂ : ∀ᵐ x ∂μ₂, ‖η₂ x‖ = 1)
    (h₁ : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η₁ x, (X : ∀ x, E x) x⟫ ∂μ₁)
    (h₂ : ∀ X : compactlySupportedSections F E, L X = ∫ x, ⟪η₂ x, (X : ∀ x, E x) x⟫ ∂μ₂) :
    μ₁ = μ₂ ∧ ∀ᵐ x ∂μ₁, η₁ x = η₂ x := by
  obtain ⟨F', _, _, _, _, _, _, _, hmem, hmeas⟩ := exists_euclidean_modelFiber F E
  exact measure_eq_and_ae_eq_of_apply_eq_integral_inner_section_aux (H := H)
    (L := L ∘ₗ Submodule.inclusion fun _ hX ↦ (hmem _).1 hX)
    ((hmeas μ₁ η₁).2 hη₁m) ((hmeas μ₂ η₂).2 hη₂m) hη₁ hη₂
    (fun X ↦ h₁ ⟨X, (hmem _).1 X.property⟩) fun X ↦ h₂ ⟨X, (hmem _).1 X.property⟩

end NormedModel

end TauCeti
