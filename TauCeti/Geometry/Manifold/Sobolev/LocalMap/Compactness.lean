/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Basic
public import TauCeti.Topology.ContinuousMap.Ascoli.Exhaustion
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Sobolev.Local.Morrey.Equicontinuity
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Manifold.Sobolev.LocalMap.WeakDeriv.Calculus

/-!
# Locally uniform compactness of manifold-valued Sobolev maps

Weak differential bounds in source charts on a surface give equicontinuity on compact sets,
provided the maps have a common compact image there. A smooth Euclidean map injective on the
compact image has bounded differential on it. Apply the local Morrey estimate in Euclidean
space and use the uniformly continuous inverse on the compact image.
-/

public section

open Bundle Filter Function IsManifold MeasureTheory Metric Set TopologicalSpace Topology Uniformity
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] in
/-- Read a tangent-bundle homomorphism over a map from a surface in a source chart, with values
in the actual target tangent space. Its operator norm uses the model-space norm on the source
and the fibre norm at the value of the map. Unlike `chartTangentHom`, only the source is
expressed in coordinates. -/
def sourceChartTangentHom (q : OpenPartialHomeomorph X ℂ) (u : X → M)
    (du : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u x)) (z : ℂ) :
    ℂ →L[ℝ] TangentSpace I (u (q.symm z)) :=
  du (q.symm z) ∘L mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q.symm z ∘L
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] in
/-- The source-chart reading of the zero homomorphism vanishes. -/
@[simp]
theorem sourceChartTangentHom_zero (q : OpenPartialHomeomorph X ℂ) (u : X → M) (z : ℂ) :
    sourceChartTangentHom (I := I) q u (fun _ ↦ 0) z = 0 := by
  rw [sourceChartTangentHom, ContinuousLinearMap.zero_comp]

variable {M : Type*} [UniformSpace M] [ChartedSpace H M]

/-- The differential of a smooth Euclidean-valued map is bounded over a compact subset, using
the continuous Riemannian norm on the source tangent spaces. -/
private theorem exists_norm_mvfderiv_le_of_isCompact
    [IsManifold I ∞ M] [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ y ∈ K, ‖mvfderiv I f y‖ ≤ (C : ℝ) := by
  let g : TangentBundle I M → F := fun z ↦
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)) (tangentMap I 𝓘(ℝ, F) f z)).2
  have hg : Continuous g :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp
      (hf.continuous_tangentMap (by simp)))
  obtain ⟨B, hB⟩ := ((hK.norm_le_bundle (F := E) (E := TangentSpace I) 1).image hg.norm).bddAbove
  refine ⟨B.toNNReal, fun y hy ↦ ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_⟩
  intro v hv
  have h : ‖g ⟨y, v⟩‖ ≤ B := hB (mem_image_of_mem _ ⟨hy, hv.le⟩)
  exact h.trans (Real.le_coe_toNNReal B)

/-- Equicontinuity transfers back through a continuous map injective on the common compact
image of the family. -/
private theorem equicontinuousOn_of_injOn_comp {A ι F : Type*} [TopologicalSpace A]
    [UniformSpace F] [T2Space F] {u : ι → A → M} {f : M → F} {s : Set A} {K : Set M}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hfi : InjOn f K)
    (hKmap : ∀ i, MapsTo (u i) s K) (he : EquicontinuousOn (fun i ↦ f ∘ u i) s) :
    EquicontinuousOn u s := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hcont : Continuous (f ∘ (Subtype.val : K → M)) := hf.domRestrict
  have hinj : Injective (f ∘ (Subtype.val : K → M)) := hfi.injective
  have : CompactSpace (range (f ∘ (Subtype.val : K → M))) :=
    isCompact_iff_compactSpace.1 (isCompact_range hcont)
  let e := (hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  have he' : IsUniformInducing e :=
    IsUniformInducing.of_comp (CompactSpace.uniformContinuous_of_continuous e.continuous)
      (CompactSpace.uniformContinuous_of_continuous e.symm.continuous)
      (by simpa using (IsUniformInducing.id : IsUniformInducing (id : K → K)))
  have hval : IsUniformInducing (Subtype.val : range (f ∘ (Subtype.val : K → M)) → F) := ⟨rfl⟩
  have hf' : IsUniformInducing (f ∘ (Subtype.val : K → M)) :=
    hval.comp he'
  let uK (i : ι) (x : s) : K := ⟨u i x, hKmap i x.property⟩
  have huK : Equicontinuous uK := by
    apply hf'.equicontinuous_iff.2
    change Equicontinuous (s.domRestrict ∘ fun i ↦ f ∘ u i)
    exact (equicontinuous_restrict_iff (fun i ↦ f ∘ u i)).2 he
  have hKval : IsUniformInducing (Subtype.val : K → M) := ⟨rfl⟩
  have huM : Equicontinuous (fun i (x : s) ↦ u i x) := hKval.equicontinuous_iff.1 huK
  exact (equicontinuous_restrict_iff u).1 huM

variable [I.Boundaryless] [IsManifold I ∞ M] {G : StructureGroupoid ℂ}

/-- Read the weak chain rule for a Euclidean-valued test map in one source chart. -/
private theorem hasWeakFDerivOn_comp_sourceChart {u : X → M}
    {du : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u x)}
    {s : Set X} (hs : IsOpen s) (hu : HasWeakMFDerivOnGroupoid G 𝓘(ℝ, ℂ) I u du s)
    {q : OpenPartialHomeomorph X ℂ} (hq : q ∈ G.maximalAtlas X)
    {Ω : Opens ℂ} (hΩq : (Ω : Set ℂ) ⊆ q.target) (hΩ : MapsTo q.symm Ω s)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    HasWeakFDerivOn volume Ω (f ∘ u ∘ q.symm) (fun z ↦
      (mvfderiv I f (u (q.symm z))).comp (sourceChartTangentHom q u du z)) := by
  have hcomp := hu.contMDiffOn_comp hf.contMDiffOn (by simp) hs isOpen_univ (mapsTo_univ _ _)
  have h := hcomp.hasWeakFDerivOn_chart hq (chart_mem_maximalAtlas (0 : F))
  rw [chartAt_self_eq] at h
  have hsub : (Ω : Set ℂ) ⊆ interior ((q.extend 𝓘(ℝ, ℂ)).target ∩
      (q.extend 𝓘(ℝ, ℂ)).symm ⁻¹' (s ∩ (f ∘ u) ⁻¹' (OpenPartialHomeomorph.refl F).source)) :=
    Ω.isOpen.subset_interior_iff.2 fun z hz ↦ by simpa only [mfld_simps] using ⟨hΩq hz, hΩ hz⟩
  have h' := h.mono hsub
  convert h' using 1
  · ext z
    simp [mfld_simps]
  · funext z
    have hq' : ⇑(q.extend 𝓘(ℝ, ℂ)).symm = q.symm := by ext; simp [mfld_simps]
    have hf' : ⇑((OpenPartialHomeomorph.refl F).extend 𝓘(ℝ, F)) = id := by ext; simp [mfld_simps]
    rw [chartTangentHom_apply, hq', hf', ModelWithCorners.range_eq_univ, mfderivWithin_univ,
      mvfderiv_eq_fderiv, fderiv_id, ContinuousLinearMap.id_comp]
    simp only [mvfderiv, Function.comp_apply, sourceChartTangentHom, ContinuousLinearMap.comp_assoc]

variable [FiniteDimensional ℝ E] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Equicontinuity in a source chart.** A family of weakly differentiable maps into a smooth
manifold is equicontinuous on a planar chart domain where its images stay in a common compact
set and the Riemannian norms of its weak differentials have a uniform `Lᵖ` bound, for `p > 2`. -/
theorem equicontinuousOn_sourceChart_of_hasWeakMFDerivOnGroupoid
    {ι : Type*} {u : ι → X → M}
    {du : ∀ i x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u i x)}
    {s : ι → Set X} (hs : ∀ i, IsOpen (s i))
    (hu : ∀ i, HasWeakMFDerivOnGroupoid G 𝓘(ℝ, ℂ) I (u i) (du i) (s i))
    {q : OpenPartialHomeomorph X ℂ} (hq : q ∈ G.maximalAtlas X)
    {Ω : Opens ℂ} (hΩq : (Ω : Set ℂ) ⊆ q.target) (hΩ : ∀ i, MapsTo q.symm Ω (s i))
    {K : Set M} (hK : IsCompact K) (hKmap : ∀ i, MapsTo (u i ∘ q.symm) Ω K)
    {p : ℝ≥0∞} (hp : 2 < p) {B : ℝ≥0}
    (hB : ∀ i, eLpNorm (fun z ↦ ‖sourceChartTangentHom q (u i) (du i) z‖)
      p (volume.restrict Ω) ≤ B) :
    EquicontinuousOn (fun i ↦ u i ∘ q.symm) Ω := by
  obtain ⟨d, f, hf, hfi, -⟩ := hK.exists_contMDiff_injOn_injective_mfderiv_euclidean (I := I)
  obtain ⟨C, hC⟩ := exists_norm_mvfderiv_le_of_isCompact hf hK
  let D (i : ι) (z : ℂ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (mvfderiv I f (u i (q.symm z))).comp (sourceChartTangentHom q (u i) (du i) z)
  have hD (i : ι) : HasWeakFDerivOn volume Ω (f ∘ (u i ∘ q.symm)) (D i) :=
    hasWeakFDerivOn_comp_sourceChart (hs i) (hu i) hq hΩq (hΩ i) hf
  have hc (i : ι) : ContinuousOn (f ∘ (u i ∘ q.symm)) Ω :=
    hf.continuous.comp_continuousOn ((hu i).continuousOn.comp
      (q.continuousOn_symm.mono hΩq) (hΩ i))
  have hMeas (i : ι) : AEStronglyMeasurable (D i) (volume.restrict Ω) :=
    (hD i).locallyIntegrableOn_deriv.aestronglyMeasurable
  have hBound (i : ι) : eLpNorm (D i) p (volume.restrict Ω) ≤ ((C * B : ℝ≥0) : ℝ≥0∞) := by
    have hle : ∀ᵐ z ∂volume.restrict Ω, ‖D i z‖ ≤
        (C : ℝ) * ‖‖sourceChartTangentHom q (u i) (du i) z‖‖ := by
      filter_upwards [self_mem_ae_restrict Ω.isOpen.measurableSet] with z hz
      rw [Real.norm_of_nonneg (norm_nonneg (sourceChartTangentHom q (u i) (du i) z))]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hC _ (hKmap i hz)) (norm_nonneg _))
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hMeas i) hle p).trans ?_
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (hB i) zero_le
  exact equicontinuousOn_of_injOn_comp hK hf.continuous.continuousOn hfi hKmap
    (equicontinuousOn_of_hasWeakFDerivOn_eLpNorm_le hp hc hD hBound)

omit [ChartedSpace ℂ X] [T2Space M] in
/-- Pull equicontinuity of the source-coordinate maps back to the actual open chart domain. -/
private theorem equicontinuousOn_preimage_sourceChart {ι : Type*} {u : ι → X → M}
    {q : OpenPartialHomeomorph X ℂ} {W : Set ℂ}
    (he : EquicontinuousOn (fun i ↦ u i ∘ q.symm) W) :
    EquicontinuousOn u (q.source ∩ q ⁻¹' W) := by
  intro x hx R hR
  have h := he (q x) hx.2 R hR
  have hq := ((q.continuousOn.mono inter_subset_left) x hx).tendsto_nhdsWithin
    (show MapsTo q (q.source ∩ q ⁻¹' W) W from fun _ hy ↦ hy.2)
  filter_upwards [hq.eventually h, self_mem_nhdsWithin] with y hy hy' i
  simpa only [Function.comp_apply, q.left_inv hx.1, q.left_inv hy'.1] using hy i

/-- Near a fixed point, put both compact image and weak gradient bounds on the same tail. -/
private theorem exists_nhds_eventually_equicontinuousOn_of_hasWeakMFDerivOnGroupoid
    {u : ℕ → X → M}
    {du : ∀ n x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u n x)}
    {U : ℕ → Set X} (hOpen : ∀ n, IsOpen (U n))
    (hu : ∀ n, HasWeakMFDerivOnGroupoid G 𝓘(ℝ, ℂ) I (u n) (du n) (U n))
    (hU : ∀ Q : Set X, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ U n)
    (hImage : ∀ Q : Set X, IsCompact Q →
      ∃ K : Set M, IsCompact K ∧ ∀ᶠ n in atTop, MapsTo (u n) Q K)
    {p : ℝ≥0∞} (hp : 2 < p) (x : X) (hq : chartAt ℂ x ∈ G.maximalAtlas X)
    (hGrad : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) →
      closure (W : Set ℂ) ⊆ (chartAt ℂ x).target → ∃ B : ℝ≥0, ∀ᶠ n in atTop,
        eLpNorm (fun z ↦ ‖sourceChartTangentHom (chartAt ℂ x) (u n) (du n) z‖)
          p (volume.restrict W) ≤ B) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      (∃ N : ℕ, EquicontinuousOn (fun n ↦ u (N + n)) O) ∧
      (∃ K : Set M, IsCompact K ∧ ∀ᶠ n in atTop, MapsTo (u n) O K) := by
  let q := chartAt ℂ x
  have hx : x ∈ q.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hrq⟩ := Metric.mem_nhds_iff.1 (q.open_target.mem_nhds (q.map_source hx))
  let W : Opens ℂ := ⟨ball (q x) (r / 2), isOpen_ball⟩
  have hWclosed : closure (W : Set ℂ) ⊆ closedBall (q x) (r / 2) :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hWc : IsCompact (closure (W : Set ℂ)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hWclosed
  have hWq : closure (W : Set ℂ) ⊆ q.target :=
    (hWclosed.trans (closedBall_subset_ball (half_lt_self hr))).trans hrq
  let Q : Set X := q.symm '' closure (W : Set ℂ)
  let O : Set X := q.source ∩ q ⁻¹' (W : Set ℂ)
  have hQ : IsCompact Q := hWc.image_of_continuousOn (q.continuousOn_symm.mono hWq)
  have hO : O ⊆ Q := fun y hy ↦ ⟨q y, subset_closure hy.2, q.left_inv hy.1⟩
  have hqQ : MapsTo q.symm W Q := fun z hz ↦ ⟨z, subset_closure hz, rfl⟩
  obtain ⟨K, hK, hKmap⟩ := hImage Q hQ
  obtain ⟨B, hB⟩ := hGrad W hWc hWq
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hU Q hQ).and (hKmap.and hB))
  have hh (n : ℕ) := hN (N + n) (Nat.le_add_right N n)
  have he : EquicontinuousOn (fun n ↦ u (N + n) ∘ q.symm) W :=
    equicontinuousOn_sourceChart_of_hasWeakMFDerivOnGroupoid
      (fun n ↦ hOpen (N + n)) (fun n ↦ hu (N + n)) hq (subset_closure.trans hWq)
      (fun n _ hz ↦ (hh n).1 (hqQ hz)) hK (fun n ↦ (hh n).2.1.comp hqQ) hp (fun n ↦ (hh n).2.2)
  exact ⟨O, q.continuousOn.isOpen_inter_preimage q.open_source W.isOpen,
    ⟨hx, mem_ball_self (half_pos hr)⟩, ⟨N, equicontinuousOn_preimage_sourceChart he⟩,
    ⟨K, hK, hKmap.mono fun _ hn ↦ hn.mono_left hO⟩⟩

/-- **Locally uniform compactness from weak gradient bounds.** Let the open domains `U n` of a
sequence of maps from a second-countable surface eventually contain each compact subset. Assume
that on each compact subset the images eventually lie in a common compact subset of the target.
If the `Lᵖ` norms of the weak differentials in source charts are eventually bounded on relatively
compact chart domains, for `p > 2`, a single subsequence converges locally uniformly to a
continuous, manifold-valued limit. The weak differentials and the chart bounds can be tested in
the source groupoid, and the gradient norm uses a continuous Riemannian metric in the target. -/
theorem exists_subseq_tendstoLocallyUniformly_of_hasWeakMFDerivOnGroupoid
    [SecondCountableTopology X] [HasGroupoid X G] [(𝓤 M).IsCountablyGenerated]
    {u : ℕ → X → M}
    {du : ∀ n x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace I (u n x)}
    {U : ℕ → Set X} (hOpen : ∀ n, IsOpen (U n))
    (hu : ∀ n, HasWeakMFDerivOnGroupoid G 𝓘(ℝ, ℂ) I (u n) (du n) (U n))
    (hU : ∀ Q : Set X, IsCompact Q → ∀ᶠ n in atTop, Q ⊆ U n)
    (hImage : ∀ Q : Set X, IsCompact Q →
      ∃ K : Set M, IsCompact K ∧ ∀ᶠ n in atTop, MapsTo (u n) Q K)
    {p : ℝ≥0∞} (hp : 2 < p)
    (hGrad : ∀ (x : X) (W : Opens ℂ), IsCompact (closure (W : Set ℂ)) →
      closure (W : Set ℂ) ⊆ (chartAt ℂ x).target → ∃ B : ℝ≥0, ∀ᶠ n in atTop,
        eLpNorm (fun z ↦ ‖sourceChartTangentHom (chartAt ℂ x) (u n) (du n) z‖)
          p (volume.restrict W) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → M, Continuous v ∧
      TendstoLocallyUniformly (fun n ↦ u (φ n)) v atTop := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact ⟨id, strictMono_id, u 0, continuous_iff_continuousAt.2 isEmptyElim,
      tendstoLocallyUniformly_iff_forall_tendsto.2 isEmptyElim⟩
  choose O hO hOx he hK using fun x : X ↦
    exists_nhds_eventually_equicontinuousOn_of_hasWeakMFDerivOnGroupoid hOpen hu hU hImage hp x
      (StructureGroupoid.chart_mem_maximalAtlas G x) (hGrad x)
  obtain ⟨S, hSc, hcover⟩ := countable_cover_nhds (f := O) fun x ↦ (hO x).mem_nhds (hOx x)
  have hxCover : x₀ ∈ ⋃ x ∈ S, O x := by rw [hcover]; exact mem_univ _
  obtain ⟨_, hxS, -⟩ := mem_iUnion₂.1 hxCover
  obtain ⟨a, rfl⟩ := hSc.exists_eq_range ⟨_, hxS⟩
  have hcover' : ⋃ n, O (a n) = univ := by simpa only [biUnion_range] using hcover
  simpa only [hcover', continuousOn_univ, tendstoLocallyUniformlyOn_univ] using
    exists_strictMono_tendstoLocallyUniformlyOn_iUnion_of_eventually_equicontinuousOn
      (fun n ↦ hO (a n)) (fun n ↦ he (a n)) (fun n ↦ hK (a n))

end TauCeti
