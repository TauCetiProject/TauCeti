/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair
import TauCeti.Topology.VectorBundle.Thom.Attachment.Basic

/-!
# The characteristic maps of several Morse–Bott submanifolds on one level

Let `i j : S j → M`, for `j` in a finite index type, be compact nondegenerate critical
submanifolds with pairwise disjoint images of a smooth function `f` on a Hausdorff,
finite-dimensional, boundaryless manifold, all on the level `f = c`, with Morse index `r j` along
`i j`. Choose a smooth fibre metric `g j` on the normal bundle of `i j` and any Morse–Bott normal
form `Θ j` of `f` along `i j`: a smooth partial diffeomorphism from the total space of the normal
bundle to `M`, defined on the zero section and sending it to `i j`, with
`f (Θ j v) = c + ½ Hessₛ (v, v)` on its source. For `ε > 0` the characteristic map of `Θ j`
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap`) is a map of pairs
`(D_ε(ν⁻ j), S_ε(ν⁻ j)) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` from the disc-sphere pair of the negative
normal bundle `ν⁻ j` of `i j`.

This file proves that for all small `ε` with the band `f⁻¹[c - ε, c + ε]` compact and all its
critical points on the submanifolds, these characteristic maps together induce isomorphisms

`⨁ j, Hₙ(D_ε(ν⁻ j), S_ε(ν⁻ j)) ≅ Hₙ({f ≤ c + ε}, {f ≤ c - ε})` and
`Hⁿ({f ≤ c + ε}, {f ≤ c - ε}) ≅ ⨁ j, Hⁿ(D_ε(ν⁻ j), S_ε(ν⁻ j))`

on relative singular homology and cohomology, with arbitrary coefficients, in every degree. For a
single submanifold this is `exists_isIso_singularHomologyMap_negativeDiscCharacteristicMap`, in
the namespace `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`.

The normal forms are arbitrary, so the decomposition of the relative homology across the level
is given by explicit maps, one for each critical submanifold, read through any choice of normal
forms. This is what comparisons of these decompositions need, for instance along a diffeomorphism
carrying the normal forms of one function to normal forms of another, or between two choices of
normal forms of the same function.

The proof attaches the negative disc bundles through the normal forms
(`exists_sublevel_union_iUnion_negativeDiscBundle_deformation_of_normalForm`, in the namespace
`TauCeti.SmoothEmbedding`) and applies the decomposition of a finite disc-bundle attachment
inside a strong deformation retract
(`TauCeti.isIso_biproductDesc_singularHomologyMap_of_homotopyRel_attach_gaugeDiscBundles` and
`TauCeti.isIso_biproductLift_singularCohomologyMap_of_homotopyRel_attach_gaugeDiscBundles`).

## Main results

In the namespace `TauCeti.SmoothEmbedding`:

* `exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap`: the
  characteristic maps of the normal forms induce
  `⨁ j, Hₙ(D_ε(ν⁻ j), S_ε(ν⁻ j)) ≅ Hₙ({f ≤ c + ε}, {f ≤ c - ε})`.
* `exists_isIso_biproductLift_singularCohomologyMap_negativeDiscCharacteristicMap`: the same in
  cohomology.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, *Topics in Morse theory: lecture notes*, 2006,
  Theorem 15.4.
-/

public section

noncomputable section

open Bundle CategoryTheory Function Limits Set Topology
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

namespace SmoothEmbedding

section AttachingMap

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M] {E' H' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S]
  [ChartedSpace H' S] {f : M → ℝ} {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} (hn : n ≠ 0) {P : Type*}

namespace IsCriticalSubmanifold

variable (h : i.IsCriticalSubmanifold f)
  (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn) (F' : Type*)
  {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M} {c ε : ℝ}

/-- The characteristic map of `Θ` (`IsCriticalSubmanifold.negativeDiscCharacteristicMap`) with
its values in a set `U` between the lower sublevel `{f ≤ c - ε}` and `{f ≤ c + ε}` which contains
the image of the negative disc bundle: the map of pairs `(D_ρ(ν⁻), S_ρ(ν⁻)) ⟶ (U, {f ≤ c - ε})`
given by `v ↦ Θ v`. -/
private def negativeDiscAttachingMap (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε) ⟶
      TopPair.ofInclusion (X := TopCat.of M) hXU :=
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  have hD (v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) :
      (⟨v.val.proj, v.val.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈
        h.negativeDiscBundle hn P g ε :=
    (mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property
  TopPair.ofInclusionMap _ _
    ⟨fun v ↦ ⟨Θ ⟨v.val.proj, v.val.snd⟩, hDU (mem_image_of_mem Θ (hD v))⟩,
      (hΘc.comp_continuous ((isEmbedding_totalSpace_subbundle P F'
        (h.negativeNormalSpace hn g)).continuous.comp continuous_subtypeVal) hD).subtype_mk _⟩
    fun v hv ↦ (mem_negativeSphereBundle_iff_apply_le hΘf (hD v)).1
      ((mem_gaugeSphereBundle_negativeNormalGauge hn hε).1 hv)

private theorem coe_negativeDiscAttachingMap_fst_apply (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε),
      (TopPair.Hom.fst (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU) v).val =
        Θ ⟨v.val.proj, v.val.snd⟩ := by
  simp [negativeDiscAttachingMap]

/-- The range of `negativeDiscAttachingMap` is the image of the negative disc bundle under `Θ`. -/
private theorem range_negativeDiscAttachingMap_fst (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    range (TopPair.Hom.fst (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU)) =
      Subtype.val ⁻¹' (Θ '' h.negativeDiscBundle hn P g ε) := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  ext u
  have hφ := h.coe_negativeDiscAttachingMap_fst_apply hn g F' hε hΘc hΘf hXU hDU
  refine ⟨?_, fun ⟨x, hx, hxu⟩ ↦ ⟨⟨⟨x.proj,
    ⟨x.snd, mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hx⟩⟩,
    (mem_gaugeDiscBundle_negativeNormalGauge hn hε).2 hx⟩, Subtype.ext ((hφ _).trans hxu)⟩⟩
  rintro ⟨v, rfl⟩
  exact ⟨_, (mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property, (hφ v).symm⟩

/-- A point of the negative disc bundle which `negativeDiscAttachingMap` sends into the lower
sublevel `{f ≤ c - ε}` lies in the negative sphere bundle. -/
private theorem mem_gaugeSphereBundle_of_negativeDiscAttachingMap_fst_mem (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε),
      TopPair.Hom.fst (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU) v ∈
          (Subtype.val ⁻¹' {y | f y ≤ c - ε} : Set U) →
        (v : TotalSpace F' fun s ↦ h.negativeNormalSpace hn g s) ∈
          gaugeSphereBundle (h.negativeNormalGauge hn g F' ε) := fun v hv ↦ by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  have hv' : (TopPair.Hom.fst (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU) v).val ∈
      {y | f y ≤ c - ε} := hv
  rw [h.coe_negativeDiscAttachingMap_fst_apply hn g F' hε hΘc hΘf hXU hDU v] at hv'
  exact (mem_gaugeSphereBundle_negativeNormalGauge hn hε).2
    ((mem_negativeSphereBundle_iff_apply_le hΘf
      ((mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property)).2 hv')

/-- If `Θ` is injective on the negative disc bundle, and the disc bundle of the gauge is compact,
then `negativeDiscAttachingMap` is a closed embedding of it. -/
private theorem isClosedEmbedding_negativeDiscAttachingMap_fst [T2Space M] (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (hΘi : InjOn Θ (h.negativeDiscBundle hn P g ε))
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    CompactSpace (gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) →
      IsClosedEmbedding
        (TopPair.Hom.fst (h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU)) := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  intro hc
  have : CompactSpace (gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε)).fst := hc
  have : T2Space (TopPair.ofInclusion (X := TopCat.of M) hXU).fst := inferInstanceAs (T2Space U)
  have hφ := h.coe_negativeDiscAttachingMap_fst_apply hn g F' hε hΘc hΘf hXU hDU
  have hD (v : gaugeDiscBundle (h.negativeNormalGauge hn g F' ε)) :=
    (mem_gaugeDiscBundle_negativeNormalGauge hn hε (P := P)).1 v.property
  refine (TopPair.Hom.fst _).hom.continuous.isClosedEmbedding fun v w hvw ↦ Subtype.ext ?_
  refine injective_totalSpace_subbundle P F' _ (hΘi (hD v) (hD w) ?_)
  rw [← hφ v, ← hφ w, hvw]

/-- Followed by the inclusion `(U, {f ≤ c - ε}) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})`,
`negativeDiscAttachingMap` is the characteristic map of `Θ`. -/
private theorem negativeDiscAttachingMap_comp_ofInclusionMap [FiniteDimensional ℝ E] (hε : 0 < ε)
    (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U) (hDU : Θ '' h.negativeDiscBundle hn P g ε ⊆ U)
    (hUT : U ⊆ {y | f y ≤ c + ε}) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    h.negativeDiscAttachingMap hn g F' hε hΘc hΘf hXU hDU ≫
        TopPair.ofInclusionMap (X := TopCat.of M) (Y := TopCat.of M) hXU (hXU.trans hUT)
          (ContinuousMap.inclusion hUT) (fun _ hx ↦ by simpa using hx) =
      h.negativeDiscCharacteristicMap hn g F' hε hΘc hΘf :=
  h.eq_negativeDiscCharacteristicMap hn g F' hε hΘc hΘf _ fun v ↦ by
    simp only [TopPair.Hom.fst_comp]
    exact (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply (X := TopCat.of M)
      (Y := TopCat.of M) (hst := hXU) (hst' := hXU.trans hUT) _ _ _)).trans
        (h.coe_negativeDiscAttachingMap_fst_apply hn g F' hε hΘc hΘf hXU hDU v)

end IsCriticalSubmanifold

end AttachingMap

section Family

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- The characteristic maps of normal forms `Θ j` along finitely many compact Morse–Bott
submanifolds, with values in a set `U` which consists of the lower sublevel `{f ≤ c - ε}` and the
images `Θ j (D_ε j)` of the negative disc bundles, attach the negative disc bundles to
`{f ≤ c - ε}` inside `U` when these images are pairwise disjoint: they are closed embeddings of
the disc bundles, which meet `{f ≤ c - ε}` only along the sphere bundles, and their images cover
`U` together with `{f ≤ c - ε}`. -/
private theorem attach_negativeDiscAttachingMap [T2Space M] [∀ j, CompactSpace (S j)]
    (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    {c ε : ℝ} (hε : 0 < ε)
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    (r : ι → ℕ)
    (Θ : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      ∀ j, PartialDiffeomorph ((J j).prod 𝓘(ℝ, P j)) I
        (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) M ∞)
    (hΘf : ∀ j, ∀ x ∈ (Θ j).source,
      f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
    ∀ (hD : ∀ j, (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε ⊆ (Θ j).source)
      {U : Set M} (hXU : {y | f y ≤ c - ε} ⊆ U)
      (hDU : ∀ j, Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε ⊆ U),
      U ⊆ {y | f y ≤ c - ε} ∪
        ⋃ j, Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε →
      Pairwise (Disjoint on fun j ↦
        Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε) →
      let φ := fun j ↦ (h j).negativeDiscAttachingMap hn (g j).toRiemannianMetric
        (Fin (r j) → ℝ) hε ((Θ j).contMDiffOn.continuousOn.mono (hD j))
        (fun x hx ↦ hΘf j x (hD j hx)) hXU (hDU j)
      (∀ j, IsClosedEmbedding (TopPair.Hom.fst (φ j))) ∧
      (∀ j (v : gaugeDiscBundle
          ((h j).negativeNormalGauge hn (g j).toRiemannianMetric (Fin (r j) → ℝ) ε)),
        TopPair.Hom.fst (φ j) v ∈ (Subtype.val ⁻¹' {y | f y ≤ c - ε} : Set U) →
          (v : TotalSpace (Fin (r j) → ℝ)
              fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) ∈
            gaugeSphereBundle
              ((h j).negativeNormalGauge hn (g j).toRiemannianMetric (Fin (r j) → ℝ) ε)) ∧
      (Pairwise fun j l ↦
        Disjoint (range (TopPair.Hom.fst (φ j)) \ Subtype.val ⁻¹' {y | f y ≤ c - ε})
          (range (TopPair.Hom.fst (φ l)) \ Subtype.val ⁻¹' {y | f y ≤ c - ε})) ∧
      (Subtype.val ⁻¹' {y | f y ≤ c - ε} : Set U) ∪ ⋃ j, range (TopPair.Hom.fst (φ j)) =
        univ := by
  let _ (j : ι) : FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    (i j).normalSpaceFiberBundle hn (hdim j)
  have _ (j : ι) : VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    (i j).normalSpaceVectorBundle hn (hdim j)
  let _ (j : ι) : TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
      fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
    subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
  intro hD U hXU hDU hU hdisj φ
  have (j : ι) : T2Space (S j) := (i j).isEmbedding.t2Space
  have hrange (j : ι) : range (TopPair.Hom.fst (φ j)) =
      Subtype.val ⁻¹' (Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε) :=
    (h j).range_negativeDiscAttachingMap_fst hn (g j).toRiemannianMetric _ hε _ _ hXU (hDU j)
  refine ⟨fun j ↦ ?_, fun j ↦ (h j).mem_gaugeSphereBundle_of_negativeDiscAttachingMap_fst_mem hn
    (g j).toRiemannianMetric _ hε _ _ hXU (hDU j), fun j l hjl ↦ ?_, ?_⟩
  · refine (h j).isClosedEmbedding_negativeDiscAttachingMap_fst hn (g j).toRiemannianMetric _ hε
      _ _ ((Θ j).injOn.mono (hD j)) hXU (hDU j) ?_
    -- The disc bundle of the gauge is the compact negative disc bundle.
    refine isCompact_iff_compactSpace.1 <|
      (isEmbedding_totalSpace_subbundle (P j) _ _).isCompact_iff.2 ?_
    rw [IsCriticalSubmanifold.image_gaugeDiscBundle_negativeNormalGauge hn _ _ hε]
    exact (h j).isCompact_negativeDiscBundle hn hfs (hdim j) (g j) ε
  · dsimp only
    rw [hrange j, hrange l]
    exact ((hdisj hjl).preimage Subtype.val).mono sdiff_subset sdiff_subset
  · refine eq_univ_of_forall fun u ↦ ?_
    rcases hU u.property with hu | hu
    · exact Or.inl hu
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
      exact Or.inr (mem_iUnion.2 ⟨j, (hrange j).ge hj⟩)

/-- Given an attachment of the negative disc bundles of finitely many compact Morse–Bott
submanifolds through normal forms `Θ j` inside a strong deformation retract of `{f ≤ c + ε}`, the
characteristic maps of the `Θ j` induce direct-sum isomorphisms on relative singular homology and
cohomology. -/
private theorem isIso_negativeDiscCharacteristicMap_of_homotopyRel [T2Space M] [Finite ι]
    [∀ j, CompactSpace (S j)] (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c ε : ℝ} (hε : 0 < ε)
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {r : ι → ℕ} (hr : ∀ j s, manifoldMorseIndex I f (i j s) = r j)
    (Θ : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      ∀ j, PartialDiffeomorph ((J j).prod 𝓘(ℝ, P j)) I
        (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) M ∞)
    (hΘf : ∀ j, ∀ x ∈ (Θ j).source,
      f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
    ∀ (hD : ∀ j, (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε ⊆ (Θ j).source),
      Pairwise (Disjoint on fun j ↦
        Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε) →
      ∀ ret : C({y | f y ≤ c + ε}, ↥({y | f y ≤ c + ε} ∩ ({y | f y ≤ c - ε} ∪
        ⋃ j, Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε))),
      ((ContinuousMap.inclusion inter_subset_left).comp ret).HomotopyRel (ContinuousMap.id _)
        {y | (y : M) ∈ {y | f y ≤ c - ε} ∪
          ⋃ j, Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε} →
      (∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] [HasFiniteBiproducts C]
          (R : C) (k : ℕ),
        IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
          ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (Fin (r j) → ℝ) hε
            ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx)) R k)) ∧
      ∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] (R : C)
        (K : Type*) [Ring K] [Linear K C] (N : C) (k : ℕ),
        IsIso (biproduct.lift fun j ↦ TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
          ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (Fin (r j) → ℝ) hε
            ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx)) k) := by
  let _ (j : ι) : FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    (i j).normalSpaceFiberBundle hn (hdim j)
  have _ (j : ι) : VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    (i j).normalSpaceVectorBundle hn (hdim j)
  let _ (j : ι) : TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
      fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
    subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have (j : ι) : IsManifold (J j) (∞ + 1) (S j) := by
    simpa using (inferInstance : IsManifold (J j) ∞ (S j))
  have hV (j : ι) := (h j).hasLocalContMDiffSubbundleFrames_negativeNormalSpace hn (k := ∞)
    (by simp) (fun s ↦ (hfs (i j s)).of_le (by simp)) (hdim j) (g j) (hr j)
  let _ (j : ι) := (hV j).fiberBundle
  have _ (j : ι) := (hV j).vectorBundle
  set D := fun j ↦ (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε
  set U := {y | f y ≤ c - ε} ∪ ⋃ j, Θ j '' D j
  intro hD hdisj ret G
  have hΘc (j : ι) : ContinuousOn (Θ j) (D j) := (Θ j).contMDiffOn.continuousOn.mono (hD j)
  have hΘD (j : ι) (x) (hx : x ∈ D j) := hΘf j x (hD j hx)
  have hXU : {y | f y ≤ c - ε} ⊆ U := subset_union_left
  have hDU (j : ι) : Θ j '' D j ⊆ U :=
    (subset_iUnion (fun j ↦ Θ j '' D j) j).trans subset_union_right
  have hUT : U ⊆ {y | f y ≤ c + ε} := union_subset (sublevel_mono f (by linarith)) <|
    iUnion_subset fun j ↦ by
      rintro _ ⟨x, hx, rfl⟩
      exact (IsCriticalSubmanifold.apply_le_of_mem_negativeDiscBundle (hΘD j) hx).trans
        (by linarith)
  -- The characteristic maps, with values in `U`, attach the negative disc bundles to
  -- `{f ≤ c - ε}` inside `U`, and `{f ≤ c + ε}` deformation retracts onto `U`.
  obtain ⟨hφ, hφX, hφdisj, hφcover⟩ :=
    attach_negativeDiscAttachingMap hn h hfs hε hdim g r Θ hΘf hD hXU hDU subset_rfl hdisj
  have hρ (j : ι) := IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
    (h j).toIsCriticalSubmanifold (g j).toRiemannianMetric (F' := Fin (r j) → ℝ) (by simp)
    (fun s ↦ (hfs (i j s)).of_le (by simp)) (hdim j) hε
  have hX : IsClosed (Subtype.val ⁻¹' {y | f y ≤ c - ε} : Set U) :=
    (isClosed_le hfs.continuous continuous_const).preimage continuous_subtypeVal
  have G' : ((ContinuousMap.inclusion hUT).comp
      ((ContinuousMap.inclusion inter_subset_right).comp ret)).HomotopyRel (ContinuousMap.id _)
      {y | (y : M) ∈ U} :=
    G.cast (ContinuousMap.ext fun _ ↦ rfl) rfl
  have hcomp (j : ι) := (h j).negativeDiscAttachingMap_comp_ofInclusionMap hn
    (g j).toRiemannianMetric (Fin (r j) → ℝ) hε (hΘc j) (hΘD j) hXU (hDU j) hUT
  refine ⟨fun R k ↦ ?_, fun R K _ _ N k ↦ ?_⟩
  · have := isIso_biproductDesc_singularHomologyMap_of_homotopyRel_attach_gaugeDiscBundles hρ hXU
      hUT hφ hX hφX hφdisj hφcover _ G' R k
    simpa only [hcomp] using this
  · have := isIso_biproductLift_singularCohomologyMap_of_homotopyRel_attach_gaugeDiscBundles hρ
      hXU hUT hφ hX hφX hφdisj hφcover _ G' R K N k
    simpa only [hcomp] using this

/-- **The characteristic maps of any Morse–Bott normal forms decompose the relative homology
across a level of finitely many Morse–Bott submanifolds.** Let `i j : S j → M`, for `j` in a
finite index type, be nondegenerate critical submanifolds of a smooth function `f` on a Hausdorff,
finite-dimensional, boundaryless manifold, each modelled on its own space, with `S j` compact,
pairwise disjoint images and Morse index `r j` at every point of `i j`. Let `g j` be a smooth
fibre metric on the normal bundle of `i j`, and give the total space of the negative normal spaces
relative to `g j` the topology of a subspace of the normal bundle. Let `Θ j` be any smooth partial
diffeomorphism from the total space of the normal bundle of `i j` to `M`, defined on the zero
section and sending it to `i j`, which puts `f` in the Morse–Bott normal form
`f (Θ j v) = c + ½ Hessₛ (v, v)` on its source.

Then there is an `ε₀ > 0` with the following property. Let `0 < ε < ε₀` be such that the band
`f⁻¹[c - ε, c + ε]` is compact and all its critical points lie on the submanifolds. Then each
negative disc bundle `D_ε j` lies in the source of `Θ j`, and the characteristic maps
`(D_ε j, S_ε j) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of the `Θ j`
(`IsCriticalSubmanifold.negativeDiscCharacteristicMap`) induce an isomorphism
`⨁ j, Hₖ(D_ε j, S_ε j) ≅ Hₖ({f ≤ c + ε}, {f ≤ c - ε})` on relative singular homology, with
coefficients in any abelian category with coproducts, in every degree. -/
theorem exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap
    [T2Space M] [Finite ι] [∀ j, CompactSpace (S j)]
    (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ}
    (hd : Pairwise (Disjoint on fun j ↦ range (i j)))
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {r : ι → ℕ} (hr : ∀ j s, manifoldMorseIndex I f (i j s) = r j)
    (Θ : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      ∀ j, PartialDiffeomorph ((J j).prod 𝓘(ℝ, P j)) I
        (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) M ∞)
    (hΘz : ∀ j s, zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s ∈ (Θ j).source)
    (hΘi : ∀ j s, Θ j (zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s) = i j s)
    (hΘf : ∀ j, ∀ x ∈ (Θ j).source,
      f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε), ε < ε₀ → IsCompact (f ⁻¹' Icc (c - ε) (c + ε)) →
      criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ j, range (i j) →
      ∃ hD : ∀ j, (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε ⊆ (Θ j).source,
        ∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
          [HasFiniteBiproducts C] (R : C) (k : ℕ),
          IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
            ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (Fin (r j) → ℝ) hε
              ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx)) R k) := by
  let _ (j : ι) : FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    (i j).normalSpaceFiberBundle hn (hdim j)
  have _ (j : ι) : VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    (i j).normalSpaceVectorBundle hn (hdim j)
  obtain ⟨ε₀, hε₀, hmain⟩ :=
    exists_sublevel_union_iUnion_negativeDiscBundle_deformation_of_normalForm hn h hfs hd hdim g Θ
      hΘz hΘi hΘf
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ hcompact hcrit ↦ ?_⟩
  obtain ⟨hD, hdisj, ret, -, ⟨G⟩⟩ := hmain ε ⟨hε, hεε₀⟩ hcompact hcrit
  -- The universe of the unused cohomology coefficient ring is irrelevant; take it to be `0`.
  exact ⟨hD, (isIso_negativeDiscCharacteristicMap_of_homotopyRel.{u, v, w, _, _, _, _, _, 0} hn h
    hfs hε hdim g hr Θ hΘf hD hdisj ret G).1⟩

/-- **The characteristic maps of any Morse–Bott normal forms decompose the relative cohomology
across a level of finitely many Morse–Bott submanifolds.** Under the hypotheses of
`exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap`, there is an
`ε₀ > 0` such that for `0 < ε < ε₀` with the band `f⁻¹[c - ε, c + ε]` compact and all its
critical points on the submanifolds, the characteristic maps of the `Θ j` induce an isomorphism
`Hᵏ({f ≤ c + ε}, {f ≤ c - ε}) ≅ ⨁ j, Hᵏ(D_ε j, S_ε j)` on relative singular cohomology, with
arbitrary coefficients, in every degree. -/
theorem exists_isIso_biproductLift_singularCohomologyMap_negativeDiscCharacteristicMap
    [T2Space M] [Finite ι] [∀ j, CompactSpace (S j)]
    (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ}
    (hd : Pairwise (Disjoint on fun j ↦ range (i j)))
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {r : ι → ℕ} (hr : ∀ j s, manifoldMorseIndex I f (i j s) = r j)
    (Θ : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      ∀ j, PartialDiffeomorph ((J j).prod 𝓘(ℝ, P j)) I
        (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) M ∞)
    (hΘz : ∀ j s, zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s ∈ (Θ j).source)
    (hΘi : ∀ j s, Θ j (zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s) = i j s)
    (hΘf : ∀ j, ∀ x ∈ (Θ j).source,
      f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε), ε < ε₀ → IsCompact (f ⁻¹' Icc (c - ε) (c + ε)) →
      criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ j, range (i j) →
      ∃ hD : ∀ j, (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε ⊆ (Θ j).source,
        ∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] (R : C)
          (K : Type*) [Ring K] [Linear K C] (N : C) (k : ℕ),
          IsIso (biproduct.lift fun j ↦ TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
            ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (Fin (r j) → ℝ) hε
              ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx)) k) := by
  let _ (j : ι) : FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    (i j).normalSpaceFiberBundle hn (hdim j)
  have _ (j : ι) : VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    (i j).normalSpaceVectorBundle hn (hdim j)
  obtain ⟨ε₀, hε₀, hmain⟩ :=
    exists_sublevel_union_iUnion_negativeDiscBundle_deformation_of_normalForm hn h hfs hd hdim g Θ
      hΘz hΘi hΘf
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ hcompact hcrit ↦ ?_⟩
  obtain ⟨hD, hdisj, ret, -, ⟨G⟩⟩ := hmain ε ⟨hε, hεε₀⟩ hcompact hcrit
  exact ⟨hD, (isIso_negativeDiscCharacteristicMap_of_homotopyRel hn h hfs hε hdim g hr Θ hΘf hD
    hdisj ret G).2⟩

end Family

end SmoothEmbedding

end TauCeti
