/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair
import TauCeti.Topology.VectorBundle.Thom.Attachment.Basic

/-!
# The characteristic maps across a level of finitely many Morse–Bott submanifolds

Let `i j : S j → M`, for `j` in a finite index type, be compact nondegenerate critical submanifolds
of a smooth function `f`, with pairwise disjoint images, Morse index `r j` along `i j` and smooth
fibre metrics `g j` on their normal bundles, and let `Θ j` be Morse–Bott normal forms
`f (Θ j v) = c + ½ Hessₛ (v, v)` near the zero sections. For `ε > 0` each `Θ j` has a
characteristic map
`(D_{ρ j}(ν⁻ j), S_{ρ j}(ν⁻ j)) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` from the disc-sphere pair of the
gauge `ρ j` of the negative disc bundle of size `ε`
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap`).

This file proves that, for all small `ε` such that the band `f⁻¹[c - ε, c + ε]` is compact with all
its critical points on the submanifolds, these characteristic maps together induce isomorphisms

`⨁ j, Hₙ(D_{ρ j}(ν⁻ j), S_{ρ j}(ν⁻ j)) ≅ Hₙ({f ≤ c + ε}, {f ≤ c - ε})` and
`Hⁿ({f ≤ c + ε}, {f ≤ c - ε}) ≅ ⨁ j, Hⁿ(D_{ρ j}(ν⁻ j), S_{ρ j}(ν⁻ j))`

on relative singular homology and cohomology, for every choice of normal forms. Crossing the level
attaches the negative disc bundles of all the submanifolds at once, through the normal forms
(`exists_sublevel_union_iUnion_negativeDiscBundle_deformation_of_normalForm`, in the namespace
`TauCeti.SmoothEmbedding`), and the attaching maps of a finite family of disc bundles induce such
direct-sum isomorphisms
(`TauCeti.isIso_biproductDesc_singularHomologyMap_of_homotopyRel_attach_gaugeDiscBundles`).

For a single submanifold this is
`exists_isIso_singularHomologyMap_negativeDiscCharacteristicMap`, in the namespace
`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`. The identification of the relative
homology across the level with the coproduct of the Thom pairs
(`TauCeti.SmoothEmbedding.nonempty_singularHomology_sublevelPair_iso_sigma_thomPair`) only asserts
that an isomorphism exists. Here the isomorphism is the one induced by the characteristic
maps of the given normal forms, so maps of sublevel pairs which carry normal forms to normal forms,
such as those induced by a diffeomorphism of `M`, can be compared summand by summand.

## Main results

In the namespace `TauCeti.SmoothEmbedding`:

* `exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap`: the
  characteristic maps of the normal forms induce an isomorphism from the direct sum of the
  relative homologies of the disc-sphere pairs onto the relative homology across the level.
* `exists_isIso_biproductLift_singularCohomologyMap_negativeDiscCharacteristicMap`: the same in
  relative cohomology.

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

namespace TauCeti.SmoothEmbedding

section Piece

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' H' P : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)

namespace IsCriticalSubmanifold

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ S] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] in
/-- A map of pairs `φ : (D_ρ(ν⁻), S_ρ(ν⁻)) ⟶ (Z, {f ≤ c - ε})` which is `Θ` on the disc bundle,
followed by the inclusion of `Z ⊆ {f ≤ c + ε}`, is the characteristic map of `Θ`. -/
private theorem negativeDiscCharacteristicMap_eq_comp_ofInclusionMap
    (h : i.IsCriticalSubmanifold f) (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn)
    {r : ℕ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M} {c ε : ℝ}
    (hε : 0 < ε) (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g ε))
    (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g ε,
      f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {Z : Set M} {hXZ : {y | f y ≤ c - ε} ⊆ Z} (hZY : Z ⊆ {y | f y ≤ c + ε}) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    ∀ φ : gaugeDiscSpherePair (h.negativeNormalGauge hn g (Fin r → ℝ) ε) ⟶
        TopPair.ofInclusion (X := TopCat.of M) hXZ,
      (∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g (Fin r → ℝ) ε),
        Subtype.val (TopPair.Hom.fst φ v) = Θ ⟨v.val.proj, v.val.snd⟩) →
      h.negativeDiscCharacteristicMap hn g (Fin r → ℝ) hε hΘc hΘf =
        φ ≫ TopPair.ofInclusionMap hXZ (hXZ.trans hZY) (ContinuousMap.inclusion hZY)
          fun _ hx ↦ by simpa using hx := by
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  intro φ hφ
  have hcomp (x : (gaugeDiscSpherePair (h.negativeNormalGauge hn g (Fin r → ℝ) ε)).fst) :
      Subtype.val (TopPair.Hom.fst (φ ≫ TopPair.ofInclusionMap hXZ (hXZ.trans hZY)
        (ContinuousMap.inclusion hZY) fun _ hx ↦ by simpa using hx) x) =
        Subtype.val (TopPair.Hom.fst φ x) := by
    rw [TopPair.Hom.fst_comp, TopCat.comp_app]
    exact congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply (X := TopCat.of M)
      (Y := TopCat.of M) (hst := hXZ) (hst' := hXZ.trans hZY) (ContinuousMap.inclusion hZY) _ _)
  exact (h.eq_negativeDiscCharacteristicMap hn g _ hε hΘc hΘf _ fun v ↦
    (hcomp v).trans (hφ v)).symm

end IsCriticalSubmanifold

/-- Let `Z` lie between the sublevels `{f ≤ c - ε}` and `{f ≤ c + ε}` and contain the image under a
Morse–Bott normal form `Θ` of the negative disc bundle `D_ε` of a compact Morse–Bott submanifold.
Then the gauge of size `ε` is a fibre gauge, and `Θ` attaches its disc-sphere pair to
`{f ≤ c - ε}` inside `Z`: it is
a closed embedding into `Z` with image `Θ (D_ε)`, which meets `{f ≤ c - ε}` only along the sphere
bundle, and followed by the inclusion of `Z` into `{f ≤ c + ε}` it is the characteristic map of
`Θ`. -/
private theorem IsNondegenerateCriticalSubmanifold.exists_attach_negativeDiscCharacteristicMap
    [T2Space M] [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c ε : ℝ} (hε : 0 < ε)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (r : ℕ)
    (Θ : letI := i.normalSpaceFiberBundle hn hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M ∞)
    (hD : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      h.negativeDiscBundle hn P g.toRiemannianMetric ε ⊆ Θ.source)
    (hΘf : ∀ x ∈ Θ.source, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {Z : Set M} (hXZ : {y | f y ≤ c - ε} ⊆ Z) (hZY : Z ⊆ {y | f y ≤ c + ε})
    (hDZ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      Θ '' h.negativeDiscBundle hn P g.toRiemannianMetric ε ⊆ Z) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    IsFiberGauge (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε) ∧
    ∃ φ : gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε) ⟶
        TopPair.ofInclusion (X := TopCat.of M) hXZ,
      IsClosedEmbedding (TopPair.Hom.fst φ) ∧
      range (TopPair.Hom.fst φ) =
        Subtype.val ⁻¹' (Θ '' h.negativeDiscBundle hn P g.toRiemannianMetric ε) ∧
      (∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε),
        TopPair.Hom.fst φ v ∈ (Subtype.val ⁻¹' {y | f y ≤ c - ε} : Set Z) →
        (v : TotalSpace _ _) ∈
          gaugeSphereBundle (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε)) ∧
      h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε
          (Θ.contMDiffOn.continuousOn.mono hD) (fun x hx ↦ hΘf x (hD hx)) =
        φ ≫ TopPair.ofInclusionMap hXZ (hXZ.trans hZY) (ContinuousMap.inclusion hZY)
          fun _ hx ↦ by simpa using hx := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  have : T2Space S := i.isEmbedding.t2Space
  set D := h.negativeDiscBundle hn P g.toRiemannianMetric ε
  set ρ := h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε
  -- The inclusion `ν` of the negative normal bundle into the normal bundle carries the disc bundle
  -- of `ρ` onto `D`, on which `Θ` is in the normal form.
  set ν := fun v : TotalSpace (Fin r → ℝ)
      (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
    (⟨v.proj, v.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)
  have hν : IsEmbedding ν := isEmbedding_totalSpace_subbundle P _ _
  have hdisc : ν '' gaugeDiscBundle ρ = D :=
    IsCriticalSubmanifold.image_gaugeDiscBundle_negativeNormalGauge hn _ _ hε
  have hmaps : MapsTo ν (gaugeDiscBundle ρ) D := hdisc ▸ mapsTo_image ν _
  let φ : C(gaugeDiscBundle ρ, Z) :=
    ⟨fun v ↦ ⟨Θ (ν v), hDZ (mem_image_of_mem _ (hmaps v.property))⟩,
      ((Θ.contMDiffOn.continuousOn.mono hD).comp_continuous
        (hν.continuous.comp continuous_subtypeVal) fun v ↦ hmaps v.property).subtype_mk _⟩
  -- `Θ ∘ ν` meets the lower sublevel `{f ≤ c - ε}` exactly on the sphere bundle of `ρ`.
  have hφX (v : gaugeDiscBundle ρ) :
      Θ (ν v) ∈ {y | f y ≤ c - ε} ↔ (v : TotalSpace _ _) ∈ gaugeSphereBundle ρ := by
    rw [IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge hn hε (P := P)]
    exact (IsCriticalSubmanifold.mem_negativeSphereBundle_iff_apply_le
      (fun x hx ↦ hΘf x (hD hx)) (hmaps v.property)).symm
  obtain ⟨φP, hφP⟩ : ∃ φP : gaugeDiscSpherePair ρ ⟶ TopPair.ofInclusion (X := TopCat.of M) hXZ,
      ∀ v, TopPair.Hom.fst φP v = φ v :=
    ⟨TopPair.ofInclusionMap (gaugeSphereBundle_subset_gaugeDiscBundle ρ) hXZ φ
      fun v hv ↦ (hφX v).2 hv, TopPair.ofInclusionMap_fst_apply _ _⟩
  have hφPval (v : gaugeDiscBundle ρ) : Subtype.val (TopPair.Hom.fst φP v) = Θ (ν v) :=
    congrArg Subtype.val (hφP v)
  refine ⟨IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn h.toIsCriticalSubmanifold
    g.toRiemannianMetric (by simp) (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε, φP, ?_, ?_,
    fun v hv ↦ (hφX v).1 (mem_of_eq_of_mem (hφPval v).symm hv), ?_⟩
  · -- `φ` is a continuous injection of the compact disc bundle into the Hausdorff space `Z`.
    have : CompactSpace (gaugeDiscBundle ρ) := isCompact_iff_compactSpace.1 <|
      hν.isCompact_iff.2 (hdisc ▸ h.isCompact_negativeDiscBundle hn hfs hdim g ε)
    have hfst : ⇑(TopPair.Hom.fst φP) = φ := funext hφP
    rw [hfst]
    exact φ.continuous.isClosedEmbedding fun v w hvw ↦ Subtype.ext (hν.injective
      (Θ.injOn (hD (hmaps v.property)) (hD (hmaps w.property)) (congrArg Subtype.val hvw)))
  · ext z
    refine ⟨?_, fun ⟨x, hx, hxz⟩ ↦ ?_⟩
    · rintro ⟨v, rfl⟩
      exact (mem_of_eq_of_mem (hφPval v) (mem_image_of_mem _ (hmaps v.property)) :
        Subtype.val (TopPair.Hom.fst φP v) ∈ Θ '' D)
    · obtain ⟨v, hv, rfl⟩ : x ∈ ν '' gaugeDiscBundle ρ := hdisc ▸ hx
      exact ⟨⟨v, hv⟩, Subtype.ext ((hφPval _).trans hxz)⟩
  · exact h.negativeDiscCharacteristicMap_eq_comp_ofInclusionMap hn g.toRiemannianMetric hε _ _
      hZY φP hφPval

end Piece

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- Crossing a level of finitely many compact Morse–Bott submanifolds, the characteristic maps of
any Morse–Bott normal forms induce direct-sum isomorphisms on relative singular homology and
cohomology. -/
private theorem exists_isIso_biproduct_negativeDiscCharacteristicMap [T2Space M] [Finite ι]
    [∀ j, CompactSpace (S j)] (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ} (hd : Pairwise (Disjoint on fun j ↦ range (i j)))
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
        (∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] [HasFiniteBiproducts C]
          (R : C) (n : ℕ),
          IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
            ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (Fin (r j) → ℝ) hε
              ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx)) R n)) ∧
        ∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] (R : C)
          (k : Type*) [Ring k] [Linear k C] (N : C) (n : ℕ),
          IsIso (biproduct.lift fun j ↦ TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
            ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (Fin (r j) → ℝ) hε
              ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx)) n) := by
  let _ (j : ι) : FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    (i j).normalSpaceFiberBundle hn (hdim j)
  have _ (j : ι) : VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    (i j).normalSpaceVectorBundle hn (hdim j)
  let _ (j : ι) : TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
      fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
    subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have (j : ι) : IsManifold (J j) (∞ + 1) (S j) := by simpa using (inferInstance : IsManifold _ ∞ _)
  have hV (j : ι) := (h j).hasLocalContMDiffSubbundleFrames_negativeNormalSpace hn (k := ∞)
    (by simp) (fun s ↦ (hfs (i j s)).of_le (by simp)) (hdim j) (g j) (hr j)
  let _ (j : ι) := (hV j).fiberBundle
  have _ (j : ι) := (hV j).vectorBundle
  obtain ⟨ε₀, hε₀, hmain⟩ :=
    exists_sublevel_union_iUnion_negativeDiscBundle_deformation_of_normalForm hn h hfs hd hdim g Θ
      hΘz hΘi hΘf
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ hcompact hcrit ↦ ?_⟩
  -- `Y` strong deformation retracts onto `Y ∩ W`, `W` being `X` with the `Θ j (D j)` attached.
  set D := fun j ↦ (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε
  set X : Set M := {y | f y ≤ c - ε}
  set W : Set M := X ∪ ⋃ j, Θ j '' D j
  set Y : Set M := {y | f y ≤ c + ε}
  obtain ⟨hD, hdisj, ret, -, ⟨G⟩⟩ := hmain ε ⟨hε, hεε₀⟩ hcompact hcrit
  refine ⟨hD, ?_⟩
  have hXZ : X ⊆ Y ∩ W := fun y hy ↦ ⟨sublevel_mono f (by linarith) hy, Or.inl hy⟩
  have hset : {y : ↥Y | (y : M) ∈ Y ∩ W} = {y : ↥Y | (y : M) ∈ W} :=
    Set.ext fun y ↦ ⟨And.right, fun hy ↦ ⟨y.property, hy⟩⟩
  -- Each characteristic map attaches its disc bundle inside `Y ∩ W`.
  choose hρ φ hφ hrange hφX hchar using fun j ↦
    (h j).exists_attach_negativeDiscCharacteristicMap hn hfs hε (hdim j) (g j) (r j) (Θ j) (hD j)
      (hΘf j) hXZ inter_subset_left fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸
        ⟨(IsCriticalSubmanifold.apply_le_of_mem_negativeDiscBundle (fun x hx ↦ hΘf j x (hD j hx))
          hx).trans (by linarith), Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hx⟩)⟩
  have hX : IsClosed (Subtype.val ⁻¹' X : Set ↥(Y ∩ W)) :=
    (isClosed_le hfs.continuous continuous_const).preimage continuous_subtypeVal
  have hdisj' : Pairwise fun j k ↦
      Disjoint (range (TopPair.Hom.fst (φ j)) \ (Subtype.val ⁻¹' X : Set ↥(Y ∩ W)))
        (range (TopPair.Hom.fst (φ k)) \ Subtype.val ⁻¹' X) := fun j k hjk ↦ by
    simp only [hrange]
    exact ((hdisj hjk).preimage Subtype.val).mono sdiff_subset sdiff_subset
  have hcover : (Subtype.val ⁻¹' X : Set ↥(Y ∩ W)) ∪ ⋃ j, range (TopPair.Hom.fst (φ j)) = univ :=
    eq_univ_of_forall fun z ↦ z.property.2.imp _root_.id fun hz ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨j, (hrange j).symm ▸ hj⟩
  simp only [hchar]
  exact ⟨fun R n ↦ isIso_biproductDesc_singularHomologyMap_of_homotopyRel_attach_gaugeDiscBundles
      hρ hXZ inter_subset_left hφ hX hφX hdisj' hcover ret (hset ▸ G) R n,
    fun R k _ _ N n ↦
      isIso_biproductLift_singularCohomologyMap_of_homotopyRel_attach_gaugeDiscBundles
        hρ hXZ inter_subset_left hφ hX hφX hdisj' hcover ret (hset ▸ G) R k N n⟩

/-- **The characteristic maps of Morse–Bott normal forms carry the relative homology across a
level of finitely many Morse–Bott submanifolds.** Let `i j : S j → M`, for `j` in a finite index
type, be nondegenerate critical submanifolds of a smooth function `f` on a Hausdorff,
finite-dimensional, boundaryless manifold, each modelled on its own space, with `S j` compact,
pairwise disjoint images and Morse index `r j` at every point of `i j`. Let `g j` be a smooth fibre
metric on the normal bundle of `i j`, and give the total space of the negative normal spaces
relative to `g j` the topology of a subspace of the normal bundle, so that they form a vector
bundle `ν⁻ j` of rank `r j`. Let `Θ j` be any smooth partial diffeomorphism from the total space of
the normal bundle of `i j` to `M`, defined on the zero section and sending it to `i j`, which puts
`f` in the Morse–Bott normal form `f (Θ j v) = c + ½ Hessₛ (v, v)` on its source.

Then there is an `ε₀ > 0` with the following property. Let `0 < ε < ε₀` be such that the band
`f⁻¹[c - ε, c + ε]` is compact and all its critical points lie on the submanifolds. Then each
negative disc bundle `D j ε` lies in the source of `Θ j`, and the characteristic maps
`(D_{ρ j}(ν⁻ j), S_{ρ j}(ν⁻ j)) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of the `Θ j`
(`IsCriticalSubmanifold.negativeDiscCharacteristicMap`), from the disc-sphere pairs of the gauges
`ρ j = IsCriticalSubmanifold.negativeNormalGauge` of size `ε`, induce an isomorphism
`⨁ j, Hₙ(D_{ρ j}(ν⁻ j), S_{ρ j}(ν⁻ j)) ≅ Hₙ({f ≤ c + ε}, {f ≤ c - ε})` on relative singular
homology, with coefficients in any abelian category with coproducts, in every degree. -/
theorem exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap
    [T2Space M] [Finite ι]
    [∀ j, CompactSpace (S j)] (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ} (hd : Pairwise (Disjoint on fun j ↦ range (i j)))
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
        ∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] [HasFiniteBiproducts C]
          (R : C) (n : ℕ),
          IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
            ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (Fin (r j) → ℝ) hε
              ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx)) R n) := by
  -- The universe of the unused cohomology coefficient ring is irrelevant; take it to be `0`.
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_isIso_biproduct_negativeDiscCharacteristicMap.{u, v, w, _, _, _,
    _, _, 0} hn h hfs hd hdim g hr Θ hΘz hΘi hΘf
  exact ⟨ε₀, hε₀, fun ε hε hεε₀ hcompact hcrit ↦
    (hmain ε hε hεε₀ hcompact hcrit).imp fun _ ↦ And.left⟩

/-- **The characteristic maps of Morse–Bott normal forms carry the relative cohomology across a
level of finitely many Morse–Bott submanifolds.** Under the hypotheses of
`exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap`, there is an
`ε₀ > 0` such that for `0 < ε < ε₀` with the band `f⁻¹[c - ε, c + ε]` compact and all its critical
points on the submanifolds, each negative disc bundle `D j ε` lies in the source of `Θ j`, and the
characteristic maps of the `Θ j` (`IsCriticalSubmanifold.negativeDiscCharacteristicMap`) induce an
isomorphism `Hⁿ({f ≤ c + ε}, {f ≤ c - ε}) ≅ ⨁ j, Hⁿ(D_{ρ j}(ν⁻ j), S_{ρ j}(ν⁻ j))` on relative
singular cohomology, with arbitrary coefficients, in every degree. -/
theorem exists_isIso_biproductLift_singularCohomologyMap_negativeDiscCharacteristicMap
    [T2Space M] [Finite ι]
    [∀ j, CompactSpace (S j)] (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ} (hd : Pairwise (Disjoint on fun j ↦ range (i j)))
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
          (k : Type*) [Ring k] [Linear k C] (N : C) (n : ℕ),
          IsIso (biproduct.lift fun j ↦ TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
            ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (Fin (r j) → ℝ) hε
              ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx)) n) := by
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_isIso_biproduct_negativeDiscCharacteristicMap hn h hfs hd hdim g
    hr Θ hΘz hΘi hΘf
  exact ⟨ε₀, hε₀, fun ε hε hεε₀ hcompact hcrit ↦
    (hmain ε hε hεε₀ hcompact hcrit).imp fun _ ↦ And.right⟩

end TauCeti.SmoothEmbedding
