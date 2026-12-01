/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.DiscBundle
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.CharacteristicMap
public import TauCeti.Topology.VectorBundle.Thom.Attachment.Basic

/-!
# The characteristic maps across a level of several Morse–Bott submanifolds

Let `i j : S j → M`, for `j` in a finite index type, be compact nondegenerate critical
submanifolds of a smooth function `f` on a boundaryless manifold, with pairwise disjoint images,
`f = c` along each of them and Morse index `r j` along `i j`. Let `g j` be a smooth fibre metric on
the normal bundle of `i j`, so that the negative normal spaces relative to `g j` form a vector
bundle `ν⁻ j` of rank `r j`, and let `Θ j` be any Morse–Bott normal form of `f` along `i j`: a
smooth partial diffeomorphism from the total space of the normal bundle to `M`, defined on the
zero section and sending it to `i j`, with `f (Θ j v) = c + ½ Hessₛ (v, v)` on its source.

Each `Θ j` has a characteristic map
`(D_ρ(ν⁻ j), S_ρ(ν⁻ j)) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` from the disc-sphere pair of the gauge
`ρ = IsCriticalSubmanifold.negativeNormalGauge` of size `ε`
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap`). This file proves
that for all small `ε` for which the band `f⁻¹[c - ε, c + ε]` is compact with all its critical
points on the submanifolds, these characteristic maps together induce isomorphisms

`⨁ j, Hₙ(D_ρ(ν⁻ j), S_ρ(ν⁻ j)) ≅ Hₙ({f ≤ c + ε}, {f ≤ c - ε})` and
`Hⁿ({f ≤ c + ε}, {f ≤ c - ε}) ≅ ⨁ j, Hⁿ(D_ρ(ν⁻ j), S_ρ(ν⁻ j))`

on relative singular homology and cohomology, with arbitrary coefficients, in every degree
(`exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap` and
`exists_isIso_biproductLift_singularCohomologyMap_negativeDiscCharacteristicMap`, in the namespace
`TauCeti.SmoothEmbedding`). For a single submanifold this is
`exists_isIso_singularHomologyMap_negativeDiscCharacteristicMap`, in the namespace
`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`.

The normal forms are arbitrary. So the relative homology across a critical level carrying several
critical submanifolds, of possibly different dimensions and indices, is identified through an
explicit map with the sum of the homologies of the negative disc-sphere pairs, read through any
choice of normal forms, for instance normal forms transported along a diffeomorphism
(`TauCeti.SmoothEmbedding.comapNormalBundlePartialDiffeomorph`). It rests on the attachment of the
negative disc bundles through arbitrary normal forms
(`exists_sublevel_union_iUnion_negativeDiscBundle_deformation_of_normalForm`, in the namespace
`TauCeti.SmoothEmbedding`) and on the attachment theorem for finitely many disc bundles inside a
strong deformation retract (`TauCeti.exists_isIso_of_homotopyRel_attach_gaugeDiscBundles`).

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

section Piece

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' H' P : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- A Morse–Bott normal form `Θ` of a compact Morse–Bott submanifold, defined on the negative disc
bundle `D_ε`, attaches the disc bundle of the gauge `ρ_ε` of `ν⁻` to `{f ≤ c - ε}` inside
`{f ≤ c + ε}`: read through the inclusion of `ν⁻` into the normal bundle, it embeds the disc bundle
of `ρ_ε` as the closed set `Θ (D_ε)`, which lies in `{f ≤ c + ε}`, and it sends a point into
`{f ≤ c - ε}` exactly when the point lies on the sphere bundle of `ρ_ε`. -/
private theorem attach_negativeNormalGauge [T2Space M] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ}
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (r : ℕ)
    (Θ : letI := i.normalSpaceFiberBundle hn hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M ∞)
    (hΘf : ∀ x ∈ Θ.source, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {ε : ℝ} (hε : 0 < ε)
    (hDΘ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      h.negativeDiscBundle hn P g.toRiemannianMetric ε ⊆ Θ.source) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    let ρ := h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε
    let ι := fun v : TotalSpace (Fin r → ℝ)
        (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
      (⟨v.proj, v.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)
    IsClosedEmbedding ((gaugeDiscBundle ρ).domRestrict (Θ ∘ ι)) ∧
      (Θ ∘ ι) '' gaugeDiscBundle ρ = Θ '' h.negativeDiscBundle hn P g.toRiemannianMetric ε ∧
      Θ '' h.negativeDiscBundle hn P g.toRiemannianMetric ε ⊆ {y | f y ≤ c + ε} ∧
      ∀ v ∈ gaugeDiscBundle ρ, (Θ ∘ ι) v ∈ {y | f y ≤ c - ε} ↔ v ∈ gaugeSphereBundle ρ := by
  intro ρ ι
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  set D := h.negativeDiscBundle hn P g.toRiemannianMetric ε
  -- The inclusion `ι` of the negative normal bundle into the normal bundle carries `D_ρ` onto `D`.
  have hι : IsEmbedding ι := isEmbedding_totalSpace_subbundle P _ _
  have hdisc : ι '' gaugeDiscBundle ρ = D :=
    IsCriticalSubmanifold.image_gaugeDiscBundle_negativeNormalGauge hn _ _ hε
  have hΘD (x) (hx : x ∈ D) : f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd :=
    hΘf x (hDΘ hx)
  -- `Θ ∘ ι` is continuous and injective on the compact set `D_ρ`, so it embeds it as a closed set.
  have : T2Space S := i.isEmbedding.t2Space
  have : CompactSpace (gaugeDiscBundle ρ) := isCompact_iff_compactSpace.1 <|
    hι.isCompact_iff.2 (hdisc ▸ h.isCompact_negativeDiscBundle hn hfs hdim g ε)
  have hmaps : MapsTo ι (gaugeDiscBundle ρ) D := hdisc ▸ mapsTo_image ι _
  refine ⟨Continuous.isClosedEmbedding ((Θ.contMDiffOn.continuousOn.mono hDΘ).comp_continuous
      (hι.continuous.comp continuous_subtypeVal) fun v ↦ hmaps v.property)
      fun v w hvw ↦ Subtype.ext (hι.injective
        (Θ.injOn (hDΘ (hmaps v.property)) (hDΘ (hmaps w.property)) hvw)),
    by rw [image_comp, hdisc], ?_, fun v hv ↦ ?_⟩
  · -- On `D` the normal form gives `f ∘ Θ ≤ c`.
    rintro _ ⟨x, hx, rfl⟩
    exact (IsCriticalSubmanifold.apply_le_of_mem_negativeDiscBundle hΘD hx).trans (by linarith)
  · -- A point of `D_ρ` is carried into `{f ≤ c - ε}` exactly when it lies in `S_ρ`.
    rw [IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge hn hε (P := P)]
    exact (IsCriticalSubmanifold.mem_negativeSphereBundle_iff_apply_le hΘD
      ((IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 hv)).symm

end Piece

section Level

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- Crossing a level of finitely many compact Morse–Bott submanifolds, any Morse–Bott normal forms
attach the disc bundles of their negative normal bundles, through characteristic maps which
together induce isomorphisms on relative singular homology and on relative singular cohomology. -/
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
        (∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
          [HasFiniteBiproducts C] (R : C) (n : ℕ),
          IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
            ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (Fin (r j) → ℝ) hε
              ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx)) R n)) ∧
        ∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C] (R : C)
          (k : Type*) [Ring k] [Linear k C] (N : C) (n : ℕ),
          IsIso (biproduct.lift fun j ↦ TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
            ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (Fin (r j) → ℝ) hε
              ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx)) n) := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  let _ : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
      fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
    fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
  -- The negative normal spaces form vector bundles `ν⁻ j` of rank `r j`.
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have (j : ι) : IsManifold (J j) (∞ + 1) (S j) := by
    simpa using (inferInstance : IsManifold (J j) ∞ (S j))
  have hV (j : ι) := (h j).hasLocalContMDiffSubbundleFrames_negativeNormalSpace hn (k := ∞)
    (by simp) (fun s ↦ (hfs (i j s)).of_le (by simp)) (hdim j) (g j) (hr j)
  let _ (j : ι) := (hV j).fiberBundle
  have (j : ι) := (hV j).vectorBundle
  -- The normal forms attach the negative disc bundles across the level.
  obtain ⟨ε₀, hε₀, hmain⟩ :=
    exists_sublevel_union_iUnion_negativeDiscBundle_deformation_of_normalForm hn h hfs hd hdim g Θ
      hΘz hΘi hΘf
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ hcompact hcrit ↦ ?_⟩
  obtain ⟨hDΘ, hdisj, ret, -, ⟨G⟩⟩ := hmain ε ⟨hε, hεε₀⟩ hcompact hcrit
  have hρ (j : ι) := IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
    (h j).toIsCriticalSubmanifold (g j).toRiemannianMetric (F' := Fin (r j) → ℝ) (by simp)
    (fun s ↦ (hfs (i j s)).of_le (by simp)) (hdim j) hε
  choose hg hgD hDT hgA using fun j ↦
    attach_negativeNormalGauge hn (h j) hfs (hdim j) (g j) (r j) (Θ j) (hΘf j) hε (hDΘ j)
  obtain ⟨ψ, hψ, hhom, hcohom⟩ := exists_isIso_of_homotopyRel_attach_gaugeDiscBundles hρ
    (sublevel_mono f (by linarith : c - ε ≤ c + ε)) (isClosed_le hfs.continuous continuous_const)
    hg hgD hDT hgA (fun j k hjk ↦ (hdisj hjk).mono sdiff_le sdiff_le) ret G
  -- Each `ψ j` is `Θ j` on the disc bundle, so it is the characteristic map of `Θ j`.
  obtain rfl : ψ = fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric
      (Fin (r j) → ℝ) hε ((Θ j).contMDiffOn.continuousOn.mono (hDΘ j))
      fun x hx ↦ hΘf j x (hDΘ j hx) :=
    funext fun j ↦ (h j).eq_negativeDiscCharacteristicMap hn _ _ hε
      ((Θ j).contMDiffOn.continuousOn.mono (hDΘ j)) (fun x hx ↦ hΘf j x (hDΘ j hx)) (ψ j) (hψ j)
  exact ⟨hDΘ, hhom, hcohom⟩

/-- **Any Morse–Bott normal forms attach the negative disc bundles across a level of finitely many
compact Morse–Bott submanifolds, in homology.** Let `i j : S j → M`, for `j` in a finite index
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
`(D_ρ(ν⁻ j), S_ρ(ν⁻ j)) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of the `Θ j`, from the disc-sphere pairs of
the gauges `ρ = IsCriticalSubmanifold.negativeNormalGauge` of size `ε`
(`IsCriticalSubmanifold.negativeDiscCharacteristicMap`), together induce an isomorphism
`⨁ j, Hₙ(D_ρ(ν⁻ j), S_ρ(ν⁻ j)) ≅ Hₙ({f ≤ c + ε}, {f ≤ c - ε})` on relative singular homology, with
coefficients in any abelian category with coproducts, in every degree. -/
theorem exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap [T2Space M]
    [Finite ι] [∀ j, CompactSpace (S j)] (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f)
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
        ∀ {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
          [HasFiniteBiproducts C] (R : C) (n : ℕ),
          IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
            ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (Fin (r j) → ℝ) hε
              ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx)) R n) := by
  -- The universe of the unused cohomology coefficient ring is irrelevant; take it to be `0`.
  obtain ⟨ε₀, hε₀, hmain⟩ :=
    exists_isIso_biproduct_negativeDiscCharacteristicMap.{u, v, w, _, _, _, _, _, 0} hn h hfs hd
      hdim g hr Θ hΘz hΘi hΘf
  exact ⟨ε₀, hε₀, fun ε hε hεε₀ hcompact hcrit ↦
    (hmain ε hε hεε₀ hcompact hcrit).imp fun _ ↦ And.left⟩

/-- **Any Morse–Bott normal forms attach the negative disc bundles across a level of finitely many
compact Morse–Bott submanifolds, in cohomology.** Under the hypotheses of
`exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap`, there is an
`ε₀ > 0` such that for `0 < ε < ε₀` with the band `f⁻¹[c - ε, c + ε]` compact and all its critical
points on the submanifolds, each negative disc bundle `D j ε` lies in the source of `Θ j`, and the
characteristic maps of the `Θ j` (`IsCriticalSubmanifold.negativeDiscCharacteristicMap`) together
induce an isomorphism `Hⁿ({f ≤ c + ε}, {f ≤ c - ε}) ≅ ⨁ j, Hⁿ(D_ρ(ν⁻ j), S_ρ(ν⁻ j))` on relative
singular cohomology, with arbitrary coefficients, in every degree. -/
theorem exists_isIso_biproductLift_singularCohomologyMap_negativeDiscCharacteristicMap [T2Space M]
    [Finite ι] [∀ j, CompactSpace (S j)] (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f)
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
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_isIso_biproduct_negativeDiscCharacteristicMap hn h hfs hd hdim
    g hr Θ hΘz hΘi hΘf
  exact ⟨ε₀, hε₀, fun ε hε hεε₀ hcompact hcrit ↦
    (hmain ε hε hεε₀ hcompact hcrit).imp fun _ ↦ And.right⟩

end Level

end SmoothEmbedding

end TauCeti
