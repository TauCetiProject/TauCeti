/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.NegativeBlock
public import TauCeti.Geometry.Manifold.Morse.Bott.NegativeDisc
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.CharacteristicMap
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.VectorBundle.Thom.SegmentHomotopy

/-!
# The characteristic map of a normal form composed with a fibrewise linear map

Let `i : S → M` be a compact Morse–Bott submanifold of a smooth function `f`, with a smooth fibre
metric `g` on its normal bundle `ν`, negative normal bundle `ν⁻` of rank `r` and normal Hessian
`Hessₛ`. Let `Θ` be a map from an open neighbourhood `O` of the zero section of `ν` to `M`,
continuous there, which puts `f` in the Morse–Bott normal form `f (Θ v) = c + ½ Hessₛ (v, v)` on
`O`. For small `ε > 0` crossing the level `c` attaches the negative disc bundle `D_ε` through the
characteristic map `ψ_Θ : (D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of `Θ`
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap`), read on the
disc-sphere pair of the gauge of size `ε` of `ν⁻`.

Let `L` be a fibrewise linear map of `ν`, continuous on the total space, which preserves the normal
Hessian of the negative normal vectors: `Hessₛ (L v, L v) = Hessₛ (v, v)` for `v ∈ ν⁻`. Then
`Θ ∘ L` is again a normal form on small negative disc bundles, with its own characteristic map
`ψ_{Θ ∘ L}`, but `L` need not preserve `ν⁻`. Comparing two normal forms of the same submanifold
leads to this situation, with `L` the linearization along the fibres of their transition, as in
Milnor's comparison of the cells attached by two Morse charts.

This file computes the effect of `L` on homology. Its negative block `A`, the restriction of
`P⁻ ∘ L` to `ν⁻` where `P⁻` is the projection onto `ν⁻` along the positive normal bundle
(`IsNondegenerateCriticalSubmanifold.negativeBlockContinuousLinearEquiv`), is a fibrewise
automorphism of `ν⁻`, and for all small `ε`

`(ψ_{Θ ∘ L})_* = j_* ≫ A_* ≫ j_*⁻¹ ≫ (ψ_Θ)_*`

on relative singular homology, where `j : (D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` is the inclusion of the
disc-sphere pair into the Thom pair (`TauCeti.gaugeDiscSpherePairMap`), an isomorphism on homology,
and `A_*` is the map of Thom pairs of `A` (`TauCeti.thomPairMapOfFiberwise`). So on homology
`Θ ∘ L` attaches `D_ε` as `Θ` does, up to the action of a bundle automorphism of `ν⁻` on its Thom
pair.

The proof deforms `Θ ∘ L` on `D_ε`, keeping `S_ε` below the level `c - ε`, to `Θ ∘ R`
(`IsNondegenerateCriticalSubmanifold.exists_homotopy_comp_negativeComponentRescale`), where the
rescaled negative component `R v` of `L v` is a self-map of `(D_ε, S_ε)`. At each `v ∈ S_ε` it is a
positive multiple of `A v`, so in the Thom pair the fibrewise segment from `A v` to `R v` avoids the
zero section (`TauCeti.thomPair_singularHomologyMap_eq_of_forall_pos_smul`).

## Main results

* `exists_singularHomologyMap_negativeDiscCharacteristicMap_comp_eq`, in the namespace
  `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`: the characteristic maps of `Θ ∘ L`
  and `Θ` differ on homology by the map of Thom pairs of the negative block of `L`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Remark 3.3 and Lemma 3.6.
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Set Topology
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' H' P : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- The rescaled negative component of a map `T` of the normal bundle
(`IsNondegenerateCriticalSubmanifold.negativeComponentRescale`), as a self-map of the disc-sphere
pair of the gauge of size `ε` of the negative normal bundle, for `T` continuous on `D_ε` and not
raising the normal Hessian there. -/
private def negativeDiscRescale (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F'' : Type*) {ε : ℝ} (hε : 0 < ε)
    {T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hT : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContinuousOn T (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
    (hTH : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ v ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
        h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
          h.normalHessian hn v.proj v.snd v.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g.toRiemannianMetric)
    gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric F'' ε) ⟶
      gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric F'' ε) :=
  letI := i.normalSpaceFiberBundle hn hdim
  letI := i.normalSpaceVectorBundle hn hdim
  letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g.toRiemannianMetric)
  let D := h.negativeDiscBundle hn P g.toRiemannianMetric ε
  let R := h.negativeComponentRescale hn g.toRiemannianMetric T
  have hι := isEmbedding_totalSpace_subbundle P F'' (h.negativeNormalSpace hn g.toRiemannianMetric)
  have hD (v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F'' ε)) :
      (⟨v.val.proj, v.val.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈ D :=
    (IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property
  have hRD : MapsTo R D D := h.mapsTo_negativeComponentRescale_negativeDiscBundle hn _ T hTH
  have hRc : ContinuousOn R D := h.continuousOn_negativeComponentRescale hn hfs hdim g hT
    fun v hv ↦ ⟨IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hv,
      hTH v hv⟩
  -- The rescaled vector, as a vector of the negative normal bundle.
  let R' (v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F'' ε)) :
      TotalSpace F'' fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s :=
    ⟨(R ⟨v.val.proj, v.val.snd⟩).proj,
      ⟨(R ⟨v.val.proj, v.val.snd⟩).snd, h.negativeComponentRescale_snd_mem hn _ T _⟩⟩
  TopPair.ofInclusionMap _ _
    ⟨fun v ↦ ⟨R' v, (IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge hn hε).2
        (hRD (hD v))⟩,
      (hι.continuous_iff.2 ((hRc.comp_continuous
        (hι.continuous.comp continuous_subtypeVal) hD).congr fun _ ↦ rfl)).subtype_mk _⟩
    fun _ hv ↦ (IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge hn hε).2
      (h.mapsTo_negativeComponentRescale_negativeSphereBundle hn _ T
        (fun w hw ↦ hTH w (h.negativeSphereBundle_subset_negativeDiscBundle hn P _ ε hw))
        ((IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge hn hε).1 hv))

/-- The value of `negativeDiscRescale` at a vector of the disc bundle of the gauge is the rescaled
negative component of `T` there, read in the normal bundle. -/
private theorem negativeDiscRescale_fst_apply (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F'' : Type*) {ε : ℝ} (hε : 0 < ε)
    {T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hT : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContinuousOn T (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
    (hTH : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ v ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
        h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
          h.normalHessian hn v.proj v.snd v.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F'' ε),
      (⟨(TopPair.Hom.fst (h.negativeDiscRescale hn hfs hdim g F'' hε hT hTH) v).val.proj,
          (TopPair.Hom.fst (h.negativeDiscRescale hn hfs hdim g F'' hε hT hTH) v).val.snd⟩ :
        TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) =
        h.negativeComponentRescale hn g.toRiemannianMetric T ⟨v.val.proj, v.val.snd⟩ :=
  fun v ↦ by
    rw [negativeDiscRescale, TopPair.ofInclusionMap_fst_apply]
    -- `R'` only repackages the rescaled vector `R ⟨v.proj, v.snd⟩` as `⟨proj, ⟨snd, _⟩⟩`, so
    -- reading it back in the normal bundle is the eta rule of `TotalSpace` and `Subtype`.
    rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J ∞ S] in
/-- On the sphere bundle of the gauge of size `ε > 0` of the negative normal bundle,
`-½ Hessₛ (v, v) = ε`. -/
private theorem neg_half_normalHessian_eq_of_mem_gaugeSphereBundle
    (h : i.IsNondegenerateCriticalSubmanifold f)
    {g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn} {F'' : Type*} {ε : ℝ}
    (hε : 0 < ε) {v : TotalSpace F'' fun s ↦ h.negativeNormalSpace hn g s}
    (hv : v ∈ gaugeSphereBundle (h.negativeNormalGauge hn g F'' ε)) :
    -(2⁻¹ * h.normalHessian hn v.proj v.snd v.snd) = ε := by
  rwa [mem_gaugeSphereBundle, IsCriticalSubmanifold.negativeNormalGauge_apply, Real.sqrt_eq_one,
    div_eq_one_iff_eq hε.ne'] at hv

/-- **`Θ ∘ T` attaches the negative disc bundle as `Θ` composed with the rescaling, in homology.**
Let `ψ` be a map of pairs `(D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` from the disc-sphere pair of
the gauge of size `ε` which is `Θ ∘ T` on the disc bundle, and let `H` be a homotopy on the negative
disc bundle `D_ε` from `Θ ∘ T` to `Θ ∘ R`, with `R` the rescaled negative component of `T`, along
which `f (H (t, v)) ≤ c + ½ Hessₛ (v, v)`. Then on relative singular homology `ψ` induces the map
of `negativeDiscRescale` followed by the characteristic map of `Θ`. -/
private theorem singularHomologyMap_eq_negativeDiscRescale_comp
    (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F'' : Type*) {ε : ℝ} (hε : 0 < ε)
    {T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hT : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContinuousOn T (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
    (hTH : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ v ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
        h.normalHessian hn (T v).proj (T v).snd (T v).snd ≤
          h.normalHessian hn v.proj v.snd v.snd)
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    (hΘc : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContinuousOn Θ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
    (hΘf : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
        f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (ψ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g.toRiemannianMetric)
      gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric F'' ε) ⟶
        sublevelPair f (a := c - ε) (b := c + ε) (by linarith))
    (hψ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g.toRiemannianMetric)
      ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F'' ε),
        (TopPair.Hom.fst ψ v).val = Θ (T ⟨v.val.proj, v.val.snd⟩))
    (H : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      C(unitInterval × h.negativeDiscBundle hn P g.toRiemannianMetric ε, M))
    (hH₀ : ∀ v, H (0, v) = Θ (T v))
    (hH₁ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ v, H (1, v) = Θ (h.negativeComponentRescale hn g.toRiemannianMetric T v))
    (hHf : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ t v, f (H (t, v)) ≤ c + 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd)
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g.toRiemannianMetric)
    TopPair.singularHomologyMap ψ R n =
      TopPair.singularHomologyMap (h.negativeDiscRescale hn hfs hdim g F'' hε hT hTH) R n ≫
        TopPair.singularHomologyMap
          (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F'' hε hΘc hΘf) R n := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g.toRiemannianMetric)
  let ρ := h.negativeNormalGauge hn g.toRiemannianMetric F'' ε
  let D := h.negativeDiscBundle hn P g.toRiemannianMetric ε
  let φ := h.negativeDiscRescale hn hfs hdim g F'' hε hT hTH ≫
    h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F'' hε hΘc hΘf
  have hι := isEmbedding_totalSpace_subbundle P F'' (h.negativeNormalSpace hn g.toRiemannianMetric)
  -- The vectors of the gauge disc bundle, as vectors of `D`.
  let ι : C(gaugeDiscBundle ρ, D) :=
    ⟨fun v ↦ ⟨⟨v.val.proj, v.val.snd⟩,
        (IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property⟩,
      (hι.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hHle (t : unitInterval) (v : gaugeDiscBundle ρ) : f (H (t, ι v)) ≤ c + ε := by
    have h₁ : f (H (t, ι v)) ≤ c + 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd :=
      hHf t (ι v)
    have h₂ := h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g.toRiemannianMetric
      v.val.snd.property
    linarith
  -- The homotopy `H`, read on the gauge disc bundle with values in `{f ≤ c + ε}`.
  let F : ContinuousMap.Homotopy (TopPair.Hom.fst ψ).hom (TopPair.Hom.fst φ).hom :=
    { toFun := fun p ↦ ⟨H (p.1, ι p.2), hHle p.1 p.2⟩
      continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
        (ι.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left := fun v ↦ Subtype.ext ((hH₀ (ι v)).trans (hψ v).symm)
      map_one_left := fun v ↦ Subtype.ext ((hH₁ (ι v)).trans
        ((congrArg Θ (h.negativeDiscRescale_fst_apply hn hfs hdim g F'' hε hT hTH v).symm).trans
          (IsCriticalSubmanifold.coe_negativeDiscCharacteristicMap_fst_apply hn _ _ _ hε hΘc hΘf
            _).symm)) }
  -- Along it the sphere bundle stays in `{f ≤ c - ε}`, where `-½ Hessₛ (v, v) = ε`.
  have hhom := (TopPair.ofInclusionHomotopy (hst := gaugeSphereBundle_subset_gaugeDiscBundle ρ)
      (hst' := sublevel_mono f (by linarith : c - ε ≤ c + ε)) F fun t v hv ↦ by
    have hS := h.neg_half_normalHessian_eq_of_mem_gaugeSphereBundle hn hε hv
    have h₁ : f (H (t, ι v)) ≤ c + 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd :=
      hHf t (ι v)
    -- The goal is membership of `F (t, v)` in the sublevel `{x | f x ≤ c - ε}`, an applied
    -- set-builder whose element is the value `⟨H (t, ι v), _⟩` of the structure `F`; `change`
    -- unfolds both, which `Set.mem_ofPred_eq` alone does not, so that `linarith` sees `h₁`.
    change f (H (t, ι v)) ≤ c - ε
    linarith).congr_singularHomologyMap R n
  rw [← TopPair.singularHomologyMap_comp]
  convert hhom using 2 <;> exact TopPair.hom_ext_of_fst _ (TopPair.ofInclusionMap_fst _ _).symm

/-- **On the Thom pair, the rescaling of a fibrewise linear map acts as its negative block.** Let
`L` be a fibrewise linear map of the normal bundle, continuous on the total space, which preserves
the normal Hessian of the negative normal vectors, and let `A` be its negative block. Then the
rescaled negative component of `L` (`negativeDiscRescale`), followed by the inclusion `j` of the
disc-sphere pair of the gauge into the Thom pair of `ν⁻`, induces on homology the map `j` followed
by the map of Thom pairs of `A`: at every vector of the sphere bundle, the rescaled vector is a
positive multiple of the image under `A`. -/
private theorem singularHomologyMap_negativeDiscRescale_comp_gaugeDiscSpherePairMap
    (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g.toRiemannianMetric))
    {ε : ℝ} (hε : 0 < ε)
    {L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn}
    (hLc : Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hTH : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ v ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
        h.normalHessian hn v.proj (L v.proj v.snd) (L v.proj v.snd) ≤
          h.normalHessian hn v.proj v.snd v.snd)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s, v ≠ 0 →
        h.normalHessian hn s (L s v) (L s v) < 0)
    (hρ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      IsFiberGauge (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε))
    {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    TopPair.singularHomologyMap (h.negativeDiscRescale hn hfs hdim g (Fin r → ℝ) hε
        (T := fun v ↦ TotalSpace.mk' P v.proj (L v.proj v.snd)) hLc.continuousOn hTH) R n ≫
        TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n =
      TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n ≫
        TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id S)
          (h.continuous_negativeBlockContinuousLinearEquiv hn (fun s ↦ hfs (i s)) hdim g hLc hL
            (Fin r → ℝ))) R n := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  let A := h.negativeBlockContinuousLinearEquiv hn g.toRiemannianMetric hL
  let Pm := h.negativeNormalProjection hn g.toRiemannianMetric
  let D := gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε)
  rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp]
  refine (thomPair_singularHomologyMap_eq_of_forall_pos_smul
    (b := fun v : D ↦ v.val.proj) (s := fun v : D ↦ A v.val.proj v.val.snd)
    (c := fun v : D ↦ √(h.normalHessian hn v.val.proj v.val.snd v.val.snd /
      h.normalHessian hn v.val.proj (Pm v.val.proj (L v.val.proj v.val.snd))
        (Pm v.val.proj (L v.val.proj v.val.snd)))) (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
    R n).symm
  · rw [TopPair.Hom.fst_comp, TopCat.comp_app]
    exact (congrArg (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id S) _))
      (gaugeDiscSpherePairMap_fst_apply hρ x)).trans
        (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id S) _ _)
  · rw [TopPair.Hom.fst_comp, TopCat.comp_app]
    refine (gaugeDiscSpherePairMap_fst_apply hρ _).trans ?_
    have := h.negativeDiscRescale_fst_apply hn hfs hdim g (Fin r → ℝ) hε hLc.continuousOn hTH x
    rw [negativeComponentRescale_def] at this
    refine injective_totalSpace_subbundle P (Fin r → ℝ) _ (this.trans ?_)
    simp [A, Pm, TotalSpace.mk']
  -- On the sphere bundle `Hessₛ (v, v) = -2ε < 0`, and `P⁻ (L v) = A v` is a nonzero negative
  -- normal vector, so `Hessₛ (P⁻ (L v), P⁻ (L v)) < 0` too.
  · have hS := h.neg_half_normalHessian_eq_of_mem_gaugeSphereBundle hn hε x.property
    have hq : h.normalHessian hn x.val.proj x.val.snd x.val.snd < 0 := by linarith
    have hv0 : x.val.snd ≠ 0 := fun h0 ↦ by simp [h0] at hq
    have hp := h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn g.toRiemannianMetric
      (A x.val.proj x.val.snd).property fun h0 ↦ hv0 ((A x.val.proj).map_eq_zero_iff.1
        (Subtype.ext h0))
    rw [coe_negativeBlockContinuousLinearEquiv_apply] at hp
    exact Real.sqrt_pos.2 (div_pos_of_neg_of_neg hq hp)

/-- **Composing a Morse–Bott normal form with a fibrewise linear map changes its characteristic map
on homology by the negative block.** Let `i` be a compact nondegenerate critical submanifold of a
smooth function `f` on a boundaryless manifold, with a smooth fibre metric `g` on its normal bundle,
whose negative normal spaces have continuous local frames of size `r`, so that they form a vector
bundle `ν⁻` of rank `r`. Let `Θ` be a map from the total space of the normal bundle to `M`,
continuous on an open neighbourhood `O` of the zero section, with `f (Θ x) = c + ½ Hessₛ (x, x)` on
`O`. Let `L` be a fibrewise linear map of the normal bundle, continuous on the total space, with
`Hessₛ (L v, L v) = Hessₛ (v, v)` for the negative normal vectors `v`, and let `A` be its negative
block (`negativeBlockContinuousLinearEquiv`), a fibrewise automorphism of `ν⁻`.

Then there is a `δ > 0` such that `Θ` and `Θ ∘ L` are defined on the negative disc bundle `D_δ`,
with values of `Θ ∘ L` taken on `O`, and for every `0 < ε ≤ δ` the characteristic maps
`(D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of `Θ ∘ L` and of `Θ`
(`IsCriticalSubmanifold.negativeDiscCharacteristicMap`), read on the disc-sphere pair of the gauge
of size `ε` of `ν⁻`, satisfy

`(ψ_{Θ ∘ L})_* = j_* ≫ A_* ≫ j_*⁻¹ ≫ (ψ_Θ)_*`

on relative singular homology, with coefficients in any abelian category with coproducts, in every
degree. Here `j : (D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` is the inclusion into the Thom pair
(`TauCeti.gaugeDiscSpherePairMap`), an isomorphism on homology
(`TauCeti.isIso_singularHomologyMap_gaugeDiscSpherePairMap`), and `A_*` is induced by the map of
Thom pairs of `A` (`TauCeti.thomPairMapOfFiberwise`). The conditions under which these maps are
defined are taken as arguments, and any proofs of them may be supplied: the continuity and
normal-form conditions of the characteristic maps follow from those on `D_δ`, and the gauge is a
fibre gauge (`IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge`). -/
theorem exists_singularHomologyMap_negativeDiscCharacteristicMap_comp_eq [T2Space S]
    [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g.toRiemannianMetric))
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ x ∈ O, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    {L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn}
    (hLc : Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLH : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) = h.normalHessian hn s v v) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ δ > 0, h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O ∧
      (∀ v ∈ h.negativeDiscBundle hn P g.toRiemannianMetric δ,
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj
          (L v.proj v.snd) ∈ O) ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∀ (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘf' : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hΘLc : ContinuousOn
          (fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
            Θ (TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj
              (L v.proj v.snd))) (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘLf : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ (TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) x.proj
            (L x.proj x.snd))) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hρ : IsFiberGauge (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε))
        {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (n : ℕ),
        letI := hV.fiberBundle
        haveI := hV.vectorBundle
        haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ R n
        TopPair.singularHomologyMap
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε hΘLc hΘLf) R n =
          TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n ≫
            TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id S)
              (h.continuous_negativeBlockContinuousLinearEquiv hn (fun s ↦ hfs (i s)) hdim g hLc
                (fun s v hv hv0 ↦ (hLH s v hv).trans_lt
                  (h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn _ hv hv0))
                (Fin r → ℝ))) R n ≫
              inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n) ≫
                TopPair.singularHomologyMap
                  (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε hΘc hΘf')
                  R n := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let T : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) →
      TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn :=
    fun v ↦ TotalSpace.mk' P v.proj (L v.proj v.snd)
  -- `T` fixes the zero section and preserves the normal Hessian of negative normal vectors.
  have hTz (s : S) : (T (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s)).snd = 0 := by
    simp only [T, zeroSection, TotalSpace.mk']
    exact map_zero (L s)
  obtain ⟨δ, hδ, hδW, hH⟩ := h.exists_homotopy_comp_negativeComponentRescale hn hfs hdim g hO hzO
    hΘ hΘf (hO.inter (hO.preimage hLc)) (fun s ↦ ⟨hzO s, by
      rw [mem_preimage]
      convert hzO s using 1
      exact congrArg (TotalSpace.mk s) (hTz s)⟩) hLc.continuousOn hTz
    fun v _ hv ↦ (hLH v.proj v.snd hv).le
  refine ⟨δ, hδ, fun v hv ↦ (hδW hv).1, fun v hv ↦ (hδW hv).2,
    fun ε hε hεδ hΘc hΘf' hΘLc hΘLf hρ C _ _ _ R n ↦ ?_⟩
  obtain ⟨H, hH₀, hH₁, hHf⟩ := hH ε hεδ
  have hTH (v) (hv : v ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε) :
      h.normalHessian hn v.proj (L v.proj v.snd) (L v.proj v.snd) ≤
        h.normalHessian hn v.proj v.snd v.snd :=
    (hLH v.proj v.snd
      (IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hv)).le
  let := hV.fiberBundle
  have := hV.vectorBundle
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ R n
  rw [h.singularHomologyMap_eq_negativeDiscRescale_comp hn hfs hdim g (Fin r → ℝ) hε
      (T := T) hLc.continuousOn hTH hΘc hΘf' _
      (IsCriticalSubmanifold.coe_negativeDiscCharacteristicMap_fst_apply hn _ _ _ hε hΘLc hΘLf)
      H hH₀ hH₁ hHf R n,
    ← Category.assoc, ← Category.assoc,
    ← h.singularHomologyMap_negativeDiscRescale_comp_gaugeDiscSpherePairMap hn hfs hdim g hV hε
      hLc hTH _ hρ R n]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold
