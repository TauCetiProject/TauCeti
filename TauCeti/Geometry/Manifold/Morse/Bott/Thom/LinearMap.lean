/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import TauCeti.Geometry.Manifold.Morse.Bott.NegativeBlock
import TauCeti.Geometry.Manifold.Morse.Bott.NegativeDisc
import TauCeti.Topology.VectorBundle.Thom.SegmentHomotopy

/-!
# A Morse–Bott normal form composed with a fibrewise linear map, across a level

Let `i : S → M` be a compact Morse–Bott submanifold of a smooth function `f`, with a smooth fibre
metric `g` on its normal bundle `ν`, negative normal bundle `ν⁻` of rank `r`, normal Hessian
`Hessₛ` and projection `P⁻` onto `ν⁻` along the positive normal bundle. Let `Θ` be a Morse–Bott
normal form of `f` along `i`, continuous on an open neighbourhood `O` of the zero section with
`f (Θ v) = c + ½ Hessₛ (v, v)` on `O`. For `ε > 0` its characteristic map
`χ : (D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})`
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap`) attaches the
negative disc bundle `D_ε` across the level `c`, read on the disc-sphere pair of the gauge
`√(-½ Hessₛ (v, v) / ε)` of `ν⁻`.

When two normal forms `Θ₀` and `Θ₁` of the same submanifold are compared, as Milnor compares the
cells attached by two Morse charts, the attaching map of `Θ₁` is first deformed to `Θ₀ ∘ L` for a
continuous fibrewise linear map `L` of `ν` which does not raise the normal Hessian on `ν⁻`, such as
the linearization of `Θ₀⁻¹ ∘ Θ₁` along the fibres. This file computes the map that `Θ₀ ∘ L`
induces on homology across the level. Let `A` be a fibrewise continuous linear automorphism of
`ν⁻`, continuous on the total space, with `A v = P⁻ (L v)` on `ν⁻`; the negative block of `L` is
one (`exists_continuousLinearEquiv_negativeBlock`). Unqualified names here are in the namespace
`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`. For all small `ε > 0`, every map of
pairs `ψ : (D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` given by `v ↦ Θ (L v)` induces

`ψ_* = ι_* ≫ A_* ≫ ι_*⁻¹ ≫ χ_*`

on relative singular homology, where `ι : (D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` is the inclusion of the
disc-sphere pair into the Thom pair (`TauCeti.gaugeDiscSpherePairMap`) and `A_*` is the map of
Thom pairs of `A` (`TauCeti.thomPairMapOfFiberwise`)
(`exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap`), and dually in cohomology
(`exists_singularCohomologyMap_eq_comp_negativeDiscCharacteristicMap`). So the effect of `L` on the
homology across the level is the effect of its negative block on the homology of the Thom pair of
`ν⁻`, which the Thom isomorphism computes. In particular no compactness of the band is needed and
`χ` need not be an isomorphism.

The proof composes two deformations. On the manifold, the positive component of `L v` is
contracted and its negative component rescaled to the normal Hessian of `v`
(`exists_homotopy_comp_negativeComponentRescale`), which deforms `ψ` to `χ` precomposed with the
self-map `σ` of `(D_ε, S_ε)` sending `v` to the rescaled negative component
`√(Hessₛ (v, v) / Hessₛ (A v, A v)) • A v` (`negativeComponentRescale`). In the Thom pair
`(ν⁻, ν⁻₀)`, the vectors `A v` and `σ v` are joined by the fibrewise segment between them, which
avoids `0` over `S_ε` since one is a positive multiple of the other
(`TauCeti.thomPairSmulHomotopy`), so `ι ∘ σ` is homotopic to `A ∘ ι`.

## Main results

In the namespace `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`:

* `exists_continuousLinearEquiv_negativeBlock`: `v ↦ P⁻ (L v)` is a fibrewise continuous linear
  automorphism of `ν⁻`, continuous on the total space.
* `exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap`: `Θ ∘ L` induces
  `ι_* ≫ A_* ≫ ι_*⁻¹ ≫ χ_*` on relative singular homology across the level.
* `exists_singularCohomologyMap_eq_comp_negativeDiscCharacteristicMap`: `Θ ∘ L` induces
  `χ^* ≫ (ι^*)⁻¹ ≫ A^* ≫ ι^*` on relative singular cohomology across the level.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Remark 3.3 and Lemma 3.6.
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module Set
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

/-- **The negative block of a fibrewise linear map is a continuous automorphism of the negative
normal bundle.** Let `L` be a fibrewise continuous linear map of the normal bundle of a Morse–Bott
submanifold, continuous on the total space, with `Hessₛ (L v, L v) ≤ Hessₛ (v, v)` on the negative
normal spaces `ν⁻`. Then `v ↦ P⁻ (L v)` is a fibrewise continuous linear automorphism `A` of `ν⁻`
(`IsNondegenerateCriticalSubmanifold.negativeBlockEquiv`), continuous on the total space of `ν⁻`
with the topology of a subspace of the normal bundle. -/
theorem exists_continuousLinearEquiv_negativeBlock (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F' : Type*) (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ A : ∀ s, h.negativeNormalSpace hn g.toRiemannianMetric s ≃L[ℝ]
        h.negativeNormalSpace hn g.toRiemannianMetric s,
      (Continuous fun v : TotalSpace F' (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
        TotalSpace.mk' F' (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s)
          v.proj (A v.proj v.snd)) ∧
      ∀ s v, (A s v : i.isImmersion.NormalSpace s hn) =
        h.negativeNormalProjection hn g.toRiemannianMetric s (L s v) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
  -- `L` keeps the normal Hessian negative on the nonzero vectors of `ν⁻`.
  have hneg (s) (v) (hv : v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s) (hv0 : v ≠ 0) :
      h.normalHessian hn s (L s v) (L s v) < 0 :=
    (hLQ s v hv).trans_lt
      (h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn g.toRiemannianMetric hv hv0)
  have hA (s) (v) : ((h.negativeBlockEquiv hn g.toRiemannianMetric
      (L := (L s : i.isImmersion.NormalSpace s hn →ₗ[ℝ] _)) (hneg s)).toContinuousLinearEquiv v :
        i.isImmersion.NormalSpace s hn) =
      h.negativeNormalProjection hn g.toRiemannianMetric s (L s v) := by
    simp
  refine ⟨fun s ↦ (h.negativeBlockEquiv hn g.toRiemannianMetric
    (L := (L s : i.isImmersion.NormalSpace s hn →ₗ[ℝ] _)) (hneg s)).toContinuousLinearEquiv,
    (isEmbedding_totalSpace_subbundle P F' _).continuous_iff.2 ?_, hA⟩
  -- Read in the normal bundle, the map is `P⁻ ∘ L` on the negative normal vectors.
  refine (((contMDiff_negativeNormalProjection hn h (k := ∞) (by simp)
    (fun s ↦ (hfs (i s)).of_le (by simp)) hdim g).continuous.comp hL).comp
      (isEmbedding_totalSpace_subbundle P F' _).continuous).congr fun v ↦ ?_
  simp only [Function.comp_apply, TotalSpace.mk', hA]

/-- The self-map of the disc-sphere pair of the gauge of size `ε` of the negative normal bundle
which sends `v` to the rescaled negative component of `L v`,
`√(Hessₛ (v, v) / Hessₛ (P⁻ (L v), P⁻ (L v))) • P⁻ (L v)`, for a continuous fibrewise linear map
`L` of the normal bundle which does not raise the normal Hessian on the negative normal spaces. -/
private def negativeRescalePairMap (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F' : Type*) (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v)
    {ε : ℝ} (hε : 0 < ε) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric F' ε) ⟶
      gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric F' ε) :=
  letI := i.normalSpaceFiberBundle hn hdim
  letI := i.normalSpaceVectorBundle hn hdim
  letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  let T := fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
    TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd)
  let R := h.negativeComponentRescale hn g.toRiemannianMetric T
  let D := h.negativeDiscBundle hn P g.toRiemannianMetric ε
  have hTD (v) (hv : v ∈ D) := hLQ v.proj v.snd
    (IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hv)
  have hRc : ContinuousOn R D := h.continuousOn_negativeComponentRescale hn hfs hdim g
    hL.continuousOn fun v hv ↦
      ⟨IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn hv, hTD v hv⟩
  have hD (v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε)) :
      (⟨v.val.proj, v.val.snd⟩ : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) ∈ D :=
    (IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property
  -- The rescaled negative component, as a vector of the negative normal bundle.
  let σ := fun v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε) ↦
    (⟨(R ⟨v.val.proj, v.val.snd⟩).proj, ⟨(R ⟨v.val.proj, v.val.snd⟩).snd,
      h.negativeComponentRescale_snd_mem hn _ T _⟩⟩ :
        TotalSpace F' fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s)
  have hσ : Continuous σ := (isEmbedding_totalSpace_subbundle P F' _).continuous_iff.2
    (hRc.comp_continuous ((isEmbedding_totalSpace_subbundle P F' _).continuous.comp
      continuous_subtypeVal) hD)
  TopPair.ofInclusionMap _ _
    ⟨fun v ↦ ⟨σ v, (IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge hn hε).2
        (h.mapsTo_negativeComponentRescale_negativeDiscBundle hn _ T hTD (hD v))⟩,
      hσ.subtype_mk _⟩
    fun _ hv ↦ (IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge hn hε).2
      (h.mapsTo_negativeComponentRescale_negativeSphereBundle hn _ T
        (fun w hw ↦ hTD w (h.negativeSphereBundle_subset_negativeDiscBundle hn P _ ε hw))
        ((IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge hn hε).1 hv))

/-- The rescaled negative component of `L`, read through `negativeRescalePairMap` as a normal
vector. -/
private theorem negativeRescalePairMap_fst_apply (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F' : Type*) (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v)
    {ε : ℝ} (hε : 0 < ε) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∀ v : gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε),
      (⟨(TopPair.Hom.fst (negativeRescalePairMap hn h hfs hdim g F' L hL hLQ hε) v).val.proj,
          (TopPair.Hom.fst (negativeRescalePairMap hn h hfs hdim g F' L hL hLQ hε) v).val.snd⟩ :
          TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) =
        h.negativeComponentRescale hn g.toRiemannianMetric
          (fun w ↦ TotalSpace.mk' P w.proj (L w.proj w.snd)) ⟨v.val.proj, v.val.snd⟩ :=
  fun _ ↦ by rw [negativeRescalePairMap, TopPair.ofInclusionMap_fst_apply]; rfl

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ S] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] in
/-- A homotopy `H` on the disc bundle of the gauge of size `ε` along which
`f (H (t, v)) ≤ c + ½ Hessₛ (v, v)` is a homotopy of maps of pairs into
`({f ≤ c + ε}, {f ≤ c - ε})`: the normal Hessian is nonpositive on the negative normal spaces and
equals `-2ε` on the sphere bundle. -/
private theorem nonempty_homotopy_of_le_normalHessian (h : i.IsCriticalSubmanifold f)
    (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn) (F' : Type*) {c ε : ℝ}
    (hε : 0 < ε) :
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
    ∀ {φ₀ φ₁ : gaugeDiscSpherePair (h.negativeNormalGauge hn g F' ε) ⟶
        sublevelPair f (a := c - ε) (b := c + ε) (by linarith)}
      (H : C(unitInterval × gaugeDiscBundle (h.negativeNormalGauge hn g F' ε), M)),
      (∀ v, (TopPair.Hom.fst φ₀ v).val = H (0, v)) → (∀ v, (TopPair.Hom.fst φ₁ v).val = H (1, v)) →
      (∀ t v, f (H (t, v)) ≤ c + 2⁻¹ * h.normalHessian hn v.val.proj v.val.snd v.val.snd) →
      Nonempty (TopPair.Homotopy φ₀ φ₁) := by
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g)
  intro φ₀ φ₁ H hH₀ hH₁ hHf
  let ρ := h.negativeNormalGauge hn g F' ε
  -- `H` stays in `{f ≤ c + ε}`, since the normal Hessian is nonpositive on `ν⁻`.
  have hHc (t : unitInterval) (v : gaugeDiscBundle ρ) : f (H (t, v)) ≤ c + ε := (hHf t v).trans (by
    linarith [h.normalHessian_apply_self_nonpos_of_mem_negativeNormalSpace hn g v.val.snd.property])
  let G : C(unitInterval × gaugeDiscBundle ρ, {y | f y ≤ c + ε}) :=
    ⟨fun p ↦ ⟨H p, hHc p.1 p.2⟩, H.continuous.subtype_mk _⟩
  let F : ContinuousMap.Homotopy (G.comp ⟨fun v ↦ (0, v), by fun_prop⟩)
      (G.comp ⟨fun v ↦ (1, v), by fun_prop⟩) :=
    { toContinuousMap := G
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  -- On the sphere bundle `-½ Hessₛ (v, v) = ε`, so `H` stays in `{f ≤ c - ε}`.
  have hF (τ : unitInterval) (x : gaugeDiscBundle ρ) (hx : x.val ∈ gaugeSphereBundle ρ) :
      (F (τ, x) : M) ∈ {y | f y ≤ c - ε} := by
    have hx' := ((IsCriticalSubmanifold.mem_negativeSphereBundle hn).1
      ((IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge (P := P) hn hε).1 hx)).2
    exact (hHf τ x).trans (by linarith)
  -- `φ₀` and `φ₁` are the ends of the homotopy `F`.
  have h₀ : φ₀ = TopPair.ofInclusionMap (X := TopCat.of (TotalSpace F' _)) (Y := TopCat.of M)
      (gaugeSphereBundle_subset_gaugeDiscBundle ρ) (sublevel_mono f (by linarith : c - ε ≤ c + ε))
      (G.comp ⟨fun v ↦ (0, v), by fun_prop⟩) fun x hx ↦ hF 0 x hx := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.ofInclusionMap_fst]
    exact TopCat.ext fun v ↦ Subtype.ext (hH₀ v)
  have h₁ : φ₁ = TopPair.ofInclusionMap (X := TopCat.of (TotalSpace F' _)) (Y := TopCat.of M)
      (gaugeSphereBundle_subset_gaugeDiscBundle ρ) (sublevel_mono f (by linarith : c - ε ≤ c + ε))
      (G.comp ⟨fun v ↦ (1, v), by fun_prop⟩) fun x hx ↦ hF 1 x hx := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.ofInclusionMap_fst]
    exact TopCat.ext fun v ↦ Subtype.ext (hH₁ v)
  rw [h₀, h₁]
  exact ⟨TopPair.ofInclusionHomotopy F hF⟩

/-- **Deforming `Θ ∘ L` to the characteristic map of `Θ` after a self-map of the disc-sphere
pair.** For all small `ε > 0`, every map of pairs `(D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` given
by `v ↦ Θ (L v)` is homotopic to the characteristic map of `Θ` precomposed with
`negativeRescalePairMap`. -/
private theorem exists_homotopy_negativeRescalePairMap [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (F' : Type*) {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ v ∈ O, f (Θ v) = c + 2⁻¹ * h.normalHessian hn v.proj v.snd v.snd)
    (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ δ > 0, ∃ hδ : h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O,
      ∀ ε (hε : 0 < ε) (hεδ : ε ≤ δ),
      ∀ ψ : gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric F' ε) ⟶
          sublevelPair f (a := c - ε) (b := c + ε) (by linarith),
        (∀ v, (TopPair.Hom.fst ψ v).val = Θ ⟨v.val.proj, L v.val.proj v.val.snd⟩) →
        Nonempty (TopPair.Homotopy ψ (negativeRescalePairMap hn h hfs hdim g F' L hL hLQ hε ≫
          h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F' hε
            (hΘ.mono ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ))
            fun x hx ↦ hΘf x ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ hx))) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  obtain ⟨δ₁, hδ₁, -, hH⟩ := h.exists_homotopy_comp_negativeComponentRescale hn hfs hdim g hO hzO
    hΘ hΘf (T := fun w ↦ TotalSpace.mk' P w.proj (L w.proj w.snd)) isOpen_univ
    (fun _ ↦ mem_univ _) hL.continuousOn (fun s ↦ (L s).map_zero) fun v _ hv ↦ hLQ v.proj v.snd hv
  obtain ⟨δ₂, hδ₂, hδ₂O⟩ := h.exists_pos_negativeDiscBundle_subset hn hfs hdim g hO hzO
  have hδ := (h.negativeDiscBundle_mono hn P g.toRiemannianMetric (min_le_right δ₁ δ₂)).trans hδ₂O
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, hδ, fun ε hε hεδ ψ hψ ↦ ?_⟩
  obtain ⟨H, hH₀, hH₁, hHf⟩ := hH ε (hεδ.trans (min_le_left _ _))
  -- The disc bundle of the gauge, read as the negative disc bundle of normal vectors.
  let e : C(gaugeDiscBundle (h.negativeNormalGauge hn g.toRiemannianMetric F' ε),
      h.negativeDiscBundle hn P g.toRiemannianMetric ε) :=
    ⟨fun v ↦ ⟨⟨v.val.proj, v.val.snd⟩,
      (IsCriticalSubmanifold.mem_gaugeDiscBundle_negativeNormalGauge hn hε).1 v.property⟩,
      ((isEmbedding_totalSpace_subbundle P F' _).continuous.comp
        continuous_subtypeVal).subtype_mk _⟩
  refine nonempty_homotopy_of_le_normalHessian hn h.toIsCriticalSubmanifold
    g.toRiemannianMetric F' hε (H.comp (.prodMap (.id _) e)) (fun v ↦ (hψ v).trans (hH₀ (e v)).symm)
    (fun v ↦ ?_) fun t v ↦ hHf t (e v)
  rw [TopPair.Hom.fst_comp, TopCat.comp_app]
  exact ((h.coe_negativeDiscCharacteristicMap_fst_apply hn g.toRiemannianMetric F' hε _ _ _).trans
    (congrArg Θ (negativeRescalePairMap_fst_apply hn h hfs hdim g F' L hL hLQ hε v))).trans
      (hH₁ (e v)).symm

/-- **`negativeRescalePairMap` read in the Thom pair.** In the Thom pair `(ν⁻, ν⁻₀)`, the self-map
`negativeRescalePairMap` followed by the inclusion `ι` of the disc-sphere pair is homotopic to `ι`
followed by the map of Thom pairs of a fibrewise automorphism `A` of `ν⁻` with `A v = P⁻ (L v)`:
the two values at `v` are `√(Hessₛ (v, v) / Hessₛ (A v, A v)) • A v` and `A v`, positive
multiples of each other on the sphere bundle. -/
private def negativeRescaleThomPairHomotopy (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g.toRiemannianMetric))
    (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v)
    {A : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, h.negativeNormalSpace hn g.toRiemannianMetric s ≃L[ℝ]
        h.negativeNormalSpace hn g.toRiemannianMetric s}
    (hA : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      Continuous fun v : TotalSpace (Fin r → ℝ)
          (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s)
          v.proj (A v.proj v.snd))
    (hAL : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s v, (A s v : i.isImmersion.NormalSpace s hn) =
      h.negativeNormalProjection hn g.toRiemannianMetric s (L s v))
    {ε : ℝ} (hε : 0 < ε) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    TopPair.Homotopy
      (gaugeDiscSpherePairMap (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
          h.toIsCriticalSubmanifold g.toRiemannianMetric (F' := Fin r → ℝ) (by simp)
          (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε) ≫
        thomPairMapOfFiberwise (g := ContinuousMap.id S) hA)
      (negativeRescalePairMap hn h hfs hdim g (Fin r → ℝ) L hL hLQ hε ≫
        gaugeDiscSpherePairMap (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
          h.toIsCriticalSubmanifold g.toRiemannianMetric (F' := Fin r → ℝ) (by simp)
          (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε)) :=
  letI := i.normalSpaceFiberBundle hn hdim
  letI := i.normalSpaceVectorBundle hn hdim
  letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  letI := hV.fiberBundle
  haveI := hV.vectorBundle
  thomPairSmulHomotopy (b := fun x : gaugeDiscBundle
      (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε) ↦ x.val.proj)
    (s := fun x ↦ A x.val.proj x.val.snd)
    (c := fun x ↦ √(h.normalHessian hn x.val.proj x.val.snd x.val.snd /
      h.normalHessian hn x.val.proj
        (h.negativeNormalProjection hn g.toRiemannianMetric x.val.proj (L x.val.proj x.val.snd))
        (h.negativeNormalProjection hn g.toRiemannianMetric x.val.proj (L x.val.proj x.val.snd))))
    (fun x ↦ by
      rw [TopPair.Hom.fst_comp, TopCat.comp_app]
      exact (congrArg (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id S) hA))
        (gaugeDiscSpherePairMap_fst_apply _ x)).trans
          (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id S) hA _))
    (fun x ↦ by
      rw [TopPair.Hom.fst_comp, TopCat.comp_app]
      refine (gaugeDiscSpherePairMap_fst_apply _ _).trans
        (injective_totalSpace_subbundle P (Fin r → ℝ) _ ?_)
      refine (negativeRescalePairMap_fst_apply hn h hfs hdim g _ L hL hLQ hε x).trans ?_
      rw [negativeComponentRescale_def]
      simp [hAL])
    (fun x ↦ by
      -- On the sphere bundle `Hessₛ (w, w) = -2ε < 0`, so `w ≠ 0`, and then `A w ≠ 0`.
      set w := ((gaugeDiscSpherePair
        (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε)).map x).val
      have hw : -(2⁻¹ * h.normalHessian hn w.proj w.snd w.snd) = ε :=
        ((IsCriticalSubmanifold.mem_negativeSphereBundle hn).1
          ((IsCriticalSubmanifold.mem_gaugeSphereBundle_negativeNormalGauge (P := P) hn hε).1
            x.property)).2
      have hw0 : h.normalHessian hn w.proj w.snd w.snd < 0 := by linarith
      have hA0 : (A w.proj w.snd : i.isImmersion.NormalSpace w.proj hn) ≠ 0 := by
        refine (Submodule.coe_eq_zero.not).2 ((A w.proj).map_ne_zero_iff.2 fun h0 ↦ ?_)
        simp [h0] at hw0
      refine Real.sqrt_pos.2 (div_pos_of_neg_of_neg hw0 ?_)
      rw [← hAL]
      exact h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn g.toRiemannianMetric
        (A w.proj w.snd).property hA0)

/-- **A normal form composed with a fibrewise linear map, on homology across a Morse–Bott
level.** Let `i : S → M` be a nondegenerate critical submanifold of a smooth function `f` on a
finite-dimensional boundaryless manifold, with `S` compact and Hausdorff, and let `g` be a smooth
fibre metric on its normal bundle. Suppose that the negative normal spaces have continuous local
frames of size `r`, so that, with the topology of a subspace of the normal bundle, they form a
vector bundle `ν⁻` of rank `r`. Let `Θ` be continuous on an open neighbourhood `O` of the zero
section, with `f (Θ v) = c + ½ Hessₛ (v, v)` on `O`. Let `L` be a fibrewise continuous linear map
of the normal bundle, continuous on the total space, with `Hessₛ (L v, L v) ≤ Hessₛ (v, v)` on
`ν⁻`, and let `A` be a fibrewise continuous linear automorphism of `ν⁻`, continuous on the total
space, with `A v = P⁻ (L v)` for `v ∈ ν⁻`, where `P⁻` projects onto `ν⁻` along the positive normal
bundle.

Then there is a `δ > 0`, with the negative disc bundle `D_δ` inside `O`, such that for
`0 < ε ≤ δ` every map of pairs `ψ : (D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` from the disc-sphere
pair of the gauge of size `ε` given by `v ↦ Θ (L v)` induces on relative singular homology, with
coefficients in any abelian category with coproducts, in every degree,

`ψ_* = ι_* ≫ A_* ≫ ι_*⁻¹ ≫ χ_*`,

where `ι : (D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` is the inclusion into the Thom pair, `A_*` is induced by the
map of Thom pairs of `A`, and `χ` is the characteristic map of `Θ`
(`IsCriticalSubmanifold.negativeDiscCharacteristicMap`). The negative block of `L` is such an `A`
(`exists_continuousLinearEquiv_negativeBlock`). -/
theorem exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap
    [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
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
    (hΘf : ∀ v ∈ O, f (Θ v) = c + 2⁻¹ * h.normalHessian hn v.proj v.snd v.snd)
    (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v)
    {A : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, h.negativeNormalSpace hn g.toRiemannianMetric s ≃L[ℝ]
        h.negativeNormalSpace hn g.toRiemannianMetric s}
    (hA : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      Continuous fun v : TotalSpace (Fin r → ℝ)
          (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s)
          v.proj (A v.proj v.snd))
    (hAL : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s v, (A s v : i.isImmersion.NormalSpace s hn) =
        h.negativeNormalProjection hn g.toRiemannianMetric s (L s v)) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    ∃ δ > 0, ∃ hδ : h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O,
      ∀ ε (hε : 0 < ε) (hεδ : ε ≤ δ),
      ∀ ψ : gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε) ⟶
          sublevelPair f (a := c - ε) (b := c + ε) (by linarith),
        (∀ v, (TopPair.Hom.fst ψ v).val = Θ ⟨v.val.proj, L v.val.proj v.val.snd⟩) →
        ∀ {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (k : ℕ),
          haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap
            (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                h.toIsCriticalSubmanifold g.toRiemannianMetric (F' := Fin r → ℝ) (by simp)
                (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε) R k
          TopPair.singularHomologyMap ψ R k =
            TopPair.singularHomologyMap (gaugeDiscSpherePairMap
              (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                h.toIsCriticalSubmanifold g.toRiemannianMetric (F' := Fin r → ℝ) (by simp)
                (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε)) R k ≫
              TopPair.singularHomologyMap
                (thomPairMapOfFiberwise (g := ContinuousMap.id S) hA) R k ≫
              inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap
                (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                h.toIsCriticalSubmanifold g.toRiemannianMetric (F' := Fin r → ℝ) (by simp)
                (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε)) R k) ≫
              TopPair.singularHomologyMap
                (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε
              (hΘ.mono ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ))
              fun x hx ↦ hΘf x ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ hx)) R k := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  obtain ⟨δ, hδ, hδO, hmain⟩ :=
    exists_homotopy_negativeRescalePairMap hn h hfs hdim g (Fin r → ℝ) hO hzO hΘ hΘf L hL hLQ
  refine ⟨δ, hδ, hδO, fun ε hε hεδ ψ hψ C _ _ _ R k ↦ ?_⟩
  obtain ⟨G⟩ := hmain ε hε hεδ ψ hψ
  -- `ψ` is homotopic to `σ ≫ χ`, and in the Thom pair `σ` acts as `A`.
  have hσ := (negativeRescaleThomPairHomotopy hn h hfs hdim g hV L hL hLQ hA hAL
    hε).congr_singularHomologyMap R k
  rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at hσ
  rw [G.congr_singularHomologyMap R k, TopPair.singularHomologyMap_comp, reassoc_of% hσ,
    IsIso.hom_inv_id_assoc]

/-- **A normal form composed with a fibrewise linear map, on cohomology across a Morse–Bott
level.** Under the hypotheses of
`exists_singularHomologyMap_eq_comp_negativeDiscCharacteristicMap`, there is a `δ > 0`, with the
negative disc bundle `D_δ` inside `O`, such that for `0 < ε ≤ δ` every map of pairs
`ψ : (D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` given by `v ↦ Θ (L v)` induces on relative singular
cohomology, with arbitrary coefficients, in every degree,

`ψ^* = χ^* ≫ (ι^*)⁻¹ ≫ A^* ≫ ι^*`,

where `ι : (D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` is the inclusion into the Thom pair, `A^*` is induced by the map
of Thom pairs of `A`, and `χ` is the characteristic map of `Θ`. -/
theorem exists_singularCohomologyMap_eq_comp_negativeDiscCharacteristicMap
    [T2Space S] [CompactSpace S]
    (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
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
    (hΘf : ∀ v ∈ O, f (Θ v) = c + 2⁻¹ * h.normalHessian hn v.proj v.snd v.snd)
    (L : ∀ s, i.isImmersion.NormalSpace s hn →L[ℝ] i.isImmersion.NormalSpace s hn)
    (hL : letI := i.normalSpaceFiberBundle hn hdim
      Continuous fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
        TotalSpace.mk' P (E := fun s ↦ i.isImmersion.NormalSpace s hn) v.proj (L v.proj v.snd))
    (hLQ : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, ∀ v ∈ h.negativeNormalSpace hn g.toRiemannianMetric s,
        h.normalHessian hn s (L s v) (L s v) ≤ h.normalHessian hn s v v)
    {A : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s, h.negativeNormalSpace hn g.toRiemannianMetric s ≃L[ℝ]
        h.negativeNormalSpace hn g.toRiemannianMetric s}
    (hA : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      Continuous fun v : TotalSpace (Fin r → ℝ)
          (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
        TotalSpace.mk' (Fin r → ℝ) (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s)
          v.proj (A v.proj v.snd))
    (hAL : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s v, (A s v : i.isImmersion.NormalSpace s hn) =
        h.negativeNormalProjection hn g.toRiemannianMetric s (L s v)) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    ∃ δ > 0, ∃ hδ : h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O,
      ∀ ε (hε : 0 < ε) (hεδ : ε ≤ δ),
      ∀ ψ : gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε) ⟶
          sublevelPair f (a := c - ε) (b := c + ε) (by linarith),
        (∀ v, (TopPair.Hom.fst ψ v).val = Θ ⟨v.val.proj, L v.val.proj v.val.snd⟩) →
        ∀ {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*)
          [Ring K] [Linear K C] (N : C) (k : ℕ),
          haveI := isIso_singularCohomologyMap_gaugeDiscSpherePairMap
            (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                h.toIsCriticalSubmanifold g.toRiemannianMetric (F' := Fin r → ℝ) (by simp)
                (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε) R K N k
          TopPair.singularCohomologyMap (R := R) (k := K) (M := N) ψ k =
            TopPair.singularCohomologyMap
                (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε
              (hΘ.mono ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ))
              fun x hx ↦ hΘf x ((h.negativeDiscBundle_mono hn P _ hεδ).trans hδ hx)) k ≫
              inv (TopPair.singularCohomologyMap (R := R) (k := K) (M := N) (gaugeDiscSpherePairMap
                (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                h.toIsCriticalSubmanifold g.toRiemannianMetric (F' := Fin r → ℝ) (by simp)
                (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε)) k) ≫
              TopPair.singularCohomologyMap
                (thomPairMapOfFiberwise (g := ContinuousMap.id S) hA) k ≫
              TopPair.singularCohomologyMap (gaugeDiscSpherePairMap
                (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                h.toIsCriticalSubmanifold g.toRiemannianMetric (F' := Fin r → ℝ) (by simp)
                (fun s ↦ (hfs (i s)).of_le (by simp)) hdim hε)) k := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  obtain ⟨δ, hδ, hδO, hmain⟩ :=
    exists_homotopy_negativeRescalePairMap hn h hfs hdim g (Fin r → ℝ) hO hzO hΘ hΘf L hL hLQ
  refine ⟨δ, hδ, hδO, fun ε hε hεδ ψ hψ C _ _ _ R K _ _ N k ↦ ?_⟩
  obtain ⟨G⟩ := hmain ε hε hεδ ψ hψ
  -- `ψ` is homotopic to `σ ≫ χ`, and in the Thom pair `σ` acts as `A`.
  have hσ := (negativeRescaleThomPairHomotopy hn h hfs hdim g hV L hL hLQ hA hAL
    hε).congr_singularCohomologyMap R K N k
  rw [TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp] at hσ
  rw [G.congr_singularCohomologyMap R K N k, TopPair.singularCohomologyMap_comp, hσ,
    IsIso.inv_hom_id_assoc]

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold
