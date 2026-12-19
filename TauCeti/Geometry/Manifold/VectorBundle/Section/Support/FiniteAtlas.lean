/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteAtlas
import TauCeti.Geometry.Manifold.VectorBundle.Section.Complete
import TauCeti.Geometry.Manifold.VectorBundle.Section.Evaluation
import TauCeti.Geometry.Manifold.VectorBundle.Section.FixedLocus

/-!
# The Banach space of `C^k` sections supported in a closed set

Let `V` be a smooth vector bundle over a manifold `M`, which need not be compact, and let `C` be a
closed subset of `M`, typically compact. A finite chart-frame atlas whose compact pieces have
relative interiors covering `C` defines a finite-atlas `C^k` seminorm
(`ContMDiffSection.finiteAtlasSeminorm`). On the `C^k` sections supported in `C`
(`ContMDiffSection.supportedIn`) it is a norm, and every compact chart-frame `C^k` seminorm is
bounded by a multiple of it
(`ContMDiffSection.exists_chartCkSeminorm_le_finiteAtlasSeminorm_of_mem_supportedIn`), since
these sections vanish off `C`. So the finite-atlas norm generates on them the topology induced by
`ContMDiffSection.frameTopology`, of the atlas or of any covering frame system
(`ContMDiffSection.withSeminorms_finiteAtlasSeminorm_supportedIn`,
`ContMDiffSection.topologicalSpace_supportedInFiniteAtlasNormedAddCommGroup_eq_induced`).

This gives the sections supported in `C` the structure of a normed space
(`ContMDiffSection.supportedInFiniteAtlasNormedAddCommGroup`,
`ContMDiffSection.supportedInFiniteAtlasNormedSpace`). It is a Banach space over `ℝ` or `ℂ` when the
model fibre is complete (`ContMDiffSection.completeSpace_supportedInFiniteAtlas`): the sections
supported in `C` are closed in the complete space of all `C^k` sections. Evaluation
`(s, x) ↦ s x` is `C^k` on the product of this Banach space with `M`
(`ContMDiffSection.contMDiff_totalSpace_eval_supportedInFiniteAtlas`).

On a compact manifold all `C^k` sections form a Banach space for a finite-atlas norm
(`ContMDiffSection.finiteAtlasNormedAddCommGroup`). On a noncompact manifold the space of all
`C^k` sections is only a Fréchet space, and the sections supported in a compact set are the Banach
spaces of perturbations to which parametric results for families of sections indexed by Banach
manifolds apply. For instance, a perturbation `X₀ + s` of a vector field `X₀` by a field `s`
supported in a compact set is a jointly `C^k` family indexed by this space.

## Main definitions

* `ContMDiffSection.supportedInFiniteAtlasNormedAddCommGroup` and
  `ContMDiffSection.supportedInFiniteAtlasNormedSpace`: the normed space of `C^k` sections
  supported in a closed set `C`, for a finite chart-frame atlas covering `C`.

## Main results

* `ContMDiffSection.withSeminorms_finiteAtlasSeminorm_supportedIn`,
  `ContMDiffSection.topologicalSpace_supportedInFiniteAtlasNormedAddCommGroup` and
  `ContMDiffSection.topologicalSpace_supportedInFiniteAtlasNormedAddCommGroup_eq_induced`: the norm
  generates the frame topology induced on the sections supported in `C`.
* `ContMDiffSection.completeSpace_supportedInFiniteAtlas`: completeness.
* `ContMDiffSection.contMDiff_totalSpace_eval_supportedInFiniteAtlas`: evaluation is `C^k`.

## References

* R. Abraham and J. Robbin, *Transversal mappings and flows*, W. A. Benjamin, 1967, Chapter II
  (Banach spaces of `C^k` sections and their evaluation maps).
-/

public noncomputable section

open Bundle Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  (k : ℕ) [ContMDiffVectorBundle k F V I] [IsManifold I k M]
  {ι : Type*} [Fintype ι]
  (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  {c : ∀ i, U i} {K : ∀ i, Compacts (extChartAt I (c i)).target}
  {C : Set M} (hC : IsClosed C)
  (hKC : ∀ y ∈ C, ∃ i, ∃ hyU : y ∈ U i,
    ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))

include hC hKC

/-- **The finite-atlas `C^k` norm generates the frame topology on the sections supported in
`C`.** Let the relative interiors of the compact pieces of a finite chart-frame atlas cover the
closed set `C`. For every frame system `(e', U')` whose frame topology is finer than that of the
atlas, for instance the atlas itself or any covering frame system, the topology induced by
`ContMDiffSection.frameTopology e' U' hU'` on the `C^k` sections supported in `C` is generated by
the finite-atlas `C^k` seminorm. -/
theorem withSeminorms_finiteAtlasSeminorm_supportedIn {κ : Type*}
    (e' : κ → Trivialization F (π F V)) [∀ j, MemTrivializationAtlas (e' j)]
    (U' : κ → Opens M) (hU' : ∀ j, (U' j : Set M) ⊆ (e' j).baseSet)
    (hle : frameTopology (I := I) (n := k) e' U' hU' ≤ frameTopology (I := I) (n := k) e U hU) :
    letI : TopologicalSpace (supportedIn I F k V C) :=
      .induced Subtype.val (frameTopology (I := I) (n := k) e' U' hU')
    WithSeminorms fun _ : Unit ↦
      (finiteAtlasSeminorm e U hU c K k le_rfl).comp (supportedIn I F k V C).subtype := by
  -- The finite-atlas seminorm is continuous for the finer frame topology.
  have h₁ : @Continuous _ _ (frameTopology (I := I) (n := k) e U hU) _
      (finiteAtlasSeminorm e U hU c K k le_rfl) :=
    continuous_finiteAtlasSeminorm e U hU c K k le_rfl
  have h₂ : @Continuous _ _ (.induced Subtype.val (frameTopology (I := I) (n := k) e' U' hU')) _
      ((finiteAtlasSeminorm e U hU c K k le_rfl).comp (supportedIn I F k V C).subtype) :=
    @Continuous.comp _ _ _ (.induced Subtype.val (frameTopology (I := I) (n := k) e' U' hU'))
      (frameTopology (I := I) (n := k) e U hU) _ _ _ h₁
      (@Continuous.comp _ _ _ (.induced Subtype.val (frameTopology (I := I) (n := k) e' U' hU'))
        (frameTopology (I := I) (n := k) e' U' hU') (frameTopology (I := I) (n := k) e U hU) _ _
        (continuous_id_of_le hle) continuous_induced_dom)
  let _ := frameTopology (I := I) (n := k) e' U' hU'
  let _ : TopologicalSpace (supportedIn I F k V C) := .induced Subtype.val inferInstance
  have hp : WithSeminorms ((frameSeminormFamily (I := I) (n := k) e' U' hU').comp
      (supportedIn I F k V C).subtype) :=
    LinearMap.withSeminorms_induced
      (withSeminorms_frameSeminormFamily (I := I) (n := k) e' U' hU')
      (supportedIn I F k V C).subtype
  have := hp.isTopologicalAddGroup
  refine hp.congr ?_ (Seminorm.IsBounded.of_real ?_)
  · intro _
    obtain ⟨s, C', -, hbound⟩ := Seminorm.bound_of_continuous hp _ h₂
    exact ⟨s, C', by simpa only [Seminorm.comp_id] using hbound⟩
  · -- Every frame seminorm is dominated on the sections supported in `C`.
    rintro ⟨i, x, ⟨m, hm⟩, L⟩
    obtain ⟨D, -, hD⟩ := exists_chartCkSeminorm_le_finiteAtlasSeminorm_of_mem_supportedIn e U hU hC
      hKC (e' i) (hU' i) x L k le_rfl
    refine ⟨{()}, D, fun s ↦ ?_⟩
    simpa only [LinearMap.id_apply, SeminormFamily.comp_apply, Seminorm.comp_apply,
      frameSeminormFamily_apply, Finset.sup_singleton, Submodule.coe_subtype] using
      ((e' i).chartDerivativeSeminorm_le_chartCkSeminorm (hU' i) x L (Nat.cast_le.mp hm) le_rfl
        (s : Cₛ^k⟮I; F, V⟯)).trans (hD s s.property)

/-- The normed group of `C^k` sections supported in a closed set `C`, with the `C^k` norm of a
finite chart-frame atlas whose compact pieces have relative interiors covering `C`. Its topology is
definitionally the topology induced by `ContMDiffSection.frameTopology e U hU`, and its additive
group is that of the submodule `ContMDiffSection.supportedIn I F k V C`. -/
@[expose, instance_reducible]
def supportedInFiniteAtlasNormedAddCommGroup : NormedAddCommGroup (supportedIn I F k V C) :=
  letI : TopologicalSpace (supportedIn I F k V C) :=
    .induced Subtype.val (frameTopology (I := I) (n := k) e U hU)
  letI : Norm (supportedIn I F k V C) :=
    ⟨fun s ↦ finiteAtlasSeminorm e U hU c K k le_rfl (s : Cₛ^k⟮I; F, V⟯)⟩
  NormedAddCommGroup.ofCoreReplaceTopology
    (𝕜 := 𝕜)
    { norm_nonneg _ := apply_nonneg _ _
      norm_smul a s := map_smul_eq_mul (finiteAtlasSeminorm e U hU c K k le_rfl) a
        (s : Cₛ^k⟮I; F, V⟯)
      norm_triangle s t := map_add_le_add (finiteAtlasSeminorm e U hU c K k le_rfl)
        (s : Cₛ^k⟮I; F, V⟯) t
      norm_eq_zero_iff s := (finiteAtlasSeminorm_eq_zero_iff_of_mem_supportedIn e U hU
        (fun y hy ↦ (hKC y hy).imp fun _ ⟨hyU, hy, hint⟩ ↦ ⟨hyU, hy, interior_subset hint⟩) k
          le_rfl s.property).trans Submodule.coe_eq_zero }
    ((withSeminorms_finiteAtlasSeminorm_supportedIn k e U hU hC hKC e U hU le_rfl
      ).topologicalSpace_eq_iInf.trans ciInf_unique)

/-- The normed space structure on the `C^k` sections supported in a closed set `C`, for a finite
chart-frame atlas covering `C`. -/
@[expose, instance_reducible]
def supportedInFiniteAtlasNormedSpace :
    letI := supportedInFiniteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hC hKC
    NormedSpace 𝕜 (supportedIn I F k V C) :=
  letI := supportedInFiniteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hC hKC
  { norm_smul_le a s :=
      (map_smul_eq_mul (finiteAtlasSeminorm e U hU c K k le_rfl) a (s : Cₛ^k⟮I; F, V⟯)).le }

/-- The norm in `ContMDiffSection.supportedInFiniteAtlasNormedAddCommGroup` is the finite-atlas
`C^k` seminorm. -/
theorem norm_supportedInFiniteAtlas (s : supportedIn I F k V C) :
    letI := supportedInFiniteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hC hKC
    ‖s‖ = finiteAtlasSeminorm e U hU c K k le_rfl (s : Cₛ^k⟮I; F, V⟯) :=
  (rfl)

/-- The topology underlying `ContMDiffSection.supportedInFiniteAtlasNormedAddCommGroup` is induced
by `ContMDiffSection.frameTopology e U hU`. -/
@[simp]
theorem topologicalSpace_supportedInFiniteAtlasNormedAddCommGroup :
    (supportedInFiniteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hC hKC
      ).toUniformSpace.toTopologicalSpace
      = .induced Subtype.val (frameTopology (I := I) (n := k) e U hU) :=
  (rfl)

/-- **The topology of the finite-atlas norm on the sections supported in `C` is induced by the
frame topology** of any covering frame system. -/
theorem topologicalSpace_supportedInFiniteAtlasNormedAddCommGroup_eq_induced
    [LocallyCompactSpace E] {κ : Type*}
    (e' : κ → Trivialization F (π F V)) [∀ j, MemTrivializationAtlas (e' j)]
    (U' : κ → Opens M) (hU' : ∀ j, (U' j : Set M) ⊆ (e' j).baseSet)
    (hcover' : ∀ y : M, ∃ j, y ∈ U' j) :
    (supportedInFiniteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hC hKC
      ).toUniformSpace.toTopologicalSpace
      = .induced Subtype.val (frameTopology (I := I) (n := k) e' U' hU') :=
  ((withSeminorms_finiteAtlasSeminorm_supportedIn k e U hU hC hKC e U hU le_rfl
    ).topologicalSpace_eq_iInf
      (t := .induced Subtype.val (frameTopology (I := I) (n := k) e U hU))).trans
    ((withSeminorms_finiteAtlasSeminorm_supportedIn k e U hU hC hKC e' U' hU'
      (frameTopology_le_of_cover e' U' hU' hcover' e U hU)).topologicalSpace_eq_iInf
        (t := .induced Subtype.val (frameTopology (I := I) (n := k) e' U' hU'))).symm

/-- **Completeness of the sections supported in a closed set.** Over `ℝ` or `ℂ`, on a manifold
modelled on a locally compact space, the `C^k` sections supported in a closed set `C` of a bundle
with complete model fibre form a Banach space for the norm of any finite chart-frame atlas covering
`C`. -/
theorem completeSpace_supportedInFiniteAtlas [IsRCLikeNormedField 𝕜] [LocallyCompactSpace E]
    [CompleteSpace F] :
    letI := supportedInFiniteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hC hKC
    CompleteSpace (supportedIn I F k V C) := by
  let _ := supportedInFiniteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hC hKC
  -- Compare with the frame uniformity of the frame system of all trivializations.
  let e₀ (y : M) := trivializationAt F V y
  let U₀ (y : M) : Opens M := ⟨(e₀ y).baseSet, (e₀ y).open_baseSet⟩
  have hU₀ (y : M) : (U₀ y : Set M) ⊆ (e₀ y).baseSet := subset_rfl
  have hcover₀ (y : M) : ∃ z, y ∈ U₀ z := ⟨y, mem_baseSet_trivializationAt F V y⟩
  let u₀ := frameUniformSpace (I := I) (n := k) e₀ U₀ hU₀
  have hu₀ := isUniformAddGroup_frameUniformSpace (I := I) (n := k) e₀ U₀ hU₀
  have hcomp := completeSpace_frameTopology (I := I) (n := k) e₀ U₀ hU₀ hcover₀
  have hclosed := isClosed_supportedIn (I := I) (n := k) e₀ U₀ hU₀ hcover₀ hC
  -- The norm uniformity is the uniformity induced by the frame uniformity.
  have htop : (PseudoMetricSpace.toUniformSpace :
      UniformSpace (supportedIn I F k V C)).toTopologicalSpace =
        (u₀.comap Subtype.val).toTopologicalSpace := by
    rw [UniformSpace.toTopologicalSpace_comap]
    exact topologicalSpace_supportedInFiniteAtlasNormedAddCommGroup_eq_induced k e U hU hC hKC e₀
      U₀ hU₀ hcover₀
  have hunif : (PseudoMetricSpace.toUniformSpace : UniformSpace (supportedIn I F k V C)) =
      u₀.comap Subtype.val :=
    IsUniformAddGroup.ext inferInstance
      (IsUniformAddGroup.comap (supportedIn I F k V C).subtype) (by rw [htop])
  rw [hunif]
  exact hclosed.completeSpace_coe

/-- **Evaluation is `C^k` on the sections supported in `C`.** Let `V` be a smooth vector bundle
over a boundaryless manifold `M` modelled on a locally compact space over `ℝ` or `ℂ`, and give the
`C^k` sections supported in a closed set `C` the norm of a finite chart-frame atlas covering `C`.
Then the evaluation map `(s, x) ↦ s x`, with values in the total space of `V`, is `C^k` on the
product of this normed space with `M`. -/
theorem contMDiff_totalSpace_eval_supportedInFiniteAtlas [IsRCLikeNormedField 𝕜] [I.Boundaryless]
    [LocallyCompactSpace E] :
    letI := supportedInFiniteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hC hKC
    letI := supportedInFiniteAtlasNormedSpace (𝕜 := 𝕜) k e U hU hC hKC
    ContMDiff (𝓘(𝕜, supportedIn I F k V C).prod I) (I.prod 𝓘(𝕜, F)) k
      (fun p : supportedIn I F k V C × M ↦ TotalSpace.mk' F p.2 ((p.1 : Cₛ^k⟮I; F, V⟯) p.2)) := by
  let _ := supportedInFiniteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hC hKC
  let _ := supportedInFiniteAtlasNormedSpace (𝕜 := 𝕜) k e U hU hC hKC
  refine contMDiff_totalSpace_eval_of_chartCkSeminorm_le k (supportedIn I F k V C).subtype ?_
  intro e' _ U' hU' x L
  obtain ⟨D, -, hD⟩ := exists_chartCkSeminorm_le_finiteAtlasSeminorm_of_mem_supportedIn e U hU hC
    hKC e' hU' x L k le_rfl
  exact ⟨D, fun s ↦ hD s s.property⟩

end ContMDiffSection
