/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Metrizable.Uniformity
public import TauCeti.NumberTheory.Padics.Distribution.Convolution

/-!
# The projective-limit topology on locally analytic distributions

A locally analytic distribution `μ` on `ℤ_p` restricts to a continuous linear functional
`stage h μ` on every analytic stage `LA_h(K)`, and these restrictions determine `μ`. The space
`TauCeti.LocallyAnalyticDistribution p K` therefore carries the projective-limit topology of the
Banach duals of the stages: the coarsest topology making every restriction
`stage h : D(ℤ_p, K) → LA_h(K)'` continuous, `LA_h(K)'` having its operator norm. This file puts
this topology, and the corresponding uniform structure, on the distributions. The construction of
the topology and uniform structure as infima of induced ones, together with the proofs of the
group, scalar-action and uniform-embedding facts about them, follows `ContDiffMapSupportedIn` in
`Mathlib.Analysis.Distribution.ContDiffMapSupportedIn`.

Equivalently, the topology is given by the family of stage seminorms
`stageSeminorm h μ = ‖stage h μ‖` (`withSeminorms_stageSeminorm`): a net of distributions
converges exactly when it converges in every stage seminorm (`tendsto_iff_stageSeminorm`). The
family is countable, so the uniformity is countably generated and the space is metrizable. Since
distributions are exactly the compatible families of functionals on the stages, the restrictions
embed `D(ℤ_p, K)` as a closed subspace of the product of the complete stage duals, so the space
is complete. Altogether `D(ℤ_p, K)` is a complete metrizable space whose topology is given by a
countable family of seminorms, that is, a Fréchet space in the nonarchimedean sense. These are not
instances of Mathlib's real `LocallyConvexSpace`; the seminorm description is recorded by
`WithSeminorms` and `PolynormableSpace`, which make sense over any normed field.

The transpose `dualMap T T' hT` of an operator on locally analytic functions sending each stage
continuously into a stage is continuous for this topology (`continuous_dualMap`). Convolution of
distributions is jointly continuous: on each stage, `μ * ν` is `stage h μ` composed with the right
convolution operator of `stage h ν`, whose operator norm is at most `‖stage h ν‖`. So the
distributions form a topological ring.

## Main definitions

* `TauCeti.LocallyAnalyticDistribution.topologicalSpace`,
  `TauCeti.LocallyAnalyticDistribution.uniformSpace`: the projective-limit topology and uniform
  structure, induced by all restrictions `stage h`.

## Main results

* `TauCeti.LocallyAnalyticDistribution.isUniformEmbedding_pi_stage`: the restrictions to all stages
  together form a uniform embedding into the product of the stage duals.
* `TauCeti.LocallyAnalyticDistribution.withSeminorms_stageSeminorm`: the topology is given by the
  stage seminorms.
* `TauCeti.LocallyAnalyticDistribution.tendsto_iff`,
  `TauCeti.LocallyAnalyticDistribution.continuous_iff`,
  `TauCeti.LocallyAnalyticDistribution.uniformContinuous_iff`: convergence, continuity and uniform
  continuity are tested on each stage.
* `TauCeti.LocallyAnalyticDistribution.tendsto_iff_stageSeminorm`: convergence is convergence in
  every stage seminorm.
* `TauCeti.LocallyAnalyticDistribution.range_pi_stage`: the image of the restrictions consists of
  the compatible families of stage functionals, a closed set.
* Instances: `IsUniformAddGroup`, `ContinuousSMul K`, `PolynormableSpace K`, `T2Space`, a
  countably generated uniformity (hence `MetrizableSpace`), `CompleteSpace`, and
  `IsTopologicalRing` for convolution.
* `TauCeti.LocallyAnalyticDistribution.continuous_dualMap`: transposes of stagewise continuous
  operators are continuous.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.4 and §II.2.
* P. Schneider and J. Teitelbaum, *p-adic Fourier theory*, Documenta Math. 6 (2001), 447–481.
-/

public section

namespace TauCeti

namespace LocallyAnalyticDistribution

open AnalyticStage LocallyAnalytic Filter Topology UniformSpace
open scoped Uniformity

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

/-- The projective-limit topology on locally analytic distributions: the coarsest topology making
every restriction to an analytic stage continuous, the stage duals carrying their operator
norms. -/
noncomputable instance topologicalSpace : TopologicalSpace (LocallyAnalyticDistribution p K) :=
  ⨅ h : ℕ, TopologicalSpace.induced (stage h) inferInstance

/-- The uniform structure of the projective-limit topology on locally analytic distributions,
induced by all restrictions to analytic stages. -/
noncomputable instance uniformSpace : UniformSpace (LocallyAnalyticDistribution p K) :=
  .replaceTopology (⨅ h : ℕ, UniformSpace.comap (stage h) inferInstance)
    toTopologicalSpace_iInf.symm

/-- The uniform structure on distributions is the infimum of those induced by the stages. -/
theorem uniformSpace_eq_iInf : (uniformSpace : UniformSpace (LocallyAnalyticDistribution p K)) =
    ⨅ h : ℕ, UniformSpace.comap (stage h) inferInstance :=
  UniformSpace.replaceTopology_eq _ toTopologicalSpace_iInf.symm

instance : IsTopologicalAddGroup (LocallyAnalyticDistribution p K) :=
  isTopologicalAddGroup_iInf fun _ ↦ isTopologicalAddGroup_induced _

instance : IsUniformAddGroup (LocallyAnalyticDistribution p K) := by
  rw [uniformSpace_eq_iInf]
  exact isUniformAddGroup_iInf fun _ ↦ IsUniformAddGroup.comap _

instance : ContinuousSMul K (LocallyAnalyticDistribution p K) :=
  continuousSMul_iInf fun h ↦ continuousSMul_induced (stage h)

/-- The restriction to the stage of level `h` is continuous. -/
@[fun_prop]
theorem continuous_stage (h : ℕ) :
    Continuous (stage (p := p) (K := K) h) :=
  continuous_iInf_dom continuous_induced_dom

/-- **The universal property of the projective-limit topology.** A map into the distributions is
continuous exactly when each of its restrictions to the stages is continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → LocallyAnalyticDistribution p K} :
    Continuous f ↔ ∀ h, Continuous fun x ↦ stage h (f x) := by
  simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]

/-- A map into the distributions is uniformly continuous exactly when each of its restrictions to
the stages is uniformly continuous. -/
theorem uniformContinuous_iff {X : Type*} [UniformSpace X]
    {f : X → LocallyAnalyticDistribution p K} :
    UniformContinuous f ↔ ∀ h, UniformContinuous fun x ↦ stage h (f x) := by
  rw [uniformSpace_eq_iInf, uniformContinuous_iInf_rng]
  exact forall_congr' fun h ↦ tendsto_comap_iff

/-- The restriction to the stage of level `h` is uniformly continuous. -/
theorem uniformContinuous_stage (h : ℕ) :
    UniformContinuous (stage (p := p) (K := K) h) :=
  uniformContinuous_iff.mp uniformContinuous_id h

/-- Convergence of distributions is convergence of the restrictions to every stage. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → LocallyAnalyticDistribution p K}
    {μ : LocallyAnalyticDistribution p K} :
    Tendsto f l (𝓝 μ) ↔ ∀ h, Tendsto (fun i ↦ stage h (f i)) l (𝓝 (stage h μ)) := by
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff, Function.comp_def]

/-- **The topology of distributions is given by the stage seminorms.** -/
theorem withSeminorms_stageSeminorm :
    WithSeminorms (stageSeminorm : SeminormFamily K (LocallyAnalyticDistribution p K) ℕ) := by
  let q : SeminormFamily K (LocallyAnalyticDistribution p K) ((_ : ℕ) × Unit) :=
    SeminormFamily.sigma fun h _ ↦
      (normSeminorm K (AnalyticStage p h K →L[K] K)).comp (stage h)
  have : WithSeminorms q :=
    withSeminorms_iInf fun h ↦ LinearMap.withSeminorms_induced (norm_withSeminorms _ _) _
  convert this.congr_equiv (Equiv.sigmaUnique _ _).symm using 1
  ext h μ
  -- Unfolding `SeminormFamily.sigma`, `Seminorm.comp` and `normSeminorm`, the `h`-th seminorm of
  -- `q` sends `μ` to `‖stage h μ‖`, which is the right side of `stageSeminorm_apply`.
  exact stageSeminorm_apply h μ

instance : PolynormableSpace K (LocallyAnalyticDistribution p K) :=
  withSeminorms_stageSeminorm.toPolynormableSpace

/-- Each stage seminorm is continuous. -/
@[fun_prop]
theorem continuous_stageSeminorm (h : ℕ) :
    Continuous (stageSeminorm (p := p) (K := K) h) :=
  withSeminorms_stageSeminorm.continuous_seminorm h

/-- Convergence of distributions is convergence in every stage seminorm. -/
theorem tendsto_iff_stageSeminorm {ι : Type*} {l : Filter ι}
    {f : ι → LocallyAnalyticDistribution p K} {μ : LocallyAnalyticDistribution p K} :
    Tendsto f l (𝓝 μ) ↔ ∀ h, Tendsto (fun i ↦ stageSeminorm h (f i - μ)) l (𝓝 0) := by
  refine tendsto_iff.trans (forall_congr' fun h ↦ ?_)
  refine (tendsto_iff_norm_sub_tendsto_zero (f := fun i ↦ stage h (f i)) (b := stage h μ)).trans ?_
  simp_rw [stageSeminorm_apply, (stage h).map_sub (f _) μ]

/-- The restrictions to all the stages together, as a map into the product of the stage duals,
are a uniform embedding: this is the projective-limit description of the uniform structure. -/
theorem isUniformEmbedding_pi_stage :
    IsUniformEmbedding fun (μ : LocallyAnalyticDistribution p K) (h : ℕ) ↦ stage h μ where
  injective _ _ hμν := ext fun h ↦ congrFun hμν h
  toIsUniformInducing := by
    simp_rw [isUniformInducing_iff_uniformSpace, uniformSpace_eq_iInf, Pi.uniformSpace_eq,
      UniformSpace.comap_iInf, ← UniformSpace.comap_comap, Function.comp_def]

/-- The restrictions of distributions to the stages are exactly the compatible families of
continuous linear functionals on the stages. -/
theorem range_pi_stage :
    Set.range (fun (μ : LocallyAnalyticDistribution p K) (h : ℕ) ↦ stage h μ) =
      (compatibleStageFunctionals p K : Set (∀ h : ℕ, AnalyticStage p h K →L[K] K)) := by
  ext μ
  refine ⟨?_, fun hμ ↦ ⟨stagesEquiv.symm ⟨μ, hμ⟩, funext fun h ↦ stage_stagesEquiv_symm _ h⟩⟩
  rintro ⟨μ, rfl⟩
  exact mem_compatibleStageFunctionals_iff.mpr (stage_comp_transition μ)

/-- The compatible families of stage functionals form a closed subset of the product of the stage
duals. -/
theorem isClosed_compatibleStageFunctionals :
    IsClosed (compatibleStageFunctionals p K : Set (∀ h : ℕ, AnalyticStage p h K →L[K] K)) := by
  have : (compatibleStageFunctionals p K : Set (∀ h : ℕ, AnalyticStage p h K →L[K] K)) =
      ⋂ h, {μ | μ (h + 1) ∘L transition K = μ h} := by
    ext μ
    simp
  rw [this]
  exact isClosed_iInter fun h ↦ isClosed_eq ((continuous_apply (h + 1)).clm_comp_const _)
    (continuous_apply h)

instance : T2Space (LocallyAnalyticDistribution p K) :=
  isUniformEmbedding_pi_stage.isEmbedding.t2Space

instance : (𝓤 (LocallyAnalyticDistribution p K)).IsCountablyGenerated := by
  have := withSeminorms_stageSeminorm (p := p) (K := K).firstCountableTopology
  exact IsUniformAddGroup.uniformity_countably_generated

/-- **Completeness of distributions.** A Cauchy family of distributions converges, since the
compatible families of stage functionals form a closed subspace of a product of Banach spaces. -/
instance : CompleteSpace (LocallyAnalyticDistribution p K) := by
  rw [completeSpace_iff_isComplete_range isUniformEmbedding_pi_stage.isUniformInducing,
    range_pi_stage]
  exact isClosed_compatibleStageFunctionals.isComplete

section DualMap

variable {T : LocallyAnalytic p K K →ₗ[K] LocallyAnalytic p K K} {k : ℕ → ℕ}
  {T' : ∀ h, AnalyticStage p h K →L[K] AnalyticStage p (k h) K}
  {hT : ∀ h c, T (ofStage K h c) = ofStage K (k h) (T' h c)}

/-- The transpose of an operator on locally analytic functions that sends every stage continuously
into a stage is continuous on distributions. -/
@[fun_prop]
theorem continuous_dualMap : Continuous (dualMap T T' hT) :=
  continuous_iff.mpr fun h ↦ by
    simp only [stage_dualMap]
    exact (continuous_stage (k h)).clm_comp_const (T' h)

end DualMap

/-- **Convolution is jointly continuous.** On each stage, `μ * ν` is `stage h μ` composed with the
right convolution operator of `stage h ν`, which depends continuously on `stage h ν`. -/
instance : ContinuousMul (LocallyAnalyticDistribution p K) where
  continuous_mul := continuous_iff.mpr fun h ↦ by
    simp only [stage_mul_eq_comp_convolveFunRightStage]
    have hconv : Continuous (convolveFunRightStage (p := p) (K := K) (h := h)) :=
      AddMonoidHomClass.continuous_of_bound (convolveFunRightStage (p := p) (K := K) (h := h)) 1
        fun φ ↦ by simpa only [one_mul] using opNorm_convolveFunRightStage_le φ
    have hs : Continuous (stage (p := p) (K := K) h) := continuous_stage h
    exact (hs.comp continuous_fst).clm_comp (hconv.comp (hs.comp continuous_snd))

instance : IsTopologicalRing (LocallyAnalyticDistribution p K) where

end LocallyAnalyticDistribution

end TauCeti
