/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Gluing

/-!
# Restriction of `𝓓'_Γ(M; V)` to open subsets, and locality of the normal topology

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space,
`V` a smooth real vector bundle of finite rank over `M`, `Γ` a set of covectors of `M`, and `U` an
open subset of `M`. This file proves that the restriction of distributional sections
(`TauCeti.BundleDistribution.restrictCLM`) is continuous for the normal topologies,

`𝓓'_Γ(M; V) →L[ℝ] 𝓓'_{Γ|_U}(U; V|_U)`,

for every set `Γ`, where `Γ|_U = TauCeti.CotangentBundle.openInclusion U ⁻¹' Γ` is the part of `Γ`
over `U` (`TauCeti.BundleDistribution.BundleWaveFrontSpace.restrictCLM`).

Let `Γ` be a closed cone of nonzero covectors, and let the open sets `U i` cover `M`. Then the
restrictions to the `U i` embed `𝓓'_Γ(M; V)` in the product of the spaces for the `U i`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.isEmbedding_restrictCLM`). The image consists of
the compatible families, and compatible families glue for every `Γ`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.existsUnique_restrictCLM_eq`). So an
element of `𝓓'_Γ(M; V)`, its topology, and the continuity of maps into it may all be described on an
open cover, for instance by trivializing charts.

## The argument

Restriction is the pullback along the inclusion of `U`, so the normal topology of
`𝓓'_{Γ|_U}(U; V|_U)` is determined by the contractions with the restrictions to `U` of the smooth
sections `ε` of `V*` over `M`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_of_forall_contractCLM_dual_comp`).
Since `⟨T|_U, ε|_U⟩ = ⟨T, ε⟩|_U`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.contractCLM_restrictCLM`), continuity and locality
follow from the scalar case (`TauCeti.BundleDistribution.ScalarWaveFrontSpace.restrictCLM`,
`TauCeti.BundleDistribution.ScalarWaveFrontSpace.isInducing_restrictCLM`).

## Main declarations

* `TauCeti.BundleDistribution.BundleWaveFrontSpace.restrictCLM`: restriction to an open subset, a
  continuous linear map for the normal topologies.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_of_forall_restrictCLM`: continuity
  into `𝓓'_Γ(M; V)` can be checked on an open cover.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.isInducing_restrictCLM`,
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.isEmbedding_restrictCLM`: the normal topology is
  induced by the restrictions to the members of an open cover.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_clm_of_forall_restrictCLM`: continuity
  into continuous linear maps with values in `𝓓'_Γ(M; V)` can be checked on an open cover.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.existsUnique_restrictCLM_eq`: compatible elements
  of the spaces for the members of an open cover glue uniquely.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (restriction and gluing of distributions on manifolds) and §8.2 (the space
  `𝓓'_Γ`, and wave front sets on manifolds).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology) and Proposition 5.1 (pullbacks).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace Topology
open TauCeti.DensityBundle (openHomBundle)
open scoped Manifold ContDiff

namespace TauCeti.BundleDistribution.BundleWaveFrontSpace

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {Γ : Set (CotangentBundle I M)}

/-! ### Restriction to an open subset -/

section Restrict

variable {U : Opens M} [LindelofSpace U] {Γ' : Set (CotangentBundle I U)}
  (hΓ : CotangentBundle.openInclusion U ⁻¹' Γ ⊆ Γ')

/-- Restriction to `U` of the elements of `𝓓'_Γ(M; V)`, as a linear map. -/
private def restrictₗ : BundleWaveFrontSpace F V Γ →ₗ[ℝ]
    BundleWaveFrontSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) Γ' where
  toFun u := mk (BundleDistribution.restrictCLM (I := I) (F := F) (V := V) u.toBundleDistribution)
    ((waveFrontSet_restrictCLM (U := U) u.toBundleDistribution).subset.trans
      ((preimage_mono u.waveFrontSet_toBundleDistribution_subset).trans hΓ))
  map_add' u v := ext (by simp)
  map_smul' a u := ext (by simp)

variable [MeasurableSpace E] [BorelSpace E]

/-- The contraction of `T|_U` with the restriction to `U` of a smooth section `ε` of `V*` is the
restriction to `U` of the contraction `⟨T, ε⟩`. -/
private theorem contractCLM_restrictₗ {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (u : BundleWaveFrontSpace F V Γ) :
    contractCLM (V := (ContinuousMap.ofClass (ContMDiffMap.subtypeVal (n := ∞) (I := I) U)) *ᵖ V)
        (Pullback.contMDiff_dual_comp (ContMDiffMap.subtypeVal U) hε) (restrictₗ hΓ u) =
      ScalarWaveFrontSpace.restrictCLM hΓ (contractCLM hε u) := by
  refine BundleTest.ChartWaveFrontSpace.ext ((toFunctional_contractCLM _ _).trans ?_)
  simp only [ScalarWaveFrontSpace.toFunctional_restrictCLM, toFunctional_contractCLM]
  exact (congrArg _ (toBundleDistribution_mk _ _)).trans
    (mapCLM_restrictCLM (U := U) hε u.toBundleDistribution)

/-- **Restriction to an open subset** `U` is a continuous linear map from `𝓓'_Γ(M; V)` to
`𝓓'_Γ'(U; V|_U)`, for the normal topologies, for every set `Γ'` of covectors of `U` containing the
part of `Γ` over `U`. -/
def restrictCLM : BundleWaveFrontSpace F V Γ →L[ℝ]
    BundleWaveFrontSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) Γ' :=
  ⟨restrictₗ hΓ, continuous_of_forall_contractCLM_dual_comp
    (f := ContMDiffMap.subtypeVal (n := ∞) (I := I) U) fun _ hε ↦
      (ScalarWaveFrontSpace.restrictCLM hΓ ∘L contractCLM hε).continuous.congr fun u ↦
        (contractCLM_restrictₗ hΓ hε u).symm⟩

-- Not `@[simp]`: simp rewrites the bundled inclusion inside the type of the left-hand side, so the
-- simpNF linter rejects it.
/-- The underlying distributional section of the restriction in `𝓓'_Γ'(U; V|_U)` is the restriction
`T|_U`. -/
theorem toBundleDistribution_restrictCLM (u : BundleWaveFrontSpace F V Γ) :
    (restrictCLM hΓ u).toBundleDistribution =
      BundleDistribution.restrictCLM (I := I) (F := F) (V := V) u.toBundleDistribution :=
  toBundleDistribution_mk _ _

-- Not `@[simp]`: simp rewrites the `ContinuousMap.ofClass` coercion inside the type of the
-- left-hand side.
/-- The contraction of `T|_U` with the restriction to `U` of a smooth section `ε` of `V*` is the
restriction to `U` of the contraction `⟨T, ε⟩`. -/
theorem contractCLM_restrictCLM {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (u : BundleWaveFrontSpace F V Γ) :
    contractCLM (V := (ContinuousMap.ofClass (ContMDiffMap.subtypeVal (n := ∞) (I := I) U)) *ᵖ V)
        (Pullback.contMDiff_dual_comp (ContMDiffMap.subtypeVal U) hε) (restrictCLM hΓ u) =
      ScalarWaveFrontSpace.restrictCLM hΓ (contractCLM hε u) :=
  contractCLM_restrictₗ hΓ hε u

end Restrict

/-! ### Locality and gluing over an open cover -/

section Locality

variable [MeasurableSpace E] [BorelSpace E] {ι : Type*} {U : ι → Opens M}
  [∀ i, LindelofSpace (U i)] (hU : ⨆ i, U i = ⊤)
  (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

include hU hΓ hcone hΓ0

/-- **The normal topology is induced by the restrictions to an open cover.** Let `Γ` be a cone of
nonzero covectors, closed in the complement of the zero section. The normal topology of
`𝓓'_Γ(M; V)` is the coarsest topology for which the restrictions to the members of an open cover of
`M` are continuous. -/
theorem isInducing_restrictCLM :
    IsInducing fun (u : BundleWaveFrontSpace F V Γ) i ↦ restrictCLM (U := U i) subset_rfl u := by
  have hΓU := ScalarWaveFrontSpace.isInducing_restrictCLM hU hΓ hcone hΓ0
  -- The scalar statement, for the contractions with all the smooth sections of `V*`.
  have hscalar := (IsInducing.piMap fun _ ↦ hΓU).comp (isInducing_contractCLM F V Γ)
  -- The contraction with the restriction of `ε` to `U i`.
  let C (ε : {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x // ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))})
      (i : ι) := contractCLM (Γ := CotangentBundle.openInclusion (U i) ⁻¹' Γ)
    (V := (ContinuousMap.ofClass (ContMDiffMap.subtypeVal (n := ∞) (I := I) (U i))) *ᵖ V)
    (Pullback.contMDiff_dual_comp (ContMDiffMap.subtypeVal (U i)) ε.property)
  refine .of_comp (g := fun v ε i ↦ C ε i (v i))
    (continuous_pi fun i ↦ (restrictCLM subset_rfl).continuous)
    (continuous_pi fun ε ↦ continuous_pi fun i ↦ (C ε i).continuous.comp (continuous_apply i)) ?_
  convert hscalar using 1
  exact funext fun u ↦ funext fun ε ↦ funext fun i ↦
    contractCLM_restrictCLM subset_rfl ε.property u

/-- **Continuity into `𝓓'_Γ(M; V)` can be checked on an open cover.** Let `Γ` be a cone of nonzero
covectors, closed in the complement of the zero section. A map into `𝓓'_Γ(M; V)` is continuous for
the normal topology as soon as its restrictions to the members of an open cover of `M` are. -/
theorem continuous_of_forall_restrictCLM {X : Type*} [TopologicalSpace X]
    {f : X → BundleWaveFrontSpace F V Γ}
    (h : ∀ i, Continuous fun x ↦ restrictCLM (U := U i) subset_rfl (f x)) : Continuous f :=
  (isInducing_restrictCLM hU hΓ hcone hΓ0).continuous_iff.2 (continuous_pi h)

/-- **Continuity into continuous linear maps with values in `𝓓'_Γ(M; V)` can be checked on an open
cover.** Let `Γ` be a cone of nonzero covectors, closed in the complement of the zero section. A
family `Φ` of continuous linear maps into `𝓓'_Γ(M; V)` is continuous, for the topology of uniform
convergence on bounded sets, as soon as its compositions with the restrictions to the members of an
open cover of `M` are. -/
theorem continuous_clm_of_forall_restrictCLM {X Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    [TopologicalSpace Z] [TopologicalSpace X] {Φ : X → Z →L[ℝ] BundleWaveFrontSpace F V Γ}
    (h : ∀ i, Continuous fun a ↦ (restrictCLM (U := U i) subset_rfl).comp (Φ a)) :
    Continuous Φ :=
  (ContinuousLinearMap.continuous_iff_forall_continuous_comp
    (G := fun i ↦ BundleWaveFrontSpace F
      ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U i, M)) *ᵖ V)
        (CotangentBundle.openInclusion (U i) ⁻¹' Γ))
    (L := fun i ↦ restrictCLM (U := U i) subset_rfl) (isInducing_restrictCLM hU hΓ hcone hΓ0)).2 h

/-- Let `Γ` be a cone of nonzero covectors, closed in the complement of the zero section. The
restrictions to the members of an open cover of `M` embed `𝓓'_Γ(M; V)` in the product of the spaces
of distributional sections on these open sets, for the normal topologies. The image is
described by `TauCeti.BundleDistribution.BundleWaveFrontSpace.existsUnique_restrictCLM_eq`. -/
theorem isEmbedding_restrictCLM [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] :
    IsEmbedding fun (u : BundleWaveFrontSpace F V Γ) i ↦ restrictCLM (U := U i) subset_rfl u :=
  (isInducing_restrictCLM hU hΓ hcone hΓ0).isEmbedding

omit hΓ hcone hΓ0 in
/-- **Gluing in `𝓓'_Γ(M; V)`.** Let the open sets `U i` cover `M`, and let `Γ` be a set of covectors
of `M`. Elements `u i` of the spaces of distributional sections over `U i` with wave front set in
the part of `Γ` over `U i`, which agree on the tests of `U i` and of `U j` extending by zero to the
same test of `M`, are the restrictions of a unique element of `𝓓'_Γ(M; V)`. -/
theorem existsUnique_restrictCLM_eq
    {u : ∀ i, BundleWaveFrontSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U i, M)) *ᵖ V)
      (CotangentBundle.openInclusion (U i) ⁻¹' Γ)}
    (hu : ∀ i j (s : BundleTest I (F →L[ℝ] ℝ) (openHomBundle (I := I) (V := V) (U := U i)))
      (s' : BundleTest I (F →L[ℝ] ℝ) (openHomBundle (I := I) (V := V) (U := U j))),
      testExtensionCLM (I := I) (F := F) (V := V) s = testExtensionCLM s' →
        (u i).toBundleDistribution s = (u j).toBundleDistribution s') :
    ∃! u₀ : BundleWaveFrontSpace F V Γ, ∀ i, restrictCLM subset_rfl u₀ = u i := by
  obtain ⟨T, hT, hT'⟩ := BundleDistribution.existsUnique_restrictCLM_eq hU hu
  have hTΓ : BundleTest.waveFrontSet I T ⊆ Γ :=
    waveFrontSet_subset_of_forall_waveFrontSet_restrictCLM_subset hU fun i ↦
      hT i ▸ (u i).waveFrontSet_toBundleDistribution_subset
  refine ⟨mk T hTΓ, fun i ↦ ext ?_, fun v hv ↦ ext ?_⟩
  · rw [toBundleDistribution_restrictCLM, toBundleDistribution_mk, hT i]
  · rw [toBundleDistribution_mk]
    exact hT' _ fun i ↦ by rw [← hv i, toBundleDistribution_restrictCLM]

end Locality

end TauCeti.BundleDistribution.BundleWaveFrontSpace
