/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Restriction
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Restriction.Complex

/-!
# Restriction of distributional sections of complex bundles in the normal topology

Let `V → M` be a smooth complex vector bundle of finite rank over a manifold without boundary
modelled on a finite-dimensional real inner product space, and let `Γ` be a set of covectors of
`M`. The space `𝓓'_Γ(M; V)` of a complex bundle consists of the distributional sections `u` whose
complex-linear extension `u_ℂ` has wave front set in `Γ`
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace`). Since `(u|_U)_ℂ = (u_ℂ)|_U`
(`TauCeti.BundleDistribution.extendComplexCLM_restrictCLM`), restriction to an open subset `U` of
`M` is a continuous complex-linear map for the normal topologies,

`𝓓'_Γ(M; V) →L[ℂ] 𝓓'_Γ'(U; V|_U)`, `u ↦ u|_U`,

for every set `Γ'` of covectors of `U` containing the part of `Γ` over `U`
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.restrictCLM`). Its construction is modelled
on that of the pullback of distributional sections of complex bundles,
`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.bundlePullbackCLM`: the map is built on the
underlying distributional sections and its continuity is read off from the corresponding map on
the spaces of the complex-valued sections `u_ℂ`.

For a closed cone `Γ` of nonzero covectors and an open cover `(U i)` of `M`, the restrictions to the
`U i` embed `𝓓'_Γ(M; V)` in the product of the spaces for the `U i`
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.isEmbedding_restrictCLM`). So convergence
in `𝓓'_Γ(M; V)`, continuity of maps into it, and continuity of maps into the continuous linear maps
with values in it can be checked on the cover. The image consists of the compatible families, and
compatible families glue for every `Γ`
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.existsUnique_restrictCLM_eq`).

The cone `Γ` need not be symmetric under `ξ ↦ -ξ`, while the wave front set of the real functional
`u` is. So these statements do not follow from those for `u` as a distributional section of the
underlying real bundle. They follow from those for the complex-valued distributional section `u_ℂ`
of that bundle (`TauCeti.BundleDistribution.BundleWaveFrontSpace.restrictCLM`).

## Main declarations

* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.restrictCLM`: restriction to an open
  subset.
* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.isInducing_restrictCLM`,
  `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.isEmbedding_restrictCLM`: the normal
  topology is induced by the restrictions to the members of an open cover.
* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.continuous_iff_forall_continuous_restrictCLM`,
  `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.tendsto_nhds_iff_forall_restrictCLM`,
  `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.continuous_clm_iff_forall_continuous_restrictCLM`:
  continuity and convergence are those of the restrictions to the members of an open cover.
* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.existsUnique_restrictCLM_eq`: compatible
  distributional sections over the members of an open cover glue uniquely.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on manifolds, with values in vector bundles, and their
  restrictions) and §8.2 (the space `𝓓'_Γ` and its definition on a manifold through local
  coordinates).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace Topology
open TauCeti.DensityBundle (openHomBundle)
open scoped Manifold ContDiff

namespace TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [LindelofSpace M]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]
  {Γ : Set (CotangentBundle I M)}

/-! ### Restriction to an open subset -/

section Restrict

variable {U : Opens M} [LindelofSpace U] {Γ' : Set (CotangentBundle I U)}
  (hΓ : CotangentBundle.openInclusion U ⁻¹' Γ ⊆ Γ')

/-- The restriction to `U` of an element of `𝓓'_Γ(M; V)`, as an element of `𝓓'_Γ'(U; V|_U)`. -/
private def restrictMk (u : ComplexBundleWaveFrontSpace F V Γ) :
    ComplexBundleWaveFrontSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) Γ' :=
  mk (BundleDistribution.restrictCLM (I := I) (F := F) (V := V) u.toBundleDistribution)
    ((waveFrontSet_extendComplexCLM_restrictCLM _).subset.trans
      ((preimage_mono u.waveFrontSet_extendComplexCLM_toBundleDistribution_subset).trans hΓ))

/-- The formula `(u|_U)_ℂ = (u_ℂ)|_U` on Hörmander's spaces. -/
private theorem toBundleWaveFrontSpace_restrictMk (u : ComplexBundleWaveFrontSpace F V Γ) :
    (restrictMk hΓ u).toBundleWaveFrontSpace =
      BundleWaveFrontSpace.restrictCLM hΓ u.toBundleWaveFrontSpace := by
  refine BundleWaveFrontSpace.ext ?_
  rw [toBundleDistribution_toBundleWaveFrontSpace, restrictMk, toBundleDistribution_mk,
    BundleWaveFrontSpace.toBundleDistribution_restrictCLM, extendComplexCLM_restrictCLM,
    toBundleDistribution_toBundleWaveFrontSpace]

/-- **Restriction to an open subset** `U` of distributional sections of a complex bundle is a
continuous complex-linear map from `𝓓'_Γ(M; V)` to `𝓓'_Γ'(U; V|_U)`, for the normal topologies, for
every set `Γ'` of covectors of `U` containing the part of `Γ` over `U`. -/
def restrictCLM : ComplexBundleWaveFrontSpace F V Γ →L[ℂ]
    ComplexBundleWaveFrontSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V) Γ' :=
  clmOfToBundleWaveFrontSpaceEq (restrictMk hΓ)
    (BundleWaveFrontSpace.restrictCLM hΓ ∘L toBundleWaveFrontSpace)
    (toBundleWaveFrontSpace_restrictMk hΓ)

private theorem restrictCLM_apply_eq (u : ComplexBundleWaveFrontSpace F V Γ) :
    restrictCLM hΓ u = restrictMk hΓ u :=
  congrFun (coe_clmOfToBundleWaveFrontSpaceEq _ _ _) u

-- `↓` simp lemmas, like the next theorem: otherwise simp first rewrites the bundled inclusion
-- inside the type of the left-hand side, and the lemma no longer matches.
/-- The underlying distributional section of the restriction in `𝓓'_Γ'(U; V|_U)` is the restriction
`u|_U`. -/
@[simp↓]
theorem toBundleDistribution_restrictCLM (u : ComplexBundleWaveFrontSpace F V Γ) :
    (restrictCLM hΓ u).toBundleDistribution =
      BundleDistribution.restrictCLM (I := I) (F := F) (V := V) u.toBundleDistribution := by
  rw [restrictCLM_apply_eq]
  exact toBundleDistribution_mk _ _

/-- Restriction commutes with `u ↦ u_ℂ` on Hörmander's spaces: `(u|_U)_ℂ = (u_ℂ)|_U`, where the
right-hand side is the restriction of complex-valued distributional sections of the underlying real
bundle. -/
@[simp↓]
theorem toBundleWaveFrontSpace_restrictCLM (u : ComplexBundleWaveFrontSpace F V Γ) :
    (restrictCLM hΓ u).toBundleWaveFrontSpace =
      BundleWaveFrontSpace.restrictCLM hΓ u.toBundleWaveFrontSpace := by
  rw [restrictCLM_apply_eq]
  exact toBundleWaveFrontSpace_restrictMk hΓ u

end Restrict

/-! ### Locality and gluing over an open cover -/

section Locality

variable {ι : Type*} {U : ι → Opens M} [∀ i, LindelofSpace (U i)] (hU : ⨆ i, U i = ⊤)
  (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

include hU hΓ hcone hΓ0

/-- **The normal topology is induced by the restrictions to an open cover.** Let `Γ` be a cone of
nonzero covectors, closed in the complement of the zero section. The normal topology of
`𝓓'_Γ(M; V)`, for a complex bundle `V`, is the coarsest topology for which the restrictions to the
members of an open cover of `M` are continuous. -/
theorem isInducing_restrictCLM :
    IsInducing fun (u : ComplexBundleWaveFrontSpace F V Γ) i ↦
      restrictCLM (U := U i) subset_rfl u := by
  have := FiniteDimensional.complexToReal F
  -- `u` is determined continuously by `u_ℂ`, and `u_ℂ` by its restrictions `(u|_{U i})_ℂ`.
  let C (i : ι) := toBundleWaveFrontSpace (F := F)
    (V := (⟨Subtype.val, continuous_subtypeVal⟩ : C(U i, M)) *ᵖ V)
    (Γ := CotangentBundle.openInclusion (U i) ⁻¹' Γ)
  refine .of_comp (g := fun v i ↦ C i (v i))
    (continuous_pi fun i ↦ (restrictCLM subset_rfl).continuous)
    (continuous_pi fun i ↦ (C i).continuous.comp (continuous_apply i)) ?_
  convert (BundleWaveFrontSpace.isInducing_restrictCLM (F := F) (V := V) (𝕜 := ℂ) hU hΓ hcone
    hΓ0).comp isClosedEmbedding_toBundleWaveFrontSpace.isInducing using 1
  exact funext fun u ↦ funext fun i ↦ toBundleWaveFrontSpace_restrictCLM subset_rfl u

/-- Let `Γ` be a cone of nonzero covectors, closed in the complement of the zero section. The
restrictions to the members of an open cover of `M` embed `𝓓'_Γ(M; V)` in the product of the spaces
of distributional sections on these open sets, for the normal topologies. The image is
described by `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.existsUnique_restrictCLM_eq`.
-/
theorem isEmbedding_restrictCLM :
    IsEmbedding fun (u : ComplexBundleWaveFrontSpace F V Γ) i ↦
      restrictCLM (U := U i) subset_rfl u :=
  (isInducing_restrictCLM hU hΓ hcone hΓ0).isEmbedding

/-- **Continuity into `𝓓'_Γ(M; V)` is local on an open cover.** Let `Γ` be a cone of nonzero
covectors, closed in the complement of the zero section. A map into `𝓓'_Γ(M; V)` is continuous for
the normal topology exactly when its restrictions to the members of an open cover of `M` are. -/
theorem continuous_iff_forall_continuous_restrictCLM {X : Type*} [TopologicalSpace X]
    {f : X → ComplexBundleWaveFrontSpace F V Γ} :
    Continuous f ↔ ∀ i, Continuous fun x ↦ restrictCLM (U := U i) subset_rfl (f x) :=
  (isInducing_restrictCLM hU hΓ hcone hΓ0).continuous_iff.trans continuous_pi_iff

/-- **Convergence in `𝓓'_Γ(M; V)` is local on an open cover.** Let `Γ` be a cone of nonzero
covectors, closed in the complement of the zero section. A net converges in `𝓓'_Γ(M; V)` exactly
when its restrictions to the members of an open cover of `M` converge. -/
theorem tendsto_nhds_iff_forall_restrictCLM {κ : Type*} {l : Filter κ}
    {f : κ → ComplexBundleWaveFrontSpace F V Γ} {u : ComplexBundleWaveFrontSpace F V Γ} :
    Tendsto f l (𝓝 u) ↔ ∀ i, Tendsto (fun a ↦ restrictCLM (U := U i) subset_rfl (f a)) l
      (𝓝 (restrictCLM (U := U i) subset_rfl u)) :=
  (isInducing_restrictCLM hU hΓ hcone hΓ0).tendsto_nhds_iff.trans tendsto_pi_nhds

/-- **Continuity into continuous linear maps with values in `𝓓'_Γ(M; V)` is local on an open
cover.** Let `Γ` be a cone of nonzero covectors, closed in the complement of the zero section. A
family `Φ` of continuous linear maps into `𝓓'_Γ(M; V)` is continuous, for the topology of uniform
convergence on bounded sets, exactly when its compositions with the restrictions to the members of
an open cover of `M` are. -/
theorem continuous_clm_iff_forall_continuous_restrictCLM {X Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    [TopologicalSpace Z] [TopologicalSpace X]
    {Φ : X → Z →L[ℂ] ComplexBundleWaveFrontSpace F V Γ} :
    Continuous Φ ↔ ∀ i, Continuous fun a ↦ (restrictCLM (U := U i) subset_rfl).comp (Φ a) :=
  ContinuousLinearMap.continuous_iff_forall_continuous_comp
    (G := fun i ↦ ComplexBundleWaveFrontSpace F
      ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U i, M)) *ᵖ V)
        (CotangentBundle.openInclusion (U i) ⁻¹' Γ))
    (L := fun i ↦ restrictCLM (U := U i) subset_rfl) (isInducing_restrictCLM hU hΓ hcone hΓ0)

omit hΓ hcone hΓ0 in
/-- **Gluing in `𝓓'_Γ(M; V)`.** Let the open sets `U i` cover `M`, and let `Γ` be a set of covectors
of `M`. Elements `u i` of the spaces of distributional sections of the complex bundles `V|_{U i}`
with complex wave front set in the part of `Γ` over `U i`, which agree on the tests of `U i` and of
`U j` extending by zero to the same test of `M`, are the restrictions of a unique element of
`𝓓'_Γ(M; V)`. -/
theorem existsUnique_restrictCLM_eq
    {u : ∀ i, ComplexBundleWaveFrontSpace F
      ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U i, M)) *ᵖ V)
        (CotangentBundle.openInclusion (U i) ⁻¹' Γ)}
    (hu : ∀ i j (s : BundleTest I (F →L[ℝ] ℝ) (openHomBundle (I := I) (V := V) (U := U i)))
      (s' : BundleTest I (F →L[ℝ] ℝ) (openHomBundle (I := I) (V := V) (U := U j))),
      testExtensionCLM (I := I) (F := F) (V := V) s = testExtensionCLM s' →
        (u i).toBundleDistribution s = (u j).toBundleDistribution s') :
    ∃! u₀ : ComplexBundleWaveFrontSpace F V Γ, ∀ i, restrictCLM subset_rfl u₀ = u i := by
  obtain ⟨T, hT, hT'⟩ := BundleDistribution.existsUnique_restrictCLM_eq hU hu
  have hTΓ : BundleTest.waveFrontSet I (extendComplexCLM T) ⊆ Γ :=
    waveFrontSet_extendComplexCLM_subset_of_forall_restrictCLM hU fun i ↦
      hT i ▸ (u i).waveFrontSet_extendComplexCLM_toBundleDistribution_subset
  refine ⟨mk T hTΓ, fun i ↦ ext ?_, fun v hv ↦ ext ?_⟩
  · rw [toBundleDistribution_restrictCLM, toBundleDistribution_mk, hT i]
  · rw [toBundleDistribution_mk]
    exact hT' _ fun i ↦ by rw [← hv i, toBundleDistribution_restrictCLM]

end Locality

end TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace
