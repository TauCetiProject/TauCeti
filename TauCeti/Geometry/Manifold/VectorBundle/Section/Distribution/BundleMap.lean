/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SmulLeft
public import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM

/-!
# Smooth bundle maps acting on distributional sections

Let `V` and `W` be smooth real vector bundles over a finite-dimensional Hausdorff boundaryless
Lindelöf manifold `M`. A smooth family of fibrewise linear maps `ϕ x : V x → W x` acts on bundle
tests pointwise, `s ↦ (x ↦ ϕ x (s x))`, and this is a continuous linear map for the test
topologies (`TauCeti.BundleTest.mapCLM`), since it is a local operator.

A smooth section `A` of the hom bundle `Hom(V, W)` acts on the distributional sections of `V`
(`TauCeti.BundleDistribution`), the functionals on the tests with values in the `V`-dual densities
`V* ⊗ |Λ|`: a dual-density test `τ` of `W` gives the dual-density test `x ↦ τ x ∘ A x` of `V`
(`TauCeti.BundleTest.precompCLM`), and the distributional section `A T` of `W` is
`τ ↦ T (τ ∘ A)` (`TauCeti.BundleDistribution.mapCLM`). On the distribution of a continuous
section `u` it is the distribution of the section `x ↦ A x (u x)`
(`TauCeti.BundleDistribution.mapCLM_ofSection`). This is the smooth multiplication of
distributional sections by bundle maps (Hörmander I, §6.3): for instance a section `ε` of the dual
bundle `V*` contracts a distributional section of `V` to a scalar distribution, and a section `s`
of `V` multiplies a scalar distribution `S` into the distributional section `S s` of `V`, as
`ε` and `r ↦ r • s` act.

The action is functorial (`TauCeti.BundleDistribution.mapCLM_comp`,
`TauCeti.BundleDistribution.mapCLM_id`), and it is linear over the smooth functions in the bundle
map: if `A = ∑ᵢ gᵢ Bᵢ`, then `A T = ∑ᵢ gᵢ (Bᵢ T)`
(`TauCeti.BundleDistribution.mapCLM_eq_sum_smulLeftDualCLM`).

## Main declarations

* `TauCeti.BundleTest.mapCLM`: a smooth bundle map acting on bundle tests.
* `TauCeti.BundleTest.precompCLM`: precomposition of dual-density tests with a smooth section of
  the hom bundle.
* `TauCeti.BundleDistribution.mapCLM`: a smooth section of the hom bundle acting on distributional
  sections, with `TauCeti.BundleDistribution.mapCLM_ofSection`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on manifolds, with values in vector bundles).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped ContDiff Manifold Topology CompactConvergenceCLM

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

namespace BundleTest

/-! ### Bundle maps acting on tests -/

section Map

variable [FiniteDimensional ℝ F] (ϕ : ∀ x, V x →ₗ[ℝ] W x)
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F V ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G W)))

/-- A **smooth bundle map acting on bundle tests**: a smooth family of fibrewise linear maps
`ϕ x : V x → W x` sends a test `s` of `V` to the test `x ↦ ϕ x (s x)` of `W`. It is a continuous
linear map for the test topologies, since it acts on sections as a local operator. -/
def mapCLM : BundleTest I F V →L[ℝ] BundleTest I G W :=
  localOperatorCLM (ContMDiffSection.mapLinearMap ϕ hϕ) fun s x hs ↦ by
    simp [hs.self_of_nhds]

@[simp]
theorem mapCLM_apply (s : BundleTest I F V) (x : M) : mapCLM ϕ hϕ s x = ϕ x (s x) := by
  rw [mapCLM, localOperatorCLM_apply, ContMDiffSection.mapLinearMap_apply]

end Map

/-! ### Precomposition of dual-density tests -/

section Precomp

variable [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]

/-- Precomposition `τ ↦ τ ∘ A x` with a fibre map `A x : V x → W x`, as a linear map between the
fibres of the dual-density bundles of `W` and of `V`. -/
def precompLinearMap (A : ∀ x, V x →L[ℝ] W x) (x : M) :
    (W x →L[ℝ] DensityBundle I M x) →ₗ[ℝ] (V x →L[ℝ] DensityBundle I M x) where
  toFun τ := τ.comp (A x)
  map_add' _ _ := ContinuousLinearMap.add_comp _ _ _
  map_smul' _ _ := ContinuousLinearMap.smul_comp _ _ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [LindelofSpace M]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] in
@[simp]
theorem precompLinearMap_apply (A : ∀ x, V x →L[ℝ] W x) (x : M)
    (τ : W x →L[ℝ] DensityBundle I M x) : precompLinearMap A x τ = τ.comp (A x) :=
  (rfl)

variable {A : ∀ x, V x →L[ℝ] W x}
  (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (A x)))
include hA

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] [ContMDiffVectorBundle ∞ F V I]
  [ContMDiffVectorBundle ∞ G W I] in
/-- Precomposition with a smooth section of the hom bundle is smooth on the total spaces of the
dual-density bundles. -/
theorem contMDiff_precompLinearMap :
    ContMDiff (I.prod 𝓘(ℝ, G →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun p : TotalSpace (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) ↦
        (⟨p.proj, precompLinearMap A p.proj p.snd⟩ :
          TotalSpace (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle I M x))) :=
  by
  -- The fibre component of the total space is a section along the projection.
  have hid : ContMDiff (I.prod 𝓘(ℝ, G →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, G →L[ℝ] ℝ)) ∞
      (fun p : TotalSpace (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) ↦
        TotalSpace.mk' (G →L[ℝ] ℝ) (E := fun x ↦ W x →L[ℝ] DensityBundle I M x) p.proj p.snd) :=
    contMDiff_id
  exact hid.clm_bundle_comp (hA.comp (contMDiff_proj _))

variable [FiniteDimensional ℝ G]

/-- **Precomposition of dual-density tests** with a smooth section `A` of the hom bundle
`Hom(V, W)`: a test `τ` with values in the `W`-dual densities gives the test `x ↦ τ x ∘ A x` with
values in the `V`-dual densities. It is the transpose of the action of `A` on distributional
sections (`TauCeti.BundleDistribution.mapCLM`). -/
def precompCLM : DualDensityTest I M G W →L[ℝ] DualDensityTest I M F V :=
  mapCLM (precompLinearMap A) (contMDiff_precompLinearMap hA)

/-- Precomposition of dual-density tests is the action on tests of the bundle map
`precompLinearMap A`. -/
theorem precompCLM_eq_mapCLM :
    precompCLM hA = mapCLM (precompLinearMap A) (contMDiff_precompLinearMap hA) :=
  (rfl)

@[simp]
theorem precompCLM_apply (τ : DualDensityTest I M G W) (x : M) :
    precompCLM hA τ x = (τ x).comp (A x) :=
  mapCLM_apply _ _ τ x

end Precomp

end BundleTest

/-! ### Bundle maps acting on distributional sections -/

namespace BundleDistribution

open BundleTest

variable [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [FiniteDimensional ℝ G]
  {A : ∀ x, V x →L[ℝ] W x}
  (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (A x)))

/-- A **smooth bundle map acting on distributional sections**: a smooth section `A` of the hom
bundle `Hom(V, W)` sends a distributional section `T` of `V` to the distributional section
`A T : τ ↦ T (τ ∘ A)` of `W`. On the distribution of a continuous section `u` it is the
distribution of `x ↦ A x (u x)` (`TauCeti.BundleDistribution.mapCLM_ofSection`). -/
def mapCLM : BundleDistribution I M F V →L[ℝ] BundleDistribution I M G W :=
  (precompCLM hA).precompCompactConvergenceCLM ℝ

/-- The action of `A` on distributional sections is the transpose of precomposition of
dual-density tests with `A`. -/
theorem mapCLM_eq_precompCompactConvergenceCLM :
    mapCLM hA = (precompCLM hA).precompCompactConvergenceCLM ℝ :=
  (rfl)

@[simp]
theorem mapCLM_apply (T : BundleDistribution I M F V) (τ : DualDensityTest I M G W) :
    mapCLM hA T τ = T (precompCLM hA τ) :=
  ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply _ _ _

/-- The identity bundle map acts as the identity. -/
@[simp]
theorem mapCLM_id
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiniteDimensional ℝ F]
    (hid : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ V x →L[ℝ] V x) x
        (ContinuousLinearMap.id ℝ (V x))))
    (T : BundleDistribution I M F V) : mapCLM hid T = T := by
  refine DFunLike.ext _ _ fun τ ↦ ?_
  rw [mapCLM_apply]
  congr 1
  ext x
  simp

/-- **Functoriality.** Acting by `A` and then by `B` is acting by the composite `B ∘ A`. -/
theorem mapCLM_comp
    {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
    {W' : M → Type*} [TopologicalSpace (TotalSpace G' W')]
    [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)] [∀ x, TopologicalSpace (W' x)]
    [∀ x, IsTopologicalAddGroup (W' x)] [∀ x, ContinuousSMul ℝ (W' x)]
    [FiberBundle G' W'] [VectorBundle ℝ G' W'] [ContMDiffVectorBundle ∞ G' W' I]
    {B : ∀ x, W x →L[ℝ] W' x}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] G')) ∞
      (fun x ↦ TotalSpace.mk' (G →L[ℝ] G') (E := fun x ↦ W x →L[ℝ] W' x) x (B x)))
    (T : BundleDistribution I M F V) :
    mapCLM hB (mapCLM hA T) = mapCLM (hB.clm_bundle_comp hA) T := by
  refine DFunLike.ext _ _ fun τ ↦ ?_
  simp only [mapCLM_apply]
  congr 1
  ext x
  simp [ContinuousLinearMap.comp_assoc]

/-- **Linearity over the smooth functions.** If `A = ∑ᵢ gᵢ Bᵢ` for smooth functions `gᵢ` and smooth
sections `Bᵢ` of the hom bundle, then `A T = ∑ᵢ gᵢ (Bᵢ T)`. -/
theorem mapCLM_eq_sum_smulLeftDualCLM {ι : Type*} (s : Finset ι) (g : ι → C^∞⟮I, M; ℝ⟯)
    {B : ι → ∀ x, V x →L[ℝ] W x}
    (hB : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (B i x)))
    (hAB : ∀ x, A x = ∑ i ∈ s, g i x • B i x) (T : BundleDistribution I M F V) :
    mapCLM hA T = ∑ i ∈ s, smulLeftDualCLM (g i) (mapCLM (hB i) T) := by
  refine DFunLike.ext _ _ fun τ ↦ ?_
  rw [mapCLM_apply, _root_.sum_apply]
  simp only [smulLeftDualCLM_apply, mapCLM_apply, ← map_sum]
  congr 1
  ext x
  simp [hAB, ContinuousLinearMap.comp_finsetSum]

/-- On a continuous section `u` of `V`, the action of `A` is the distribution of the section
`x ↦ A x (u x)` of `W`. -/
theorem mapCLM_ofSection [MeasurableSpace E] [BorelSpace E] [SigmaCompactSpace M]
    {u : (x : M) → V x}
    (hu : Continuous fun x ↦ TotalSpace.mk' F x (u x)) :
    mapCLM hA (ofSection I F u) = ofSection I G fun x ↦ A x (u x) := by
  have hAu : Continuous fun x ↦ TotalSpace.mk' G x (A x (u x)) :=
    hA.continuous.clm_bundle_apply hu
  refine DFunLike.ext _ _ fun τ ↦ ?_
  rw [mapCLM_apply, ofSection_apply (hu.locallyIntegrableSection I),
    ofSection_apply (hAu.locallyIntegrableSection I)]
  congr 1
  ext x
  simp

end BundleDistribution

end TauCeti
