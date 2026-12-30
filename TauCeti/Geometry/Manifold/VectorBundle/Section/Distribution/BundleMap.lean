/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Contract
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Support
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.CompactSupport
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SmulLeft
public import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Smooth bundle maps acting on distributional sections

Let `V` and `W` be smooth real vector bundles over a finite-dimensional Hausdorff boundaryless
Lindelöf manifold `M`. A smooth family of fibrewise linear maps `ϕ x : V x → W x` acts on bundle
tests pointwise, `s ↦ (x ↦ ϕ x (s x))`, as a continuous linear map for the test topologies
(`TauCeti.BundleTest.mapCLM`). It is the local operator `ContMDiffSection.mapLinearMap`
(`TauCeti.BundleTest.mapCLM_eq_localOperatorCLM`), since bundle maps are local operators
(`ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq`). If `ϕ` has a smooth fibrewise
right inverse `ψ`, then transposing a functional `T` on the tests of `W` by `ϕ` and then by `ψ`
gives `T` back
(`TauCeti.BundleTest.localOperatorDualCLM_mapLinearMap_localOperatorDualCLM_mapLinearMap`).

A smooth section `A` of the hom bundle `Hom(V, W)` acts on the distributional sections of `V`
(`TauCeti.BundleDistribution`), the functionals on the tests with values in the `V`-dual densities
`V* ⊗ |Λ|`: a dual-density test `τ` of `W` gives the dual-density test `x ↦ τ x ∘ A x` of `V`
(`TauCeti.BundleTest.precompCLM`), and the distributional section `A T` of `W` is
`τ ↦ T (τ ∘ A)` (`TauCeti.BundleDistribution.mapCLM`), the transpose of this local operator
(`TauCeti.BundleTest.localOperatorDualCLM`). On the distribution of a locally
integrable section `u` it is the distribution of the section `x ↦ A x (u x)`
(`TauCeti.BundleDistribution.mapCLM_ofSection`). This is the smooth multiplication of
distributional sections by bundle maps (Hörmander I, §6.3): for instance a section `ε` of the dual
bundle `V*` contracts a distributional section of `V` to a scalar distribution, and a section `s`
of `V` multiplies a scalar distribution `S` into the distributional section `S s` of `V`, as
`ε` and `r ↦ r • s` act. The maps `r ↦ r • s x` form a smooth section of `Hom(ℝ, V)`
(`TauCeti.contMDiff_toSpanSingletonSection`), and contracting a smooth section of `V` with `ε`
gives a smooth function (`TauCeti.contractSection`). The distributional sections may have values in
any topological vector space `U`, for instance `ℂ`; the action commutes with continuous linear maps
of the values (`TauCeti.BundleDistribution.mapCLM_postcomp`) and with scalars acting on them
(`TauCeti.BundleDistribution.mapCLM_smul`).

The same maps act on plain tests, without density factor. The transpose `T ↦ T ∘ ϕ` of a smooth
family of fibrewise linear maps `ϕ x : V x → W x` sends the functionals on the tests of `W` to the
functionals on the tests of `V` (`TauCeti.BundleTest.mapDualCLM`), with values in any topological
vector space; it does not enlarge supports (`TauCeti.BundleTest.dsupport_mapDualCLM_subset`). When
`V = B₂*` and `W = B₁*` are dual bundles and `ϕ` is the fibrewise transpose of a bundle map
`B₁ → B₂`, this is the action of the bundle map on distribution densities, from those with values in
`B₁` to those with values in `B₂`.

As the special case of the maps `r ↦ r • s x`, a smooth section `s` of `V` multiplies
compactly supported smooth functions `φ` into tests `φ s` of `V`
(`TauCeti.BundleTest.smulSectionCLM`), and so contracts a functional `T` on the tests of `V`, for
`V = B*` a distribution density with values in `B`, to the scalar distribution density
`φ ↦ T (φ s)` (`TauCeti.BundleTest.smulSectionDualCLM`), supported in the support of `T`
(`TauCeti.BundleTest.dsupport_smulSectionDualCLM_subset`).

The action is functorial (`TauCeti.BundleDistribution.mapCLM_comp`,
`TauCeti.BundleDistribution.mapCLM_id`), and it is linear over the smooth functions in the bundle
map: if `A = ∑ᵢ gᵢ Bᵢ`, then `A T = ∑ᵢ gᵢ (Bᵢ T)`
(`TauCeti.BundleDistribution.mapCLM_eq_sum_smulLeftDualCLM`), and in particular `(g B) T = g (B T)`
(`TauCeti.BundleDistribution.mapCLM_eq_smulLeftDualCLM`).

## Main declarations

* `TauCeti.BundleTest.mapCLM_eq_localOperatorCLM`: a smooth bundle map acting on bundle tests is
  a local operator.
* `TauCeti.BundleTest.mapDualCLM`: the transpose `T ↦ T ∘ ϕ` of a smooth bundle map, functorial by
  `TauCeti.BundleTest.mapDualCLM_id` and `TauCeti.BundleTest.mapDualCLM_mapDualCLM`, with
  `TauCeti.BundleTest.mapDualCLM_eq_localOperatorDualCLM` comparing it with the transpose of the
  local operator `ϕ`, `TauCeti.BundleTest.smulSectionDualCLM_mapDualCLM` for contractions,
  `TauCeti.BundleTest.mapDualCLM_smulLeftDualCLM` for smooth multiples and
  `TauCeti.BundleTest.mapDualCLM_delta` for point masses.
* `TauCeti.BundleTest.precompCLM`: precomposition of dual-density tests with a smooth section of
  the hom bundle.
* `TauCeti.BundleDistribution.mapCLM`: a smooth section of the hom bundle acting on distributional
  sections, with `TauCeti.BundleDistribution.mapCLM_ofSection`, and
  `TauCeti.BundleDistribution.mapCLM_ofSection_eq_ofSection_contractSection` for contractions of
  smooth sections.
* `TauCeti.toSpanSingletonSection`: the hom-bundle section `x ↦ (r ↦ r • s x)` of a section `s`.
* `TauCeti.BundleTest.smulSectionCLM`, `TauCeti.BundleTest.smulSectionDualCLM`: the tests `φ s`
  for scalar tests `φ` and a smooth section `s`, and the transpose, the contraction of a functional
  on the tests of `V` with `s`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions on manifolds, with values in vector bundles).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped ContDiff Manifold Topology CompactConvergenceCLM

namespace ContMDiffSection

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {V W : M → Type*}
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [VectorBundle 𝕜 G W]

/-- **Bundle maps are local operators.** A smooth fibrewise linear map sends a section vanishing
near a point to a section vanishing at that point. -/
theorem mapLinearMap_apply_eq_zero_of_eventuallyEq (ϕ : ∀ x, V x →ₗ[𝕜] W x)
    (hϕ : ContMDiff (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, G)) n
      (fun p : TotalSpace F V ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G W)))
    {s : Cₛ^n⟮I; F, V⟯} {x : M} (hs : ∀ᶠ y in 𝓝 x, s y = 0) : mapLinearMap ϕ hϕ s x = 0 := by
  simp [hs.self_of_nhds]

end ContMDiffSection

/-! ### Transposes of smooth bundle maps -/

namespace TauCeti.BundleTest

section MapDual

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I]
  {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [ContinuousConstSMul ℝ U]
  (ϕ : ∀ x, V x →ₗ[ℝ] W x)
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F V ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G W)))

/-- The **transpose of a smooth bundle map** `ϕ` from `V` to `W`: a functional `T` on the tests of
`W` is sent to the functional `s ↦ T (ϕ s)` on the tests of `V`. It is a continuous linear map for
the topologies of uniform convergence on compact sets of tests. -/
def mapDualCLM : (BundleTest I G W →L_c[ℝ] U) →L[ℝ] BundleTest I F V →L_c[ℝ] U :=
  (mapCLM ϕ hϕ).precompCompactConvergenceCLM U

@[simp]
theorem mapDualCLM_apply (T : BundleTest I G W →L_c[ℝ] U) (s : BundleTest I F V) :
    mapDualCLM ϕ hϕ T s = T (mapCLM ϕ hϕ s) :=
  ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply _ _ _

/-- The transpose of a bundle map commutes with every scalar multiplication on the values, for
instance by complex numbers for complex-valued functionals. -/
@[simp]
theorem mapDualCLM_smul {R : Type*} [Monoid R] [DistribMulAction R U] [SMulCommClass ℝ R U]
    [ContinuousConstSMul R U] (c : R) (T : BundleTest I G W →L_c[ℝ] U) :
    mapDualCLM ϕ hϕ (c • T) = c • mapDualCLM ϕ hϕ T :=
  ContinuousLinearMap.precompCompactConvergenceCLM_smul _ c T

/-- The transpose of a bundle map does not enlarge supports: `supp (T ∘ ϕ) ⊆ supp T`. -/
theorem dsupport_mapDualCLM_subset (T : BundleTest I G W →L_c[ℝ] U) :
    dsupport ⇑(mapDualCLM ϕ hϕ T) ⊆ dsupport ⇑T := by
  have h : ⇑(mapDualCLM ϕ hϕ T) = ⇑T ∘ ⇑(mapCLM ϕ hϕ) := funext fun s ↦ mapDualCLM_apply ϕ hϕ T s
  rw [h]
  exact dsupport_comp_subset_dsupport _ (closure_mapCLM_ne_zero_subset ϕ hϕ)

/-- The transpose of the identity bundle map is the identity. -/
@[simp]
theorem mapDualCLM_id (T : BundleTest I F V →L_c[ℝ] U) :
    mapDualCLM (fun x ↦ (LinearMap.id : V x →ₗ[ℝ] V x)) contMDiff_id T = T := by
  ext s
  rw [mapDualCLM_apply]
  exact congrArg T (BundleTest.ext fun x ↦ by simp)

/-- **Functoriality of transposes**: transposing by `ψ` and then by `ϕ` is transposing by
`ψ ∘ ϕ`. -/
theorem mapDualCLM_mapDualCLM {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {W' : M → Type*} [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)]
    [∀ x, TopologicalSpace (W' x)] [TopologicalSpace (TotalSpace G' W')] [FiberBundle G' W']
    [VectorBundle ℝ G' W'] [ContMDiffVectorBundle ∞ G' W' I] (ψ : ∀ x, W x →ₗ[ℝ] W' x)
    (hψ : ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, G')) ∞
      (fun p : TotalSpace G W ↦ (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace G' W')))
    (T : BundleTest I G' W' →L_c[ℝ] U) :
    mapDualCLM ϕ hϕ (mapDualCLM ψ hψ T) =
      mapDualCLM (fun x ↦ (ψ x).comp (ϕ x)) (hψ.comp hϕ) T := by
  ext s
  simp only [mapDualCLM_apply]
  exact congrArg T (BundleTest.ext fun x ↦ by simp)

/-- **Localizing a transpose**: transposing `g T` by `ϕ`, for a smooth function `g`, is multiplying
the transpose `T ∘ ϕ` by `g`. -/
theorem mapDualCLM_smulLeftDualCLM (g : C^∞⟮I, M; ℝ⟯) (T : BundleTest I G W →L_c[ℝ] U) :
    mapDualCLM ϕ hϕ (smulLeftDualCLM g T) = smulLeftDualCLM g (mapDualCLM ϕ hϕ T) := by
  ext s
  simp only [mapDualCLM_apply, smulLeftDualCLM_apply]
  exact congrArg T (BundleTest.ext fun x ↦ by simp)

/-- **The transpose of a point mass** `δ_x ℓ` by `ϕ` is the point mass `δ_x (ℓ ∘ ϕ x)`. The
composite is given as a continuous linear map `ℓ'` on the fibre `V x`. -/
theorem mapDualCLM_delta {x : M} {ℓ : W x →L[ℝ] U} {ℓ' : V x →L[ℝ] U}
    (hℓ' : ∀ v, ℓ' v = ℓ (ϕ x v)) :
    mapDualCLM ϕ hϕ (delta (I := I) (F := G) x ℓ) = delta (I := I) (F := F) x ℓ' := by
  ext s
  simp [hℓ']

end MapDual

end TauCeti.BundleTest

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

/-! ### Spanning sections -/

section Span

variable [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]

/-- The hom-bundle section `x ↦ (r ↦ r • s x)` of `Hom(ℝ, W)` spanned by a section `s` of `W`. -/
def toSpanSingletonSection (s : (x : M) → W x) (x : M) : Trivial M ℝ x →L[ℝ] W x :=
  ContinuousLinearMap.toSpanSingleton ℝ (s x)

omit [TopologicalSpace M] [∀ x, IsTopologicalAddGroup (W x)] in
@[simp]
theorem toSpanSingletonSection_apply (s : (x : M) → W x) (x : M) (r : Trivial M ℝ x) :
    toSpanSingletonSection s x r = r • s x :=
  ContinuousLinearMap.toSpanSingleton_apply ℝ (s x) r

omit [I.Boundaryless] [LindelofSpace M] in
/-- For a smooth section `s` of `W`, the maps `r ↦ r • s x` form a smooth section of
`Hom(ℝ, W)`. -/
theorem contMDiff_toSpanSingletonSection (s : Cₛ^∞⟮I; G, W⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, ℝ →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] G) (E := fun x ↦ Trivial M ℝ x →L[ℝ] W x) x
        (toSpanSingletonSection s x)) := by
  refine (Manifold.contMDiff_hom_iff (V := Trivial M ℝ) (W := W) _).2 fun σ hσ ↦ ?_
  have hσ' : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ (σ x : ℝ) := (Bundle.Trivial.contMDiff_mk_iff.1 hσ).2
  exact (hσ'.smul_section s.contMDiff).congr fun x ↦ by simp

end Span

namespace BundleTest

/-! ### Bundle maps acting on tests -/

section Map

variable [FiniteDimensional ℝ F] (ϕ : ∀ x, V x →ₗ[ℝ] W x)
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F V ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G W)))

/-- A smooth bundle map acts on tests (`TauCeti.BundleTest.mapCLM`) as the local operator
`ContMDiffSection.mapLinearMap`. -/
theorem mapCLM_eq_localOperatorCLM :
    mapCLM ϕ hϕ = localOperatorCLM (ContMDiffSection.mapLinearMap ϕ hϕ) fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ :=
  ContinuousLinearMap.ext fun s ↦ BundleTest.ext fun x ↦ by
    rw [mapCLM_apply, localOperatorCLM_apply, ContMDiffSection.mapLinearMap_apply]

/-- The transpose of a bundle map `ϕ` is the transpose of the local operator
`ContMDiffSection.mapLinearMap ϕ`. -/
theorem mapDualCLM_eq_localOperatorDualCLM {U : Type*} [AddCommGroup U] [Module ℝ U]
    [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousConstSMul ℝ U] :
    mapDualCLM (U := U) ϕ hϕ = localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ)
      fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ := by
  ext T s
  rw [mapDualCLM_apply, localOperatorDualCLM_apply, mapCLM_eq_localOperatorCLM]

end Map

section RightInverse

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {ϕ : ∀ x, V x →ₗ[ℝ] W x}
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F V ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G W)))
  {ψ : ∀ x, W x →ₗ[ℝ] V x}
  (hψ : ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, F)) ∞
    (fun p : TotalSpace G W ↦ (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace F V)))
  (hϕψ : ∀ x v, ϕ x (ψ x v) = v)

include hϕψ in
/-- If `ψ` is a fibrewise right inverse of `ϕ`, then transposing a functional by `ϕ` and then by
`ψ` gives it back: `(T ∘ ϕ) ∘ ψ = T`. -/
theorem localOperatorDualCLM_mapLinearMap_localOperatorDualCLM_mapLinearMap {U : Type*}
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
    [ContinuousConstSMul ℝ U] (T : BundleTest I G W →L_c[ℝ] U) :
    localOperatorDualCLM (ContMDiffSection.mapLinearMap ψ hψ) (fun _ _ ↦
        ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ψ hψ)
      (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
        ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) = T := by
  ext s
  simp only [localOperatorDualCLM_apply, ← mapCLM_eq_localOperatorCLM]
  exact congrArg T (BundleTest.ext fun x ↦ by simp [hϕψ])

end RightInverse

/-! ### Multiplying scalar tests by a section, and contracting with a section -/

section SmulSection

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] in
/-- **Multiplying scalar tests by a smooth section** `s` of `V`: the continuous linear map
`φ ↦ φ s` from the compactly supported smooth functions to the tests of `V`. -/
def smulSectionCLM (s : Cₛ^∞⟮I; F, V⟯) : BundleTest I ℝ (Trivial M ℝ) →L[ℝ] BundleTest I F V :=
  mapCLM (fun x ↦ LinearMap.toSpanSingleton ℝ (V x) (s x))
    (ContMDiffSection.contMDiff_toSpanSingleton_totalSpace s)

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] in
@[simp]
theorem smulSectionCLM_apply (s : Cₛ^∞⟮I; F, V⟯) (φ : BundleTest I ℝ (Trivial M ℝ)) (x : M) :
    smulSectionCLM s φ x = φ x • s x :=
  mapCLM_apply _ _ φ x

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] in
/-- The test `φ s` is supported in the support of `φ`. -/
theorem closure_smulSectionCLM_ne_zero_subset (s : Cₛ^∞⟮I; F, V⟯)
    (φ : BundleTest I ℝ (Trivial M ℝ)) :
    closure {x | smulSectionCLM s φ x ≠ 0} ⊆ closure {x | φ x ≠ 0} :=
  closure_mapCLM_ne_zero_subset _ _ φ

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [ContinuousConstSMul ℝ U]

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] in
/-- The **contraction with a smooth section** `s` of `V`: the transpose `T ↦ (φ ↦ T (φ s))` of
the multiplication `TauCeti.BundleTest.smulSectionCLM s`, from the functionals on the tests of `V`
to the functionals on the compactly supported smooth functions. For `V = B*` and a functional `T`,
a distribution density with values in `B`, the contraction is the scalar distribution density
obtained by pairing `T` with the section `s` of `B*`. -/
def smulSectionDualCLM (s : Cₛ^∞⟮I; F, V⟯) :
    (BundleTest I F V →L_c[ℝ] U) →L[ℝ] BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] U :=
  mapDualCLM (fun x ↦ LinearMap.toSpanSingleton ℝ (V x) (s x))
    (ContMDiffSection.contMDiff_toSpanSingleton_totalSpace s)

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] in
/-- The contraction with a smooth section `s` is the transpose of the bundle map `r ↦ r • s x`. -/
theorem smulSectionDualCLM_eq_mapDualCLM (s : Cₛ^∞⟮I; F, V⟯) :
    smulSectionDualCLM (U := U) s = mapDualCLM (fun x ↦ LinearMap.toSpanSingleton ℝ (V x) (s x))
      (ContMDiffSection.contMDiff_toSpanSingleton_totalSpace s) :=
  (rfl)

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] in
@[simp]
theorem smulSectionDualCLM_apply (s : Cₛ^∞⟮I; F, V⟯) (T : BundleTest I F V →L_c[ℝ] U)
    (φ : BundleTest I ℝ (Trivial M ℝ)) :
    smulSectionDualCLM s T φ = T (smulSectionCLM s φ) :=
  mapDualCLM_apply _ _ T φ

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] in
/-- The contraction with a smooth section commutes with every scalar multiplication on the values,
for instance by complex numbers for complex-valued functionals. -/
@[simp]
theorem smulSectionDualCLM_smul {R : Type*} [Monoid R] [DistribMulAction R U]
    [SMulCommClass ℝ R U] [ContinuousConstSMul R U] (s : Cₛ^∞⟮I; F, V⟯) (c : R)
    (T : BundleTest I F V →L_c[ℝ] U) :
    smulSectionDualCLM s (c • T) = c • smulSectionDualCLM s T :=
  mapDualCLM_smul _ _ c T

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] in
/-- The contraction of `T` with a smooth section is supported in the support of `T`. -/
theorem dsupport_smulSectionDualCLM_subset (s : Cₛ^∞⟮I; F, V⟯) (T : BundleTest I F V →L_c[ℝ] U) :
    dsupport ⇑(smulSectionDualCLM s T) ⊆ dsupport ⇑T :=
  dsupport_mapDualCLM_subset _ _ T

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] in
/-- **Contracting the transpose of a bundle map with a section**: `⟨T ∘ ϕ, s⟩ = ⟨T, ϕ s⟩`, for a
smooth section `s` of `V`. -/
theorem smulSectionDualCLM_mapDualCLM (ϕ : ∀ x, V x →ₗ[ℝ] W x)
    (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
      (fun p : TotalSpace F V ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G W))) (s : Cₛ^∞⟮I; F, V⟯)
    (T : BundleTest I G W →L_c[ℝ] U) :
    smulSectionDualCLM s (mapDualCLM ϕ hϕ T) =
      smulSectionDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ s) T := by
  ext φ
  simp only [smulSectionDualCLM_apply, mapDualCLM_apply]
  exact congrArg T (BundleTest.ext fun x ↦ by simp)

end SmulSection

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

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] [FiniteDimensional ℝ G] in
/-- Precomposition of dual-density tests is the action on tests of the bundle map
`precompLinearMap A`. -/
theorem precompCLM_eq_mapCLM :
    precompCLM hA = mapCLM (precompLinearMap A) (contMDiff_precompLinearMap hA) :=
  (rfl)

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] [FiniteDimensional ℝ G] in
@[simp]
theorem precompCLM_apply (τ : DualDensityTest I M G W) (x : M) :
    precompCLM hA τ x = (τ x).comp (A x) :=
  mapCLM_apply _ _ τ x

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] [FiniteDimensional ℝ G] in
/-- Precomposing a dual-density test with `A` gives a test vanishing wherever the original one
does. -/
theorem precompCLM_apply_eq_zero {τ : DualDensityTest I M G W} {x : M} (hτ : τ x = 0) :
    precompCLM hA τ x = 0 := by
  rw [precompCLM_apply, hτ, ContinuousLinearMap.zero_comp]

end Precomp

omit [I.Boundaryless] [LindelofSpace M] in
/-- Contracting a scalar dual-density test with a covector field `α` of `W` and then spreading it
along a smooth section `s` of `W` is multiplying it by the contraction `α (s)`. -/
theorem precompCLM_toSpanSingletonSection_precompCLM [∀ x, IsTopologicalAddGroup (W x)]
    [∀ x, ContinuousSMul ℝ (W x)] {α : ∀ x, W x →L[ℝ] Trivial M ℝ x}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (G →L[ℝ] ℝ) (E := fun x ↦ W x →L[ℝ] Trivial M ℝ x) x (α x)))
    (s : Cₛ^∞⟮I; G, W⟯) (φ : DualDensityTest I M ℝ (Trivial M ℝ)) :
    precompCLM (contMDiff_toSpanSingletonSection s) (precompCLM hα φ) =
      smulLeftCLM (contractSection hα s) φ := by
  refine ext fun x ↦ ContinuousLinearMap.ext fun r ↦ ?_
  simp only [precompCLM_apply, smulLeftCLM_apply, toSpanSingletonSection_apply,
    ContinuousLinearMap.comp_apply, map_smul, _root_.smul_apply, contractSection_apply]
  -- A linear map on the real line satisfies `a • L b = b • L a`.
  have key (L : ℝ →L[ℝ] DensityBundle I M x) (a b : ℝ) : a • L b = b • L a := by
    rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  exact key _ r _

end BundleTest

/-! ### Bundle maps acting on distributional sections -/

namespace BundleDistribution

open BundleTest

variable [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [FiniteDimensional ℝ G]
  {A : ∀ x, V x →L[ℝ] W x}
  (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (A x)))
  {U : Type} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [ContinuousConstSMul ℝ U]

/-- A **smooth bundle map acting on distributional sections**: a smooth section `A` of the hom
bundle `Hom(V, W)` sends a distributional section `T` of `V` to the distributional section
`A T : τ ↦ T (τ ∘ A)` of `W`, the transpose of the local operator `τ ↦ τ ∘ A` on dual-density
tests. On the distribution of a locally integrable section `u` it is the distribution of
`x ↦ A x (u x)` (`TauCeti.BundleDistribution.mapCLM_ofSection`). -/
def mapCLM : BundleDistribution I M F V U →L[ℝ] BundleDistribution I M G W U :=
  localOperatorDualCLM (ContMDiffSection.mapLinearMap (precompLinearMap A)
    (contMDiff_precompLinearMap hA)) fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _

/-- The action of `A` on distributional sections is the transpose of precomposition of
dual-density tests with `A`, a local operator. -/
theorem mapCLM_eq_localOperatorDualCLM :
    mapCLM (U := U) hA = localOperatorDualCLM (ContMDiffSection.mapLinearMap (precompLinearMap A)
      (contMDiff_precompLinearMap hA)) fun _ _ ↦
        ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq _ _ :=
  (rfl)

@[simp]
theorem mapCLM_apply (T : BundleDistribution I M F V U) (τ : DualDensityTest I M G W) :
    mapCLM hA T τ = T (precompCLM hA τ) := by
  rw [mapCLM_eq_localOperatorDualCLM, localOperatorDualCLM_apply, precompCLM_eq_mapCLM,
    mapCLM_eq_localOperatorCLM]

/-- The identity bundle map acts as the identity. -/
@[simp]
theorem mapCLM_id
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiniteDimensional ℝ F]
    (hid : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ V x →L[ℝ] V x) x
        (ContinuousLinearMap.id ℝ (V x))))
    (T : BundleDistribution I M F V U) : mapCLM hid T = T := by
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
    (T : BundleDistribution I M F V U) :
    mapCLM hB (mapCLM hA T) = mapCLM (hB.clm_bundle_comp hA) T := by
  refine DFunLike.ext _ _ fun τ ↦ ?_
  simp only [mapCLM_apply]
  congr 1
  ext x
  simp [ContinuousLinearMap.comp_assoc]

/-- Bundle maps that agree at every point act equally on distributional sections. -/
theorem mapCLM_congr {B : ∀ x, V x →L[ℝ] W x}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (B x)))
    (hAB : ∀ x, A x = B x) (T : BundleDistribution I M F V U) : mapCLM hA T = mapCLM hB T := by
  obtain rfl : A = B := funext hAB
  -- Once `A = B`, the smoothness proofs `hA` and `hB` are equal by proof irrelevance.
  rfl

/-- **Linearity over the smooth functions.** If `A = ∑ᵢ gᵢ Bᵢ` for smooth functions `gᵢ` and smooth
sections `Bᵢ` of the hom bundle, then `A T = ∑ᵢ gᵢ (Bᵢ T)`. -/
theorem mapCLM_eq_sum_smulLeftDualCLM {ι : Type*} (s : Finset ι) (g : ι → C^∞⟮I, M; ℝ⟯)
    {B : ι → ∀ x, V x →L[ℝ] W x}
    (hB : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (B i x)))
    (hAB : ∀ x, A x = ∑ i ∈ s, g i x • B i x) (T : BundleDistribution I M F V U) :
    mapCLM hA T = ∑ i ∈ s, smulLeftDualCLM (g i) (mapCLM (hB i) T) := by
  refine DFunLike.ext _ _ fun τ ↦ ?_
  rw [mapCLM_apply, _root_.sum_apply]
  simp only [smulLeftDualCLM_apply, mapCLM_apply, ← map_sum]
  congr 1
  ext x
  simp [hAB, ContinuousLinearMap.comp_finsetSum]

/-- **Linearity over the smooth functions, one term.** If `A = g B` for a smooth function `g` and a
smooth section `B` of the hom bundle, then `A T = g (B T)`. -/
theorem mapCLM_eq_smulLeftDualCLM (g : C^∞⟮I, M; ℝ⟯) {B : ∀ x, V x →L[ℝ] W x}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (B x)))
    (hAB : ∀ x, A x = g x • B x) (T : BundleDistribution I M F V U) :
    mapCLM hA T = smulLeftDualCLM g (mapCLM hB T) := by
  refine DFunLike.ext _ _ fun τ ↦ ?_
  simp only [smulLeftDualCLM_apply, mapCLM_apply]
  congr 1
  ext x
  simp [hAB]

/-- **Bundle maps commute with multiplication by smooth functions**: `A (g T) = g (A T)` for a
smooth function `g`. -/
theorem mapCLM_smulLeftDualCLM (g : C^∞⟮I, M; ℝ⟯) (T : BundleDistribution I M F V U) :
    mapCLM hA (smulLeftDualCLM g T) = smulLeftDualCLM g (mapCLM hA T) := by
  refine DFunLike.ext _ _ fun τ ↦ ?_
  simp only [smulLeftDualCLM_apply, mapCLM_apply]
  congr 1
  ext x
  simp

/-- **Bundle maps commute with linear maps of the values**: composing a distributional section with
a continuous linear map `L` of its values and then acting by `A` is acting by `A` and then composing
with `L`. -/
theorem mapCLM_postcomp {U' : Type} [AddCommGroup U'] [Module ℝ U'] [TopologicalSpace U']
    [IsTopologicalAddGroup U'] [ContinuousConstSMul ℝ U'] (L : U →L[ℝ] U')
    (T : BundleDistribution I M F V U) :
    mapCLM hA (L.postcompCompactConvergenceCLM _ T) =
      L.postcompCompactConvergenceCLM _ (mapCLM hA T) := by
  ext τ
  simp only [mapCLM_apply, ContinuousLinearMap.postcompCompactConvergenceCLM_apply_apply]

/-- **Bundle maps commute with scalars acting on the values**: `A (c T) = c (A T)`, for instance for
complex numbers `c` acting on complex-valued distributional sections. For real `c` this is
`map_smul`. -/
@[simp]
theorem mapCLM_smul {R : Type*} [Monoid R] [DistribMulAction R U] [SMulCommClass ℝ R U]
    [ContinuousConstSMul R U] (c : R) (T : BundleDistribution I M F V U) :
    mapCLM hA (c • T) = c • mapCLM hA T := by
  ext τ
  simp only [mapCLM_apply, _root_.smul_apply]

/-- On the distribution of a locally integrable section `u` of `V`, the action of `A` is the
distribution of the section `x ↦ A x (u x)` of `W`. -/
theorem mapCLM_ofSection [MeasurableSpace E] [BorelSpace E] [SigmaCompactSpace M]
    {u : (x : M) → V x} (hu : LocallyIntegrableSection I F u) :
    mapCLM hA (ofSection I F u) = ofSection I G fun x ↦ A x (u x) := by
  refine DFunLike.ext _ _ fun τ ↦ ?_
  rw [mapCLM_apply, ofSection_apply hu, ofSection_apply (hu.clm_bundle_apply hA.continuous)]
  congr 1
  ext x
  simp

/-- The contraction of a smooth section `u` of `V`, viewed as a distributional section, with a
smooth covector field `α` is the distribution of the smooth function `α (u)`
(`TauCeti.contractSection`). -/
theorem mapCLM_ofSection_eq_ofSection_contractSection [MeasurableSpace E] [BorelSpace E]
    [SigmaCompactSpace M] {α : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (α x)))
    (u : Cₛ^∞⟮I; F, V⟯) :
    mapCLM hα (ofSection I F u) = ofSection I ℝ (W := Trivial M ℝ) (contractSection hα u) :=
  (mapCLM_ofSection hα (u.contMDiff.continuous.locallyIntegrableSection I)).trans
    (congrArg _ (funext fun x ↦ (contractSection_apply hα u x).symm))

end BundleDistribution

end TauCeti
