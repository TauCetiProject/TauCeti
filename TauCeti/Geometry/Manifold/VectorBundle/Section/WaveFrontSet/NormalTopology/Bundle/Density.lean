/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Density
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap.Ext

/-!
# Bundle-valued distribution densities with wave front set in a cone, and their normal topology

Let `V → M` be a smooth real vector bundle of finite rank over a manifold without boundary
modelled on a finite-dimensional real inner product space, and let `𝕜` be a field between `ℝ` and
`ℂ`. The continuous real-linear functionals with values in `𝕜` on the tests
`TauCeti.BundleTest I F V` of `V`, the compactly supported smooth sections, are for `V = B*` the
`𝕜`-valued distribution densities on `M` with values in `B`, that is, in `B ⊗_ℝ 𝕜`: in `B` itself
for `𝕜 = ℝ`, and in its complexification for `𝕜 = ℂ`. In the same way the `𝕜`-valued scalar
distribution densities are the functionals on the compactly supported smooth functions. These are
the objects that are pushed forward along smooth maps with values in a pullback bundle
(`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM`, `TauCeti.BundleTest.Pullback.pushforward`).
This file defines Hörmander's space `𝓓'_Γ` of these functionals with wave front set in a set `Γ` of
covectors (`TauCeti.BundleTest.BundleDensityWaveFrontSpace F V 𝕜 Γ`), with its *normal topology*.

A smooth section `s` of `V` multiplies compactly supported smooth functions `φ` into tests `φ s` of
`V` (`TauCeti.BundleTest.smulSectionCLM`), so it contracts a functional `T` on the tests of `V` to
the scalar distribution density `⟨T, s⟩ : φ ↦ T (φ s)` (`TauCeti.BundleTest.smulSectionDualCLM`).
The wave front set of the contraction lies in that of `T`
(`TauCeti.BundleTest.waveFrontSet_smulSectionDualCLM_subset`), and a functional is determined by
its contractions (`TauCeti.BundleTest.eq_of_forall_smulSectionCLM_eq`). The normal topology of
`𝓓'_Γ` is the coarsest topology for which all these contractions are continuous into the space
`𝓓'_Γ(M)` of scalar distribution densities with its normal topology
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.contractCLM`): a net converges exactly when all its
contractions converge (`TauCeti.BundleTest.BundleDensityWaveFrontSpace.tendsto_nhds_iff`). The
contractions replace the components in local frames of Hörmander's definition: for a cut-off frame
`(eⱼ)` near a point, the contractions with the `eⱼ` are the components of `T` there, and near that
point a section `s` is `∑ⱼ sʲ eⱼ` with smooth coefficients, so `⟨T, s⟩` is `∑ⱼ sʲ ⟨T, eⱼ⟩` there.
It is the same construction as for the distributional sections of `V`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace`), whose tests carry an extra density factor.

A smooth bundle map `ϕ : V → W` gives a continuous linear map `T ↦ T ∘ ϕ` from `𝓓'_Γ(M; W)` to
`𝓓'_Γ(M; V)`, for every `Γ` (`TauCeti.BundleTest.BundleDensityWaveFrontSpace.precompMapCLM`):
contracting `T ∘ ϕ` with `s` is contracting `T` with the smooth section `ϕ s`. The construction
follows that of `TauCeti.BundleDistribution.BundleWaveFrontSpace.mapCLM`, the action of a smooth
bundle map on distributional sections.

## Main declarations

* `TauCeti.BundleTest.BundleDensityWaveFrontSpace F V 𝕜 Γ`: the space `𝓓'_Γ` of functionals on the
  tests of `V` with wave front set in `Γ`, with its normal topology.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.contractCLM`: the contraction with a smooth
  section, a continuous linear map into `𝓓'_Γ(M)`.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.continuous_iff`,
  `TauCeti.BundleTest.BundleDensityWaveFrontSpace.tendsto_nhds_iff`: continuity and convergence
  are those of the contractions.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.continuous_of_forall_exists_isVanishingOn_sub`:
  continuity into `𝓓'_Γ` is local on `M`.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.supportedIn`: the members of `𝓓'_Γ` supported
  in a set.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.precompMapCLM`: precomposition with a smooth
  bundle map, with `TauCeti.BundleTest.BundleDensityWaveFrontSpace.precompMapCLM_id` and
  `TauCeti.BundleTest.BundleDensityWaveFrontSpace.precompMapCLM_precompMapCLM`.
* `TauCeti.BundleTest.BundleDensityWaveFrontSpace.precompMapSupportedInCLM`: the same map on the
  functionals supported in a fixed set.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities on manifolds, with values in vector bundles)
  and §8.2 (the space `𝓓'_Γ`, Definition 8.2.2, and its definition on manifolds and for vector
  bundles through local coordinates and trivializations).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology).
-/

public section

noncomputable section

open Bundle Filter Set Function TopologicalSpace
open scoped Manifold ContDiff Topology CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-! ### The space `𝓓'_Γ` of bundle-valued distribution densities -/

variable (F V 𝕜) in
/-- **Hörmander's space `𝓓'_Γ`** of the continuous real-linear functionals on the tests of `V`, with
values in `𝕜`, whose wave front set lies in `Γ`, with the *normal topology*: the coarsest topology
for which the contractions with the smooth sections of `V` are continuous into the space `𝓓'_Γ(M)`
of scalar distribution densities with its normal topology
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.contractCLM`). For `V = B*` these are the
`𝕜`-valued distribution densities with values in `B`, that is, in `B ⊗_ℝ 𝕜`, whose wave front set
lies in `Γ`. -/
def BundleDensityWaveFrontSpace (Γ : Set (CotangentBundle I M)) : Type _ :=
  waveFrontSubmodule I F V 𝕜 Γ

namespace BundleDensityWaveFrontSpace

variable {Γ Γ' : Set (CotangentBundle I M)}

instance : AddCommGroup (BundleDensityWaveFrontSpace F V 𝕜 Γ) :=
  inferInstanceAs (AddCommGroup (waveFrontSubmodule I F V 𝕜 Γ))

/-- `𝓓'_Γ` is a vector space over the field of values `𝕜`, and over any smaller field of scalars
`S`, in particular over `ℝ`. -/
instance {S : Type*} [Semiring S] [SMul S 𝕜] [Module S (BundleTest I F V →L_c[ℝ] 𝕜)]
    [IsScalarTower S 𝕜 (BundleTest I F V →L_c[ℝ] 𝕜)] :
    Module S (BundleDensityWaveFrontSpace F V 𝕜 Γ) :=
  inferInstanceAs (Module S (waveFrontSubmodule I F V 𝕜 Γ))

/-- The scalar actions of `ℝ` and of the field of values `𝕜` on `𝓓'_Γ` are compatible. -/
instance : IsScalarTower ℝ 𝕜 (BundleDensityWaveFrontSpace F V 𝕜 Γ) :=
  inferInstanceAs (IsScalarTower ℝ 𝕜 (waveFrontSubmodule I F V 𝕜 Γ))

/-- The underlying functional of an element of `𝓓'_Γ`. -/
def toFunctional : BundleDensityWaveFrontSpace F V 𝕜 Γ →ₗ[𝕜] BundleTest I F V →L_c[ℝ] 𝕜 :=
  (waveFrontSubmodule I F V 𝕜 Γ).subtype

@[simp]
theorem toFunctional_smul {S : Type*} [Semiring S] [SMul S 𝕜]
    [Module S (BundleTest I F V →L_c[ℝ] 𝕜)] [IsScalarTower S 𝕜 (BundleTest I F V →L_c[ℝ] 𝕜)]
    (a : S) (u : BundleDensityWaveFrontSpace F V 𝕜 Γ) :
    (a • u).toFunctional = a • u.toFunctional :=
  (rfl)

theorem toFunctional_injective :
    Injective (toFunctional : BundleDensityWaveFrontSpace F V 𝕜 Γ → _) :=
  Subtype.val_injective

@[ext]
theorem ext {u v : BundleDensityWaveFrontSpace F V 𝕜 Γ} (h : u.toFunctional = v.toFunctional) :
    u = v :=
  toFunctional_injective h

/-- The wave front set of an element of `𝓓'_Γ` lies in `Γ`. -/
theorem waveFrontSet_toFunctional_subset (u : BundleDensityWaveFrontSpace F V 𝕜 Γ) :
    waveFrontSet I u.toFunctional ⊆ Γ :=
  mem_waveFrontSubmodule.1 u.property

/-- A functional on the tests of `V` with wave front set in `Γ` as an element of `𝓓'_Γ`. -/
def mk (T : BundleTest I F V →L_c[ℝ] 𝕜) (hT : waveFrontSet I T ⊆ Γ) :
    BundleDensityWaveFrontSpace F V 𝕜 Γ :=
  ⟨T, mem_waveFrontSubmodule.2 hT⟩

@[simp]
theorem toFunctional_mk (T : BundleTest I F V →L_c[ℝ] 𝕜) (hT : waveFrontSet I T ⊆ Γ) :
    (mk T hT).toFunctional = T :=
  (rfl)

@[simp]
theorem mk_toFunctional (u : BundleDensityWaveFrontSpace F V 𝕜 Γ) :
    mk u.toFunctional u.waveFrontSet_toFunctional_subset = u :=
  (rfl)

/-- The functionals in `𝓓'_Γ` are those with wave front set in `Γ`. -/
theorem range_toFunctional :
    LinearMap.range (toFunctional : BundleDensityWaveFrontSpace F V 𝕜 Γ →ₗ[𝕜] _) =
      waveFrontSubmodule I F V 𝕜 Γ :=
  Submodule.range_subtype _

/-! ### Contractions and the normal topology -/

section Topology

variable [LindelofSpace M]

/-- The contraction with a smooth section `s` of `V`, as a linear map into `𝓓'_Γ(M)`. Its
continuous version for the normal topology is
`TauCeti.BundleTest.BundleDensityWaveFrontSpace.contractCLM`. -/
def contractₗ (s : Cₛ^∞⟮I; F, V⟯) :
    BundleDensityWaveFrontSpace F V 𝕜 Γ →ₗ[𝕜] DensityWaveFrontSpace 𝕜 Γ where
  toFun u := ChartWaveFrontSpace.mk (smulSectionDualCLM s u.toFunctional)
    ((waveFrontSet_smulSectionDualCLM_subset s _).trans u.waveFrontSet_toFunctional_subset)
  map_add' u v := ChartWaveFrontSpace.ext (by simp)
  map_smul' a u := ChartWaveFrontSpace.ext (by simp)

/-- The **normal topology** on `𝓓'_Γ`: the coarsest topology for which the contractions with the
smooth sections of `V` are continuous for the normal topology of `𝓓'_Γ(M)`. -/
instance instTopologicalSpace : TopologicalSpace (BundleDensityWaveFrontSpace F V 𝕜 Γ) :=
  ⨅ s : Cₛ^∞⟮I; F, V⟯, .induced (contractₗ (Γ := Γ) s) inferInstance

/-- The **contraction** `⟨T, s⟩ : φ ↦ T (φ s)` with a smooth section `s` of `V`, a continuous
linear map from `𝓓'_Γ` to the space `𝓓'_Γ(M)` of scalar distribution densities. -/
def contractCLM (s : Cₛ^∞⟮I; F, V⟯) :
    BundleDensityWaveFrontSpace F V 𝕜 Γ →L[𝕜] DensityWaveFrontSpace 𝕜 Γ :=
  ⟨contractₗ s, continuous_iInf_dom (i := s) continuous_induced_dom⟩

-- Not `@[simp]`: it would rewrite the left-hand side of
-- `TauCeti.BundleTest.BundleDensityWaveFrontSpace.toFunctional_contractCLM`.
/-- The contraction `contractCLM s` is the linear map `contractₗ s` that defines the normal
topology. -/
theorem coe_contractCLM (s : Cₛ^∞⟮I; F, V⟯) :
    ⇑(contractCLM (𝕜 := 𝕜) (Γ := Γ) s) = contractₗ s :=
  (rfl)

@[simp]
theorem toFunctional_contractCLM (s : Cₛ^∞⟮I; F, V⟯) (u : BundleDensityWaveFrontSpace F V 𝕜 Γ) :
    (contractCLM s u).toFunctional = smulSectionDualCLM s u.toFunctional :=
  (rfl)

/-- **Continuity into `𝓓'_Γ`** is continuity of all the contractions with smooth sections of
`V`. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X]
    {f : X → BundleDensityWaveFrontSpace F V 𝕜 Γ} :
    Continuous f ↔ ∀ s : Cₛ^∞⟮I; F, V⟯, Continuous fun a ↦ contractCLM s (f a) := by
  simp only [continuous_iInf_rng, continuous_induced_rng, coe_contractCLM, Function.comp_def]

/-- **Continuity into `𝓓'_Γ` is local on `M`.** A map `f` into the space `𝓓'_Γ` of functionals on
the tests of `V` is continuous when, near every point of `M`, it differs from a continuous map `g`
by functionals which vanish on a fixed neighbourhood of that point. -/
theorem continuous_of_forall_exists_isVanishingOn_sub {X : Type*} [TopologicalSpace X]
    {f : X → BundleDensityWaveFrontSpace F V 𝕜 Γ}
    (h : ∀ x : M, ∃ O ∈ 𝓝 x, ∃ g : X → BundleDensityWaveFrontSpace F V 𝕜 Γ, Continuous g ∧
      ∀ a, IsVanishingOn ⇑((f a).toFunctional - (g a).toFunctional) O) : Continuous f :=
  continuous_iff.2 fun s ↦ DensityWaveFrontSpace.continuous_of_forall_exists_isVanishingOn_sub
    fun x ↦ by
      obtain ⟨O, hO, g, hg, hfg⟩ := h x
      refine ⟨O, hO, fun a ↦ contractCLM s (g a), (contractCLM s).continuous.comp hg,
        fun a ↦ isVanishingOn_iff.2 fun φ hφ ↦ ?_⟩
      rw [toFunctional_contractCLM, toFunctional_contractCLM, ← map_sub, smulSectionDualCLM_apply]
      exact isVanishingOn_iff.1 (hfg a) _ ((closure_smulSectionCLM_ne_zero_subset s φ).trans hφ)

/-- **Convergence in `𝓓'_Γ`** is convergence of all the contractions with smooth sections of `V`,
in the normal topology of `𝓓'_Γ(M)`. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → BundleDensityWaveFrontSpace F V 𝕜 Γ}
    {u : BundleDensityWaveFrontSpace F V 𝕜 Γ} :
    Tendsto f l (𝓝 u) ↔ ∀ s : Cₛ^∞⟮I; F, V⟯,
      Tendsto (fun i ↦ contractCLM s (f i)) l (𝓝 (contractCLM s u)) := by
  simp only [nhds_iInf, tendsto_iInf, nhds_induced, tendsto_comap_iff, coe_contractCLM,
    Function.comp_def]

instance : IsTopologicalAddGroup (BundleDensityWaveFrontSpace F V 𝕜 Γ) :=
  isTopologicalAddGroup_iInf fun s ↦ isTopologicalAddGroup_induced (contractₗ (Γ := Γ) s)

/-- `𝓓'_Γ` is a topological vector space over the field of values `𝕜`. -/
instance : ContinuousSMul 𝕜 (BundleDensityWaveFrontSpace F V 𝕜 Γ) :=
  continuousSMul_iInf fun s ↦ continuousSMul_induced (contractₗ (Γ := Γ) s)

/-- `𝓓'_Γ` is also a real topological vector space. -/
instance : ContinuousSMul ℝ (BundleDensityWaveFrontSpace F V 𝕜 Γ) :=
  continuousSMul_iInf fun s ↦ continuousSMul_induced ((contractₗ (Γ := Γ) s).restrictScalars ℝ)

/-- A functional on the tests of `V` is determined by its contractions, so `𝓓'_Γ` is Hausdorff. -/
instance : T2Space (BundleDensityWaveFrontSpace F V 𝕜 Γ) := by
  refine .of_injective_continuous (f := fun u (s : Cₛ^∞⟮I; F, V⟯) ↦ contractCLM (Γ := Γ) s u)
    (fun u v huv ↦ ext (eq_of_forall_smulSectionCLM_eq fun s φ ↦ ?_))
    (continuous_pi fun s ↦ (contractCLM s).continuous)
  have h := congrArg ChartWaveFrontSpace.toFunctional (congrFun huv s)
  simpa only [toFunctional_contractCLM, smulSectionDualCLM_apply] using DFunLike.congr_fun h φ

/-- The inclusion `𝓓'_Γ → 𝓓'_Γ'` for `Γ ⊆ Γ'`, a continuous linear map. -/
def inclusionCLM (h : Γ ⊆ Γ') :
    BundleDensityWaveFrontSpace F V 𝕜 Γ →L[𝕜] BundleDensityWaveFrontSpace F V 𝕜 Γ' where
  toFun u := mk u.toFunctional (u.waveFrontSet_toFunctional_subset.trans h)
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  cont := continuous_iff.2 fun s ↦
    (ChartWaveFrontSpace.inclusionCLM h ∘L contractCLM s).continuous.congr fun u ↦
      ChartWaveFrontSpace.ext (by simp)

@[simp]
theorem toFunctional_inclusionCLM (h : Γ ⊆ Γ') (u : BundleDensityWaveFrontSpace F V 𝕜 Γ) :
    (inclusionCLM h u).toFunctional = u.toFunctional :=
  (rfl)

end Topology

/-! ### Members supported in a set -/

variable (F V 𝕜 Γ) in
/-- The members of `𝓓'_Γ` supported in a set `C`, as a submodule. With the subspace topology, this
is the carrier on which the pushforward along a map proper on `C` is continuous
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace.pushforwardCLM`). -/
def supportedIn (C : Set M) : Submodule 𝕜 (BundleDensityWaveFrontSpace F V 𝕜 Γ) where
  carrier := {u | dsupport ⇑u.toFunctional ⊆ C}
  add_mem' {u v} hu hv := by
    simp only [mem_ofPred_eq, map_add]
    exact (dsupport_add_subset _ _).trans (union_subset hu hv)
  zero_mem' := by simp [dsupport_zero]
  smul_mem' a u hu := by
    simp only [mem_ofPred_eq, map_smul]
    exact (dsupport_smul_subset a _).trans hu

@[simp]
theorem mem_supportedIn {C : Set M} {u : BundleDensityWaveFrontSpace F V 𝕜 Γ} :
    u ∈ supportedIn F V 𝕜 Γ C ↔ dsupport ⇑u.toFunctional ⊆ C :=
  Iff.rfl

/-! ### Precomposition with a smooth bundle map -/

section Precomp

variable [LindelofSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {C : Set M}
  (ϕ : ∀ x, V x →ₗ[ℝ] W x)
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F V ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G W)))

/-- **Precomposition with a smooth bundle map is continuous in the normal topology.** For a smooth
bundle map `ϕ` from `V` to `W`, the map `T ↦ T ∘ ϕ` is a continuous linear map from the
functionals on the tests of `W` with wave front set in `Γ` to those on the tests of `V`. The set
`Γ` is arbitrary. For `V = B₂*`, `W = B₁*` and `ϕ x τ = τ ∘ A x` this is the action of a smooth
bundle map `A` from `B₁` to `B₂` on the distribution densities with values in `B₁`. -/
def precompMapCLM :
    BundleDensityWaveFrontSpace G W 𝕜 Γ →L[𝕜] BundleDensityWaveFrontSpace F V 𝕜 Γ where
  toFun u := mk ((mapCLM ϕ hϕ).precompCompactConvergenceCLM 𝕜 u.toFunctional) <| by
    -- `T ∘ ϕ` is the transpose of the local operator `s ↦ ϕ s` on smooth sections.
    have h : (mapCLM ϕ hϕ).precompCompactConvergenceCLM 𝕜 u.toFunctional =
        localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
          ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) u.toFunctional := by
      ext s
      rw [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply, localOperatorDualCLM_apply,
        mapCLM_eq_localOperatorCLM]
    rw [h]
    exact (waveFrontSet_localOperatorDualCLM_mapLinearMap_subset hϕ _).trans
      u.waveFrontSet_toFunctional_subset
  map_add' u v := ext (by simp only [map_add, toFunctional_mk])
  map_smul' a u := ext (by
    simp only [map_smul, ContinuousLinearMap.precompCompactConvergenceCLM_smul, toFunctional_mk,
      RingHom.id_apply])
  cont := continuous_iff.2 fun s ↦
    (contractCLM (ContMDiffSection.mapLinearMap ϕ hϕ s)).continuous.congr fun u ↦
      ChartWaveFrontSpace.ext (by
        simp only [toFunctional_contractCLM, toFunctional_mk,
          smulSectionDualCLM_precompCompactConvergenceCLM_mapCLM])

/-- The functional underlying `precompMapCLM ϕ hϕ u` is `T ∘ ϕ`, for the functional `T` of `u`. -/
@[simp]
theorem toFunctional_precompMapCLM (u : BundleDensityWaveFrontSpace G W 𝕜 Γ) :
    (precompMapCLM ϕ hϕ u).toFunctional =
      (mapCLM ϕ hϕ).precompCompactConvergenceCLM 𝕜 u.toFunctional :=
  (rfl)

/-- **Contracting `T ∘ ϕ` with a section** `s` of `V` is contracting `T` with the section `ϕ s` of
`W`. -/
theorem contractCLM_precompMapCLM (s : Cₛ^∞⟮I; F, V⟯)
    (u : BundleDensityWaveFrontSpace G W 𝕜 Γ) :
    contractCLM s (precompMapCLM ϕ hϕ u) =
      contractCLM (ContMDiffSection.mapLinearMap ϕ hϕ s) u :=
  ChartWaveFrontSpace.ext (by
    simp only [toFunctional_contractCLM, toFunctional_precompMapCLM,
      smulSectionDualCLM_precompCompactConvergenceCLM_mapCLM])

/-- Precomposition with a bundle map commutes with the inclusions `𝓓'_Γ → 𝓓'_Γ'` for `Γ ⊆ Γ'`. -/
theorem precompMapCLM_inclusionCLM (h : Γ ⊆ Γ') (u : BundleDensityWaveFrontSpace G W 𝕜 Γ) :
    precompMapCLM ϕ hϕ (inclusionCLM h u) = inclusionCLM h (precompMapCLM ϕ hϕ u) :=
  ext (by simp only [toFunctional_precompMapCLM, toFunctional_inclusionCLM])

/-- Precomposition with the identity bundle map is the identity. -/
@[simp]
theorem precompMapCLM_id (u : BundleDensityWaveFrontSpace F V 𝕜 Γ) :
    precompMapCLM (fun x ↦ (LinearMap.id : V x →ₗ[ℝ] V x)) contMDiff_id u = u := by
  refine ext ?_
  ext s
  rw [toFunctional_precompMapCLM, ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply,
    mapCLM_id]

/-- Precomposing with `ψ` and then with `ϕ` is precomposing with the family `x ↦ ψ x ∘ ϕ x`. -/
theorem precompMapCLM_precompMapCLM {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    [FiniteDimensional ℝ F₃] {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)]
    [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
    [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃] [ContMDiffVectorBundle ∞ F₃ V₃ I]
    (ψ : ∀ x, W x →ₗ[ℝ] V₃ x)
    (hψ : ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, F₃)) ∞
      (fun p : TotalSpace G W ↦ (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace F₃ V₃)))
    (u : BundleDensityWaveFrontSpace F₃ V₃ 𝕜 Γ) :
    precompMapCLM ϕ hϕ (precompMapCLM ψ hψ u) =
      precompMapCLM (fun x ↦ (ψ x).comp (ϕ x)) (hψ.comp hϕ) u := by
  refine ext ?_
  ext s
  simp only [toFunctional_precompMapCLM,
    ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]
  exact congrArg _ (mapCLM_mapCLM ϕ hϕ ψ hψ s)

/-- Precomposition with a smooth bundle map `ϕ` from `V` to `W`, as a continuous linear map
between the functionals of `𝓓'_Γ` supported in a fixed set `C`: the support of `T ∘ ϕ` lies in that
of `T`. -/
def precompMapSupportedInCLM :
    supportedIn G W 𝕜 Γ C →L[𝕜] supportedIn F V 𝕜 Γ C :=
  (precompMapCLM ϕ hϕ).restrict fun u hu ↦ mem_supportedIn.2 <| by
    rw [toFunctional_precompMapCLM]
    exact (dsupport_precompCompactConvergenceCLM_mapCLM_subset ϕ hϕ _).trans (mem_supportedIn.1 hu)

@[simp]
theorem coe_precompMapSupportedInCLM (u : supportedIn G W 𝕜 Γ C) :
    (precompMapSupportedInCLM ϕ hϕ u : BundleDensityWaveFrontSpace F V 𝕜 Γ) =
      precompMapCLM ϕ hϕ u :=
  (rfl)

end Precomp

end BundleDensityWaveFrontSpace

end TauCeti.BundleTest
