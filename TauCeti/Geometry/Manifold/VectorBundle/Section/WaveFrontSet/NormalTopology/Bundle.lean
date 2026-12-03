/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.SmulLeft
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Gluing
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Distributional sections of a bundle with wave front set in a cone, and their normal topology

Let `V → M` be a smooth real vector bundle of finite rank over a manifold without boundary
modelled on a finite-dimensional real inner product space, and let `Γ` be a set of covectors of
`M`, typically a closed cone of nonzero covectors. This file defines Hörmander's space `𝓓'_Γ(M; V)`
of the distributional sections of `V` whose wave front set lies in `Γ`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace F V Γ`), with its *normal topology*.

A smooth section `ε` of the dual `V* = Hom(V, ℝ)` contracts a distributional section `T` of `V` to
the scalar distribution `⟨T, ε⟩` (`TauCeti.BundleDistribution.mapCLM`), whose wave front set lies
in that of `T` (`TauCeti.BundleDistribution.waveFrontSet_mapCLM_subset`), hence in `Γ`. The normal
topology of `𝓓'_Γ(M; V)` is the coarsest topology for which all these contractions are continuous
into the space `𝓓'_Γ(M)` of scalar distributions with its normal topology
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.contractCLM`): a net converges in `𝓓'_Γ(M; V)`
exactly when all its contractions converge in `𝓓'_Γ(M)`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.tendsto_nhds_iff`).

This is a frame-free form of Hörmander's definition through local trivializations. In a local
frame `(eⱼ)` with dual frame `(εʲ)`, the components of `T` are the contractions `⟨T, εʲ⟩`;
conversely a contraction is, locally, the combination `∑ⱼ ε(eⱼ) ⟨T, εʲ⟩` of the components with
smooth coefficients, and multiplication by smooth functions is continuous on
`𝓓'_Γ(M)` (`TauCeti.BundleDistribution.ScalarWaveFrontSpace.smulLeftCLM`). On the trivial line
bundle, the contraction with the identity is the scalar distribution itself and every other
contraction is a smooth multiple of it, so `𝓓'_Γ(M; ℝ)` is `𝓓'_Γ(M)`
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.trivialEquiv`).

A distributional section is determined by its contractions
(`TauCeti.BundleDistribution.eq_of_forall_mapCLM_eq`): near each point, a dual-density test `τ` is
`∑ⱼ τ(eⱼ) εʲ` in a cut-off frame. Hence `𝓓'_Γ(M; V)` is Hausdorff. Smooth bundle maps
`A : V → W` act continuously (`TauCeti.BundleDistribution.BundleWaveFrontSpace.mapCLM`), since
`⟨A T, ε⟩ = ⟨T, ε ∘ A⟩`.

## Main declarations

* `TauCeti.BundleDistribution.eq_of_forall_mapCLM_eq`: a distributional section of `V` is
  determined by its contractions with the smooth sections of `V*`.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace F V Γ`: the space `𝓓'_Γ(M; V)` with its normal
  topology.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.contractCLM`: the contraction with a smooth
  section of `V*`, a continuous linear map `𝓓'_Γ(M; V) → 𝓓'_Γ(M)`.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_iff`,
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.tendsto_nhds_iff`: continuity and convergence
  are those of the contractions.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.inclusionCLM`: the inclusion
  `𝓓'_Γ(M; V) → 𝓓'_Γ'(M; V)` for `Γ ⊆ Γ'`.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.mapCLM`: smooth bundle maps act continuously.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.trivialEquiv`: on the trivial line bundle,
  `𝓓'_Γ(M; ℝ) ≃ 𝓓'_Γ(M)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributional sections of vector bundles) and §8.2 (the space `𝓓'_Γ`,
  Definition 8.2.2, and its definition on manifolds and for vector bundles through local
  coordinates and trivializations).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology).
-/

public section

noncomputable section

open Bundle Filter Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-! ### Distributional sections are determined by their contractions -/

section Ext

variable [LindelofSpace M] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

/-- **Expansion of a dual-density test in a cut-off frame.** Where the cutoff `ψ` of a cut-off frame
`eⱼ = ψ t⁻¹ bⱼ` with dual frame `εʲ = ψ bⱼ* ∘ t` is `1`, a dual-density test `τ` of `V` is
`∑ⱼ τ(eⱼ) εʲ`. -/
private theorem sum_precompCLM_cutoffDualFrame_toSpanSingletonSection {y : M}
    {ψ : C^∞⟮I, M; ℝ⟯} (hψ : tsupport ψ ⊆ (trivializationAt F V y).baseSet)
    (τ : DualDensityTest I M F V) (hτ : ∀ x, τ x ≠ 0 → ψ x = 1) :
    ∑ j, BundleTest.precompCLM (W := Trivial M ℝ)
        ((trivializationAt F V y).contMDiff_cutoffDualFrame hψ
          (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord j)))
        (BundleTest.precompCLM (contMDiff_toSpanSingletonSection
          ((trivializationAt F V y).cutoffFrameSection ψ hψ (Module.finBasis ℝ F j))) τ) = τ := by
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [BundleTest.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [BundleTest.precompCLM_apply, ContinuousLinearMap.comp_apply,
    toSpanSingletonSection_apply]
  rw [← map_sum, (trivializationAt F V y).sum_cutoffDualFrame_smul_cutoffFrameSection
    (Module.finBasis ℝ F) hψ x v]
  by_cases hx : τ x = 0
  · rw [hx, zero_apply, zero_apply]
  · rw [hτ x hx, one_pow, one_smul]

/-- **A distributional section is determined by its contractions** with the smooth sections of the
dual bundle `V* = Hom(V, ℝ)`. -/
theorem eq_of_forall_mapCLM_eq {S T : BundleDistribution I M F V}
    (h : ∀ (ε : ∀ x, V x →L[ℝ] Trivial M ℝ x)
      (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))),
      mapCLM hε S = mapCLM hε T) :
    S = T := by
  -- Around each point `y`, a cutoff `ψ y` supported in the base set of the trivialization at `y`
  -- and equal to `1` near `y`.
  have hex (y : M) := ContMDiffMap.exists_tsupport_subset_eventually_eq_one (I := I) (n := ∞)
    ((trivializationAt F V y).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V y))
  choose ψ hψ hψ1 using hex
  refine BundleTest.eq_of_forall_tsupport_subset
    (U := fun y ↦ ⟨interior {x | ψ y x = 1}, isOpen_interior⟩)
    (top_le_iff.1 fun y _ ↦ Opens.mem_iSup.2 ⟨y, mem_interior_iff_mem_nhds.2 (hψ1 y)⟩)
    fun y τ hτ ↦ ?_
  have hτ1 : ∀ x, τ x ≠ 0 → ψ y x = 1 := fun x hx ↦ interior_subset (hτ (subset_closure hx))
  rw [← sum_precompCLM_cutoffDualFrame_toSpanSingletonSection (hψ y) τ hτ1, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- Each term is the contraction of `S` with a dual frame section, evaluated at a test.
  have hj := DFunLike.congr_fun (h _ ((trivializationAt F V y).contMDiff_cutoffDualFrame (hψ y)
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord j))))
    (BundleTest.precompCLM (contMDiff_toSpanSingletonSection
      ((trivializationAt F V y).cutoffFrameSection (ψ y) (hψ y) (Module.finBasis ℝ F j))) τ)
  rwa [mapCLM_apply, mapCLM_apply] at hj

end Ext

/-! ### The space `𝓓'_Γ(M; V)` -/

variable (F V) in
/-- The distributional sections of `V` whose wave front set lies in `Γ`, as a submodule of the
distributional sections. -/
def bundleWaveFrontSubmodule (Γ : Set (CotangentBundle I M)) :
    Submodule ℝ (BundleDistribution I M F V) where
  carrier := {T | BundleTest.waveFrontSet I T ⊆ Γ}
  add_mem' {S T} hS hT := (BundleTest.waveFrontSet_add_subset S T).trans (union_subset hS hT)
  zero_mem' := by simp
  smul_mem' a T hT := (BundleTest.waveFrontSet_smul_subset a T).trans hT

@[simp]
theorem mem_bundleWaveFrontSubmodule {Γ : Set (CotangentBundle I M)}
    {T : BundleDistribution I M F V} :
    T ∈ bundleWaveFrontSubmodule F V Γ ↔ BundleTest.waveFrontSet I T ⊆ Γ :=
  Iff.rfl

variable (F V) in
/-- **Hörmander's space `𝓓'_Γ(M; V)`** of the distributional sections of `V` whose wave front set
lies in `Γ`, with the *normal topology*: the coarsest topology for which the contractions with the
smooth sections of `V*` are continuous into the space `𝓓'_Γ(M)` of scalar distributions with its
normal topology (`TauCeti.BundleDistribution.BundleWaveFrontSpace.contractCLM`). -/
def BundleWaveFrontSpace (Γ : Set (CotangentBundle I M)) : Type _ :=
  bundleWaveFrontSubmodule F V Γ

namespace BundleWaveFrontSpace

variable {Γ Γ' : Set (CotangentBundle I M)}

instance : AddCommGroup (BundleWaveFrontSpace F V Γ) :=
  inferInstanceAs (AddCommGroup (bundleWaveFrontSubmodule F V Γ))

instance : Module ℝ (BundleWaveFrontSpace F V Γ) :=
  inferInstanceAs (Module ℝ (bundleWaveFrontSubmodule F V Γ))

/-- The underlying distributional section of an element of `𝓓'_Γ(M; V)`. -/
def toBundleDistribution : BundleWaveFrontSpace F V Γ →ₗ[ℝ] BundleDistribution I M F V :=
  (bundleWaveFrontSubmodule F V Γ).subtype

theorem toBundleDistribution_injective :
    Injective (toBundleDistribution : BundleWaveFrontSpace F V Γ → _) :=
  Subtype.val_injective

@[ext]
theorem ext {u v : BundleWaveFrontSpace F V Γ}
    (h : u.toBundleDistribution = v.toBundleDistribution) : u = v :=
  toBundleDistribution_injective h

/-- The wave front set of an element of `𝓓'_Γ(M; V)` lies in `Γ`. -/
theorem waveFrontSet_toBundleDistribution_subset (u : BundleWaveFrontSpace F V Γ) :
    BundleTest.waveFrontSet I u.toBundleDistribution ⊆ Γ :=
  u.property

/-- A distributional section with wave front set in `Γ` as an element of `𝓓'_Γ(M; V)`. -/
def mk (T : BundleDistribution I M F V) (hT : BundleTest.waveFrontSet I T ⊆ Γ) :
    BundleWaveFrontSpace F V Γ :=
  ⟨T, hT⟩

@[simp]
theorem toBundleDistribution_mk (T : BundleDistribution I M F V)
    (hT : BundleTest.waveFrontSet I T ⊆ Γ) : (mk T hT).toBundleDistribution = T :=
  (rfl)

@[simp]
theorem mk_toBundleDistribution (u : BundleWaveFrontSpace F V Γ) :
    mk u.toBundleDistribution u.waveFrontSet_toBundleDistribution_subset = u :=
  (rfl)

/-- The distributional sections in `𝓓'_Γ(M; V)` are those with wave front set in `Γ`. -/
theorem range_toBundleDistribution :
    LinearMap.range (toBundleDistribution : BundleWaveFrontSpace F V Γ →ₗ[ℝ] _) =
      bundleWaveFrontSubmodule F V Γ :=
  Submodule.range_subtype _

/-! ### Contractions and the normal topology -/

section Topology

variable [LindelofSpace M] {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x}

/-- The contraction with a smooth section `ε` of `V*`, as a linear map into `𝓓'_Γ(M)`. Its
continuous version for the normal topology is
`TauCeti.BundleDistribution.BundleWaveFrontSpace.contractCLM`. -/
def contractₗ
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))) :
    BundleWaveFrontSpace F V Γ →ₗ[ℝ] ScalarWaveFrontSpace Γ where
  toFun u := ScalarWaveFrontSpace.mk (BundleDistribution.mapCLM hε u.toBundleDistribution)
    ((waveFrontSet_mapCLM_subset hε _).trans u.waveFrontSet_toBundleDistribution_subset)
  map_add' u v := ScalarWaveFrontSpace.ext (by simp)
  map_smul' a u := ScalarWaveFrontSpace.ext (by simp)

/-- The **normal topology** on `𝓓'_Γ(M; V)`: the coarsest topology for which the contractions
with the smooth sections of `V*` are continuous for the normal topology of `𝓓'_Γ(M)`. -/
instance instTopologicalSpace : TopologicalSpace (BundleWaveFrontSpace F V Γ) :=
  ⨅ (ε : ∀ x, V x →L[ℝ] Trivial M ℝ x) (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))),
      .induced (contractₗ (Γ := Γ) hε) inferInstance

/-- The **contraction** `⟨T, ε⟩` with a smooth section `ε` of the dual bundle `V*`, a continuous
linear map from `𝓓'_Γ(M; V)` to the space `𝓓'_Γ(M)` of scalar distributions. -/
def contractCLM
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))) :
    BundleWaveFrontSpace F V Γ →L[ℝ] ScalarWaveFrontSpace Γ :=
  ⟨contractₗ hε, continuous_iInf_dom (i := ε) (continuous_iInf_dom (i := hε)
    continuous_induced_dom)⟩

@[simp]
theorem toBundleDistribution_contractCLM
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (u : BundleWaveFrontSpace F V Γ) :
    (contractCLM hε u).toBundleDistribution =
      BundleDistribution.mapCLM hε u.toBundleDistribution :=
  ScalarWaveFrontSpace.toBundleDistribution_mk _ _

/-- **Continuity into `𝓓'_Γ(M; V)`** is continuity of all the contractions with smooth sections of
`V*`. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → BundleWaveFrontSpace F V Γ} :
    Continuous f ↔ ∀ (ε : ∀ x, V x →L[ℝ] Trivial M ℝ x)
      (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))),
      Continuous fun a ↦ contractCLM hε (f a) :=
  continuous_iInf_rng.trans (forall_congr' fun _ ↦ continuous_iInf_rng.trans
    (forall_congr' fun _ ↦ continuous_induced_rng))

/-- **Convergence in `𝓓'_Γ(M; V)`** is convergence of all the contractions with smooth sections of
`V*`, in the normal topology of `𝓓'_Γ(M)`. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → BundleWaveFrontSpace F V Γ}
    {u : BundleWaveFrontSpace F V Γ} :
    Tendsto f l (𝓝 u) ↔ ∀ (ε : ∀ x, V x →L[ℝ] Trivial M ℝ x)
      (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))),
      Tendsto (fun i ↦ contractCLM hε (f i)) l (𝓝 (contractCLM hε u)) := by
  simp only [nhds_iInf, tendsto_iInf, nhds_induced, tendsto_comap_iff]
  rfl

instance : IsTopologicalAddGroup (BundleWaveFrontSpace F V Γ) :=
  isTopologicalAddGroup_iInf fun _ ↦ isTopologicalAddGroup_iInf fun hε ↦
    isTopologicalAddGroup_induced (contractₗ (Γ := Γ) hε)

/-- A distributional section is determined by its contractions, so `𝓓'_Γ(M; V)` is Hausdorff. -/
instance [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] :
    T2Space (BundleWaveFrontSpace F V Γ) := by
  refine .of_injective_continuous
    (f := fun u (ε : {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x //
      ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))}) ↦
      contractCLM (Γ := Γ) ε.property u) (fun u v huv ↦ ext (eq_of_forall_mapCLM_eq fun ε hε ↦ ?_))
    (continuous_pi fun ε ↦ (contractCLM ε.property).continuous)
  have h := congrArg ScalarWaveFrontSpace.toBundleDistribution (congrFun huv ⟨ε, hε⟩)
  simpa only [toBundleDistribution_contractCLM] using h

/-- The inclusion `𝓓'_Γ(M; V) → 𝓓'_Γ'(M; V)` for `Γ ⊆ Γ'`, a continuous linear map. -/
def inclusionCLM (h : Γ ⊆ Γ') : BundleWaveFrontSpace F V Γ →L[ℝ] BundleWaveFrontSpace F V Γ' where
  toFun u := mk u.toBundleDistribution (u.waveFrontSet_toBundleDistribution_subset.trans h)
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  cont := continuous_iff.2 fun _ hε ↦
    (ScalarWaveFrontSpace.inclusionCLM h ∘L contractCLM hε).continuous.congr fun u ↦
      ScalarWaveFrontSpace.ext (by simp)

@[simp]
theorem toBundleDistribution_inclusionCLM (h : Γ ⊆ Γ') (u : BundleWaveFrontSpace F V Γ) :
    (inclusionCLM h u).toBundleDistribution = u.toBundleDistribution :=
  (rfl)

end Topology

/-! ### Smooth bundle maps -/

section BundleMap

variable [LindelofSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {A : ∀ x, V x →L[ℝ] W x}
  (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (A x)))

/-- A **smooth bundle map** `A : V → W` acts continuously from `𝓓'_Γ(M; V)` to `𝓓'_Γ(M; W)`: it does
not enlarge wave front sets, and the contraction of `A T` with `ε` is the contraction of `T` with
`ε ∘ A`. -/
def mapCLM : BundleWaveFrontSpace F V Γ →L[ℝ] BundleWaveFrontSpace G W Γ where
  toFun u := mk (BundleDistribution.mapCLM hA u.toBundleDistribution)
    ((waveFrontSet_mapCLM_subset hA _).trans u.waveFrontSet_toBundleDistribution_subset)
  map_add' u v := ext (by simp)
  map_smul' a u := ext (by simp)
  cont := continuous_iff.2 fun _ hε ↦ (contractCLM (hε.clm_bundle_comp hA)).continuous.congr
    fun u ↦ ScalarWaveFrontSpace.ext (by simp [BundleDistribution.mapCLM_comp])

@[simp]
theorem toBundleDistribution_mapCLM (u : BundleWaveFrontSpace F V Γ) :
    (mapCLM hA u).toBundleDistribution = BundleDistribution.mapCLM hA u.toBundleDistribution :=
  (rfl)

end BundleMap

/-! ### The trivial line bundle -/

section Trivial

variable [LindelofSpace M] {Γ : Set (CotangentBundle I M)}

omit [I.Boundaryless] [LindelofSpace M] in
/-- The identity of the trivial line bundle is a smooth section of its endomorphism bundle. -/
private theorem contMDiff_id_trivial :
    ContMDiff I (I.prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ)
      (E := fun x ↦ Trivial M ℝ x →L[ℝ] Trivial M ℝ x) x
        (ContinuousLinearMap.id ℝ (Trivial M ℝ x))) :=
  (Manifold.contMDiff_hom_iff (V := Trivial M ℝ) (W := Trivial M ℝ) _).2 fun _ hs ↦ hs

variable {ε : ∀ x, Trivial M ℝ x →L[ℝ] Trivial M ℝ x}
  (hε : ContMDiff I (I.prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) (E := fun x ↦ Trivial M ℝ x →L[ℝ] Trivial M ℝ x) x (ε x)))

/-- The smooth function `x ↦ ε x 1` of a smooth section `ε` of the dual of the trivial line
bundle. -/
private def trivialCoeff : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ ε x 1, (Bundle.Trivial.contMDiff_mk_iff.1 (hε.clm_bundle_apply
    (Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, contMDiff_const (c := (1 : ℝ))⟩))).2⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] [LindelofSpace M] in
private theorem trivialCoeff_apply (x : M) : trivialCoeff hε x = ε x 1 :=
  (rfl)

/-- On the trivial line bundle, contracting with a smooth section `ε` of the dual is multiplying by
the smooth function `x ↦ ε x 1`. -/
private theorem mapCLM_eq_smulLeftDualCLM_trivialCoeff
    (T : BundleDistribution I M ℝ (Trivial M ℝ)) :
    BundleDistribution.mapCLM hε T = BundleTest.smulLeftDualCLM (trivialCoeff hε) T := by
  rw [BundleDistribution.mapCLM_eq_sum_smulLeftDualCLM hε (Finset.univ : Finset Unit)
      (fun _ ↦ trivialCoeff hε) (fun _ ↦ contMDiff_id_trivial) fun x ↦ ?_,
    Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul,
    BundleDistribution.mapCLM_id]
  -- A linear map on the real line is multiplication by its value at `1`.
  refine ContinuousLinearMap.ext fun r ↦ ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  have h1 : r = r • (1 : ℝ) := (mul_one r).symm
  conv_lhs => rw [h1, map_smul]
  rw [_root_.smul_apply, ContinuousLinearMap.id_apply, trivialCoeff_apply]
  exact mul_comm _ _

/-- **The trivial line bundle.** On the trivial line bundle, `𝓓'_Γ(M; ℝ)` is the space `𝓓'_Γ(M)`
of scalar distributions: the normal topology defined by the contractions with the smooth sections
of the dual is the normal topology defined by the readings in charts. The contraction with the
identity is the scalar distribution itself, and every contraction is a smooth multiple of it. -/
def trivialEquiv : BundleWaveFrontSpace ℝ (Trivial M ℝ) Γ ≃L[ℝ] ScalarWaveFrontSpace Γ where
  toFun u := ScalarWaveFrontSpace.mk u.toBundleDistribution
    u.waveFrontSet_toBundleDistribution_subset
  invFun u := mk u.toBundleDistribution u.waveFrontSet_toBundleDistribution_subset
  map_add' _ _ := ScalarWaveFrontSpace.ext (by simp)
  map_smul' _ _ := ScalarWaveFrontSpace.ext (by simp)
  left_inv _ := ext (by simp)
  right_inv _ := ScalarWaveFrontSpace.ext (by simp)
  continuous_toFun := (contractCLM contMDiff_id_trivial).continuous.congr fun u ↦
    ScalarWaveFrontSpace.ext (by simp [BundleDistribution.mapCLM_id])
  continuous_invFun := continuous_iff.2 fun _ hε ↦
    (ScalarWaveFrontSpace.smulLeftCLM (trivialCoeff hε)).continuous.congr fun u ↦
      ScalarWaveFrontSpace.ext (by simp [mapCLM_eq_smulLeftDualCLM_trivialCoeff hε])

theorem trivialEquiv_apply (u : BundleWaveFrontSpace ℝ (Trivial M ℝ) Γ) :
    trivialEquiv u = ScalarWaveFrontSpace.mk u.toBundleDistribution
      u.waveFrontSet_toBundleDistribution_subset :=
  (rfl)

theorem trivialEquiv_symm_apply (u : ScalarWaveFrontSpace Γ) :
    trivialEquiv.symm u = mk u.toBundleDistribution u.waveFrontSet_toBundleDistribution_subset :=
  (rfl)

@[simp]
theorem toBundleDistribution_trivialEquiv (u : BundleWaveFrontSpace ℝ (Trivial M ℝ) Γ) :
    (trivialEquiv u).toBundleDistribution = u.toBundleDistribution := by
  rw [trivialEquiv_apply, ScalarWaveFrontSpace.toBundleDistribution_mk]

@[simp]
theorem toBundleDistribution_trivialEquiv_symm (u : ScalarWaveFrontSpace Γ) :
    (trivialEquiv.symm u).toBundleDistribution = u.toBundleDistribution := by
  rw [trivialEquiv_symm_apply, toBundleDistribution_mk]

end Trivial

end BundleWaveFrontSpace

end TauCeti.BundleDistribution
