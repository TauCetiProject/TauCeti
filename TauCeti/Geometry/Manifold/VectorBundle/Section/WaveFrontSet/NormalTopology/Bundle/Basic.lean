/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.SmulLeft
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap.Ext
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Distributional sections of a bundle with wave front set in a cone, and their normal topology

Let `V → M` be a smooth real vector bundle of finite rank over a manifold without boundary
modelled on a finite-dimensional real inner product space, and let `Γ` be a set of covectors of
`M`, typically a closed cone of nonzero covectors. This file defines Hörmander's space `𝓓'_Γ(M; V)`
of the distributional sections of `V` with values in a field `𝕜` between `ℝ` and `ℂ` whose wave
front set lies in `Γ` (`TauCeti.BundleDistribution.BundleWaveFrontSpace F V 𝕜 Γ`), with its *normal
topology*. For `𝕜 = ℝ` these are the distributional sections of `V` itself, and for `𝕜 = ℂ` those
of its complexification. The complex case does not reduce to the real one by taking real and
imaginary parts: the wave front set of a real-valued distribution is symmetric under `ξ ↦ -ξ`, so
when `Γ` is not, the real and imaginary parts of an element of `𝓓'_Γ(M; V)` need not lie in
`𝓓'_Γ(M; V)`.

A smooth section `ε` of the dual `V* = Hom(V, ℝ)` contracts a distributional section `T` of `V` to
the scalar distribution `⟨T, ε⟩` with values in `𝕜` (`TauCeti.BundleDistribution.mapCLM`), whose
wave front set lies in that of `T` (`TauCeti.BundleDistribution.waveFrontSet_mapCLM_subset`), hence
in `Γ`. The normal topology of `𝓓'_Γ(M; V)` is the coarsest topology for which all these
contractions are continuous into the space `𝓓'_Γ(M)` of scalar distributions with values in `𝕜`,
with its normal topology (`TauCeti.BundleDistribution.BundleWaveFrontSpace.contractCLM`): a net
converges in `𝓓'_Γ(M; V)` exactly when all its contractions converge in `𝓓'_Γ(M)`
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
(`TauCeti.BundleDistribution.eq_of_forall_mapCLM_eq`), hence `𝓓'_Γ(M; V)` is Hausdorff. Smooth
bundle maps `A : V → W` act continuously
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.mapCLM`), since `⟨A T, ε⟩ = ⟨T, ε ∘ A⟩`.

## Main declarations

* `TauCeti.BundleDistribution.BundleWaveFrontSpace F V 𝕜 Γ`: the space `𝓓'_Γ(M; V)` with its normal
  topology.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.contractCLM`: the contraction with a smooth
  section of `V*`, a continuous linear map `𝓓'_Γ(M; V) → 𝓓'_Γ(M)`.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_iff`,
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.tendsto_nhds_iff`: continuity and convergence
  are those of the contractions.
* `TauCeti.BundleDistribution.BundleWaveFrontSpace.isInducing_contractCLM`,
  `TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_clm_iff`: the contractions jointly
  induce the normal topology, so continuity into continuous linear maps with values in
  `𝓓'_Γ(M; V)` is that of their compositions with the contractions.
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
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-! ### The space `𝓓'_Γ(M; V)` -/

variable (F V 𝕜) in
/-- **Hörmander's space `𝓓'_Γ(M; V)`** of the distributional sections of `V` with values in `𝕜`
whose wave front set lies in `Γ`, with the *normal topology*: the coarsest topology for which the
contractions with the smooth sections of `V*` are continuous into the space `𝓓'_Γ(M)` of scalar
distributions with values in `𝕜` with its normal topology
(`TauCeti.BundleDistribution.BundleWaveFrontSpace.contractCLM`). For `𝕜 = ℂ` these are the
distributional sections of the complexification of `V`. -/
def BundleWaveFrontSpace (Γ : Set (CotangentBundle I M)) : Type _ :=
  BundleTest.waveFrontSubmodule I (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle I M x) 𝕜 Γ

namespace BundleWaveFrontSpace

variable {Γ Γ' : Set (CotangentBundle I M)}

instance : AddCommGroup (BundleWaveFrontSpace F V 𝕜 Γ) :=
  inferInstanceAs (AddCommGroup (BundleTest.waveFrontSubmodule I (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle I M x) 𝕜 Γ))

/-- `𝓓'_Γ(M; V)` is a vector space over the field of values `𝕜`, and over any smaller field of
scalars `S`, in particular over `ℝ`. -/
instance {S : Type*} [Semiring S] [SMul S 𝕜] [Module S (BundleDistribution I M F V 𝕜)]
    [IsScalarTower S 𝕜 (BundleDistribution I M F V 𝕜)] :
    Module S (BundleWaveFrontSpace F V 𝕜 Γ) :=
  inferInstanceAs (Module S (BundleTest.waveFrontSubmodule I (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle I M x) 𝕜 Γ))

/-- The scalar actions of `ℝ` and of the field of values `𝕜` on `𝓓'_Γ(M; V)` are compatible. -/
instance : IsScalarTower ℝ 𝕜 (BundleWaveFrontSpace F V 𝕜 Γ) :=
  inferInstanceAs (IsScalarTower ℝ 𝕜 (BundleTest.waveFrontSubmodule I (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle I M x) 𝕜 Γ))

/-- The underlying distributional section of an element of `𝓓'_Γ(M; V)`. -/
def toBundleDistribution : BundleWaveFrontSpace F V 𝕜 Γ →ₗ[𝕜] BundleDistribution I M F V 𝕜 :=
  (BundleTest.waveFrontSubmodule I (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle I M x) 𝕜 Γ).subtype

@[simp]
theorem toBundleDistribution_smul {S : Type*} [Semiring S] [SMul S 𝕜]
    [Module S (BundleDistribution I M F V 𝕜)] [IsScalarTower S 𝕜 (BundleDistribution I M F V 𝕜)]
    (a : S) (u : BundleWaveFrontSpace F V 𝕜 Γ) :
    (a • u).toBundleDistribution = a • u.toBundleDistribution :=
  (rfl)

theorem toBundleDistribution_injective :
    Injective (toBundleDistribution : BundleWaveFrontSpace F V 𝕜 Γ → _) :=
  Subtype.val_injective

@[ext]
theorem ext {u v : BundleWaveFrontSpace F V 𝕜 Γ}
    (h : u.toBundleDistribution = v.toBundleDistribution) : u = v :=
  toBundleDistribution_injective h

/-- The wave front set of an element of `𝓓'_Γ(M; V)` lies in `Γ`. -/
theorem waveFrontSet_toBundleDistribution_subset (u : BundleWaveFrontSpace F V 𝕜 Γ) :
    BundleTest.waveFrontSet I u.toBundleDistribution ⊆ Γ :=
  BundleTest.mem_waveFrontSubmodule.1 u.property

/-- A distributional section with wave front set in `Γ` as an element of `𝓓'_Γ(M; V)`. -/
def mk (T : BundleDistribution I M F V 𝕜) (hT : BundleTest.waveFrontSet I T ⊆ Γ) :
    BundleWaveFrontSpace F V 𝕜 Γ :=
  ⟨T, BundleTest.mem_waveFrontSubmodule.2 hT⟩

@[simp]
theorem toBundleDistribution_mk (T : BundleDistribution I M F V 𝕜)
    (hT : BundleTest.waveFrontSet I T ⊆ Γ) : (mk T hT).toBundleDistribution = T :=
  (rfl)

@[simp]
theorem mk_toBundleDistribution (u : BundleWaveFrontSpace F V 𝕜 Γ) :
    mk u.toBundleDistribution u.waveFrontSet_toBundleDistribution_subset = u :=
  (rfl)

/-- The distributional sections in `𝓓'_Γ(M; V)` are those with wave front set in `Γ`. -/
theorem range_toBundleDistribution :
    LinearMap.range (toBundleDistribution : BundleWaveFrontSpace F V 𝕜 Γ →ₗ[𝕜] _) =
      BundleTest.waveFrontSubmodule I (F →L[ℝ] ℝ)
        (fun x ↦ V x →L[ℝ] DensityBundle I M x) 𝕜 Γ :=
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
    BundleWaveFrontSpace F V 𝕜 Γ →ₗ[𝕜] ScalarWaveFrontSpace 𝕜 Γ where
  toFun u := BundleTest.ChartWaveFrontSpace.mk
    (BundleDistribution.mapCLM hε u.toBundleDistribution)
    ((waveFrontSet_mapCLM_subset hε _).trans u.waveFrontSet_toBundleDistribution_subset)
  map_add' u v := BundleTest.ChartWaveFrontSpace.ext (by simp)
  map_smul' a u := BundleTest.ChartWaveFrontSpace.ext (by simp)

/-- The **normal topology** on `𝓓'_Γ(M; V)`: the coarsest topology for which the contractions
with the smooth sections of `V*` are continuous for the normal topology of `𝓓'_Γ(M)`. -/
instance instTopologicalSpace : TopologicalSpace (BundleWaveFrontSpace F V 𝕜 Γ) :=
  ⨅ (ε : ∀ x, V x →L[ℝ] Trivial M ℝ x) (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))),
      .induced (contractₗ (Γ := Γ) hε) inferInstance

/-- The **contraction** `⟨T, ε⟩` with a smooth section `ε` of the dual bundle `V*`, a continuous
linear map from `𝓓'_Γ(M; V)` to the space `𝓓'_Γ(M)` of scalar distributions. -/
def contractCLM
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))) :
    BundleWaveFrontSpace F V 𝕜 Γ →L[𝕜] ScalarWaveFrontSpace 𝕜 Γ :=
  ⟨contractₗ hε, continuous_iInf_dom (i := ε) (continuous_iInf_dom (i := hε)
    continuous_induced_dom)⟩

-- Not `@[simp]`: it would rewrite the left-hand side of
-- `TauCeti.BundleDistribution.BundleWaveFrontSpace.toFunctional_contractCLM`.
/-- The contraction `contractCLM hε` is the linear map `contractₗ hε` that defines the normal
topology. -/
theorem coe_contractCLM
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))) :
    ⇑(contractCLM (𝕜 := 𝕜) (Γ := Γ) hε) = contractₗ hε :=
  (rfl)

@[simp]
theorem toFunctional_contractCLM
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (u : BundleWaveFrontSpace F V 𝕜 Γ) :
    (contractCLM hε u).toFunctional = BundleDistribution.mapCLM hε u.toBundleDistribution :=
  (rfl)

/-- **Continuity into `𝓓'_Γ(M; V)`** is continuity of all the contractions with smooth sections of
`V*`. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → BundleWaveFrontSpace F V 𝕜 Γ} :
    Continuous f ↔ ∀ (ε : ∀ x, V x →L[ℝ] Trivial M ℝ x)
      (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))),
      Continuous fun a ↦ contractCLM hε (f a) := by
  simp only [continuous_iInf_rng, continuous_induced_rng, coe_contractCLM, Function.comp_def]

/-- **Convergence in `𝓓'_Γ(M; V)`** is convergence of all the contractions with smooth sections of
`V*`, in the normal topology of `𝓓'_Γ(M)`. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → BundleWaveFrontSpace F V 𝕜 Γ}
    {u : BundleWaveFrontSpace F V 𝕜 Γ} :
    Tendsto f l (𝓝 u) ↔ ∀ (ε : ∀ x, V x →L[ℝ] Trivial M ℝ x)
      (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))),
      Tendsto (fun i ↦ contractCLM hε (f i)) l (𝓝 (contractCLM hε u)) := by
  simp only [nhds_iInf, tendsto_iInf, nhds_induced, tendsto_comap_iff, coe_contractCLM,
    Function.comp_def]

instance : IsTopologicalAddGroup (BundleWaveFrontSpace F V 𝕜 Γ) :=
  isTopologicalAddGroup_iInf fun _ ↦ isTopologicalAddGroup_iInf fun hε ↦
    isTopologicalAddGroup_induced (contractₗ (Γ := Γ) hε)

/-- `𝓓'_Γ(M; V)` is a topological vector space over the field of values `𝕜`. -/
instance instContinuousSMulValues : ContinuousSMul 𝕜 (BundleWaveFrontSpace F V 𝕜 Γ) :=
  continuousSMul_iInf fun _ ↦ continuousSMul_iInf fun hε ↦
    continuousSMul_induced (contractₗ (Γ := Γ) hε)

/-- `𝓓'_Γ(M; V)` is also a real topological vector space. -/
instance instContinuousSMul : ContinuousSMul ℝ (BundleWaveFrontSpace F V 𝕜 Γ) :=
  continuousSMul_iInf fun _ ↦ continuousSMul_iInf fun hε ↦
    continuousSMul_induced ((contractₗ (Γ := Γ) hε).restrictScalars ℝ)

variable (F V 𝕜 Γ) in
/-- The normal topology of `𝓓'_Γ(M; V)` is induced by the contractions with all the smooth sections
of `V*`, jointly. -/
theorem isInducing_contractCLM :
    Topology.IsInducing fun (u : BundleWaveFrontSpace F V 𝕜 Γ)
      (ε : {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x // ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))}) ↦
      contractCLM ε.property u := by
  refine ⟨?_⟩
  simp only [instTopologicalSpace, Pi.topologicalSpace, induced_iInf, induced_compose,
    iInf_subtype, coe_contractCLM, Function.comp_def]

/-- **Continuity into continuous linear maps with values in `𝓓'_Γ(M; V)`**, for the topology of
uniform convergence on bounded sets, is continuity of their compositions with all the contractions
with smooth sections of `V*`, into the continuous linear maps with values in `𝓓'_Γ(M)`. -/
theorem continuous_clm_iff {D X : Type*} [AddCommGroup D] [Module 𝕜 D] [TopologicalSpace D]
    [TopologicalSpace X] {Φ : X → D →L[𝕜] BundleWaveFrontSpace F V 𝕜 Γ} :
    Continuous Φ ↔ ∀ (ε : ∀ x, V x →L[ℝ] Trivial M ℝ x)
      (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))),
      Continuous fun a ↦ (contractCLM hε).comp (Φ a) :=
  (ContinuousLinearMap.continuous_iff_forall_continuous_comp
    (isInducing_contractCLM F V 𝕜 Γ)).trans Subtype.forall

/-- A distributional section is determined by its contractions, so `𝓓'_Γ(M; V)` is Hausdorff. -/
instance [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] :
    T2Space (BundleWaveFrontSpace F V 𝕜 Γ) := by
  refine .of_injective_continuous
    (f := fun u (ε : {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x //
      ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x))}) ↦
      contractCLM (Γ := Γ) ε.property u) (fun u v huv ↦ ext (eq_of_forall_mapCLM_eq fun ε hε ↦ ?_))
    (continuous_pi fun ε ↦ (contractCLM ε.property).continuous)
  have h := congrArg BundleTest.ChartWaveFrontSpace.toFunctional (congrFun huv ⟨ε, hε⟩)
  simpa only [toFunctional_contractCLM] using h

/-- The inclusion `𝓓'_Γ(M; V) → 𝓓'_Γ'(M; V)` for `Γ ⊆ Γ'`, a continuous linear map. -/
def inclusionCLM (h : Γ ⊆ Γ') :
    BundleWaveFrontSpace F V 𝕜 Γ →L[𝕜] BundleWaveFrontSpace F V 𝕜 Γ' where
  toFun u := mk u.toBundleDistribution (u.waveFrontSet_toBundleDistribution_subset.trans h)
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  cont := continuous_iff.2 fun _ hε ↦
    (BundleTest.ChartWaveFrontSpace.inclusionCLM h ∘L contractCLM hε).continuous.congr fun u ↦
      BundleTest.ChartWaveFrontSpace.ext (by simp)

@[simp]
theorem toBundleDistribution_inclusionCLM (h : Γ ⊆ Γ') (u : BundleWaveFrontSpace F V 𝕜 Γ) :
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
def mapCLM : BundleWaveFrontSpace F V 𝕜 Γ →L[𝕜] BundleWaveFrontSpace G W 𝕜 Γ where
  toFun u := mk (BundleDistribution.mapCLM hA u.toBundleDistribution)
    ((waveFrontSet_mapCLM_subset hA _).trans u.waveFrontSet_toBundleDistribution_subset)
  map_add' u v := ext (by simp)
  map_smul' a u := ext (by simp)
  cont := continuous_iff.2 fun _ hε ↦ (contractCLM (hε.clm_bundle_comp hA)).continuous.congr
    fun u ↦ BundleTest.ChartWaveFrontSpace.ext (by simp [BundleDistribution.mapCLM_comp])

@[simp]
theorem toBundleDistribution_mapCLM (u : BundleWaveFrontSpace F V 𝕜 Γ) :
    (mapCLM hA u).toBundleDistribution = BundleDistribution.mapCLM hA u.toBundleDistribution :=
  (rfl)

end BundleMap

/-! ### The trivial line bundle -/

section Trivial

variable [LindelofSpace M] {Γ : Set (CotangentBundle I M)}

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

omit [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ] in
/-- On the trivial line bundle, contracting with a smooth section `ε` of the dual is multiplying by
the smooth function `x ↦ ε x 1`. -/
private theorem mapCLM_eq_smulLeftDualCLM_trivialCoeff
    (T : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜) :
    BundleDistribution.mapCLM hε T = BundleTest.smulLeftDualCLM (trivialCoeff hε) T := by
  rw [BundleDistribution.mapCLM_eq_smulLeftDualCLM hε (trivialCoeff hε)
    contMDiff_id_endomorphism (fun x ↦ ?_), BundleDistribution.mapCLM_id]
  -- A linear map on the real line is multiplication by its value at `1`.
  refine ContinuousLinearMap.ext fun r ↦ ?_
  simpa [trivialCoeff_apply, mul_comm] using (ε x).map_smul r 1

/-- **The trivial line bundle.** On the trivial line bundle, `𝓓'_Γ(M; ℝ)` is the space `𝓓'_Γ(M)`
of scalar distributions: the normal topology defined by the contractions with the smooth sections
of the dual is the normal topology defined by the readings in charts. The contraction with the
identity is the scalar distribution itself, and every contraction is a smooth multiple of it. -/
def trivialEquiv : BundleWaveFrontSpace ℝ (Trivial M ℝ) 𝕜 Γ ≃L[𝕜] ScalarWaveFrontSpace 𝕜 Γ where
  toFun u := BundleTest.ChartWaveFrontSpace.mk u.toBundleDistribution
    u.waveFrontSet_toBundleDistribution_subset
  invFun u := mk u.toFunctional u.waveFrontSet_toFunctional_subset
  map_add' _ _ := BundleTest.ChartWaveFrontSpace.ext (by simp)
  map_smul' _ _ := BundleTest.ChartWaveFrontSpace.ext (by simp)
  left_inv _ := ext (by simp)
  right_inv _ := BundleTest.ChartWaveFrontSpace.ext (by simp)
  continuous_toFun := (contractCLM contMDiff_id_endomorphism).continuous.congr fun u ↦
    BundleTest.ChartWaveFrontSpace.ext (by simp [BundleDistribution.mapCLM_id])
  continuous_invFun := continuous_iff.2 fun _ hε ↦
    (ScalarWaveFrontSpace.smulLeftCLM (trivialCoeff hε)).continuous.congr fun u ↦
      BundleTest.ChartWaveFrontSpace.ext (by simp [mapCLM_eq_smulLeftDualCLM_trivialCoeff hε])

theorem trivialEquiv_apply (u : BundleWaveFrontSpace ℝ (Trivial M ℝ) 𝕜 Γ) :
    trivialEquiv u = BundleTest.ChartWaveFrontSpace.mk u.toBundleDistribution
      u.waveFrontSet_toBundleDistribution_subset :=
  (rfl)

theorem trivialEquiv_symm_apply (u : ScalarWaveFrontSpace 𝕜 Γ) :
    trivialEquiv.symm u = mk u.toFunctional u.waveFrontSet_toFunctional_subset :=
  (rfl)

@[simp]
theorem toFunctional_trivialEquiv (u : BundleWaveFrontSpace ℝ (Trivial M ℝ) 𝕜 Γ) :
    (trivialEquiv u).toFunctional = u.toBundleDistribution :=
  (rfl)

@[simp]
theorem toBundleDistribution_trivialEquiv_symm (u : ScalarWaveFrontSpace 𝕜 Γ) :
    (trivialEquiv.symm u).toBundleDistribution = u.toFunctional :=
  (rfl)

end Trivial

end BundleWaveFrontSpace

end TauCeti.BundleDistribution
