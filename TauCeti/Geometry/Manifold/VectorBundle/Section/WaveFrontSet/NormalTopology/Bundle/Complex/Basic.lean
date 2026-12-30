/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ComplexLinear
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Basic

/-!
# Distributional sections of a complex bundle with wave front set in a cone

Let `V → M` be a smooth complex vector bundle of finite rank over a manifold without boundary
modelled on a finite-dimensional real inner product space, and let `Γ` be a set of covectors of
`M`, typically a closed cone of nonzero covectors. A distributional section `u` of `V`
(`TauCeti.BundleDistribution`) is a real functional on tests, the real part of exactly one
complex-linear functional `u_ℂ` (`TauCeti.BundleDistribution.extendComplexCLM`), and `u_ℂ` carries
the finer microlocal information: `WF(u) = WF(u_ℂ) ∪ -WF(u_ℂ)` is symmetric under `ξ ↦ -ξ`, while
`WF(u_ℂ)` need not be. This file defines Hörmander's space `𝓓'_Γ(M; V)` of a complex bundle, the
space of the distributional sections `u` of `V` with `WF(u_ℂ) ⊆ Γ`, with its *normal topology*
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace F V Γ`).

The space of complex-valued distributional sections of the real bundle underlying `V` with wave
front set in `Γ` (`TauCeti.BundleDistribution.BundleWaveFrontSpace F V ℂ Γ`) consists of the
distributional sections of the complexification `V ⊗_ℝ ℂ`. The functionals `u_ℂ` are its elements
`S` with `i S = S i`, where `i` acts on the fibres on the left and on the values on the right
(`TauCeti.BundleDistribution.mem_range_extendComplexCLM_iff`). So `u ↦ u_ℂ` identifies `𝓓'_Γ(M; V)`
with a closed complex subspace, and the normal topology is the topology of this subspace
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.isClosedEmbedding_toBundleWaveFrontSpace`).
Complex scalars act on `𝓓'_Γ(M; V)` through the fibres of `V`
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.toBundleDistribution_smul`).

## Main declarations

* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace F V Γ`: the space `𝓓'_Γ(M; V)` of a
  complex bundle with its normal topology, with
  `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.toBundleDistribution` and
  `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.mk`.
* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.toBundleWaveFrontSpace`: the closed
  embedding `u ↦ u_ℂ`, whose range is described by
  `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.mem_range_toBundleWaveFrontSpace_iff`.
* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.continuous_iff`,
  `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.tendsto_nhds_iff`,
  `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.continuous_clm_iff`: continuity and
  convergence are those of the complex-linear extensions.
* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.inclusionCLM`,
  `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.mapCLM`: inclusions of cones and
  complex-linear smooth bundle maps act continuously.
* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.complexLinearProjection`: a continuous
  projection of the complex-valued distributional sections onto the `u_ℂ`.
* `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.clmOfToBundleWaveFrontSpaceEq`: a map
  into `𝓓'_Γ(M; V)` whose complex-linear extensions are given by a continuous linear map is itself
  a continuous linear map.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in complex vector bundles) and §8.2 (the space
  `𝓓'_Γ`, Definition 8.2.2, and its definition for vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology).
-/

public section

noncomputable section

open Bundle Filter Set Function
open scoped Manifold ContDiff Topology

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]

/-! ### The space `𝓓'_Γ(M; V)` of a complex bundle -/

variable (F V) in
/-- The complex subspace of `𝓓'_Γ(M; V ⊗_ℝ ℂ)` of the complex-linear functionals `S`, on which
multiplication by `i` on the fibres is multiplication of the values by `i`. -/
def complexLinearSubmodule (Γ : Set (CotangentBundle I M)) :
    Submodule ℂ (BundleWaveFrontSpace F V ℂ Γ) :=
  LinearMap.eqLocus
    (BundleWaveFrontSpace.mapCLM (contMDiff_fiberSMulCLM F V Complex.I)).toLinearMap
    (Complex.I • ContinuousLinearMap.id ℂ (BundleWaveFrontSpace F V ℂ Γ)).toLinearMap

/-- The elements of `complexLinearSubmodule F V Γ` are the functionals on which multiplication by
`i` on the fibres is multiplication of the values by `i`. -/
theorem mem_complexLinearSubmodule_iff_mapCLM_eq {Γ : Set (CotangentBundle I M)}
    {S : BundleWaveFrontSpace F V ℂ Γ} :
    S ∈ complexLinearSubmodule F V Γ ↔
      BundleWaveFrontSpace.mapCLM (contMDiff_fiberSMulCLM F V Complex.I) S = Complex.I • S := by
  rw [complexLinearSubmodule, LinearMap.mem_eqLocus, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, _root_.smul_apply, ContinuousLinearMap.id_apply]

/-- The elements of `complexLinearSubmodule F V Γ` are the complex-linear extensions `u_ℂ`. -/
theorem mem_complexLinearSubmodule_iff {Γ : Set (CotangentBundle I M)}
    {S : BundleWaveFrontSpace F V ℂ Γ} :
    S ∈ complexLinearSubmodule F V Γ ↔
      S.toBundleDistribution ∈ range (extendComplexCLM : BundleDistribution I M F V →L[ℝ] _) := by
  rw [mem_range_extendComplexCLM_iff, mem_complexLinearSubmodule_iff_mapCLM_eq,
    BundleWaveFrontSpace.ext_iff, BundleWaveFrontSpace.toBundleDistribution_mapCLM,
    BundleWaveFrontSpace.toBundleDistribution_smul]

variable (F V) in
/-- The complex-linear functionals form a closed subspace of `𝓓'_Γ(M; V ⊗_ℝ ℂ)`. -/
theorem isClosed_complexLinearSubmodule (Γ : Set (CotangentBundle I M)) :
    IsClosed (complexLinearSubmodule F V Γ : Set (BundleWaveFrontSpace F V ℂ Γ)) :=
  ContinuousLinearMap.isClosed_eqLocus _ _

variable (F V) in
/-- **Hörmander's space `𝓓'_Γ(M; V)` of a complex bundle `V`**, with the *normal topology*: the
space of the distributional sections `u` of `V` whose complex-linear extension `u_ℂ`
(`TauCeti.BundleDistribution.extendComplexCLM`) has wave front set in `Γ`, with the coarsest
topology for which `u ↦ u_ℂ` is continuous into the space
`TauCeti.BundleDistribution.BundleWaveFrontSpace F V ℂ Γ` of complex-valued distributional sections
with its normal topology. It is a complex vector space, with complex scalars acting through the
fibres of `V`. -/
def ComplexBundleWaveFrontSpace (Γ : Set (CotangentBundle I M)) : Type _ :=
  complexLinearSubmodule F V Γ

namespace ComplexBundleWaveFrontSpace

variable {Γ Γ' : Set (CotangentBundle I M)}

instance : AddCommGroup (ComplexBundleWaveFrontSpace F V Γ) :=
  inferInstanceAs (AddCommGroup (complexLinearSubmodule F V Γ))

instance : Module ℂ (ComplexBundleWaveFrontSpace F V Γ) :=
  inferInstanceAs (Module ℂ (complexLinearSubmodule F V Γ))

/-- The **normal topology** on `𝓓'_Γ(M; V)`, induced by `u ↦ u_ℂ` from the normal topology on
complex-valued distributional sections. -/
instance : TopologicalSpace (ComplexBundleWaveFrontSpace F V Γ) :=
  inferInstanceAs (TopologicalSpace (complexLinearSubmodule F V Γ))

instance : IsTopologicalAddGroup (ComplexBundleWaveFrontSpace F V Γ) :=
  inferInstanceAs (IsTopologicalAddGroup (complexLinearSubmodule F V Γ))

instance : ContinuousSMul ℂ (ComplexBundleWaveFrontSpace F V Γ) :=
  inferInstanceAs (ContinuousSMul ℂ (complexLinearSubmodule F V Γ))

instance : T2Space (ComplexBundleWaveFrontSpace F V Γ) :=
  inferInstanceAs (T2Space (complexLinearSubmodule F V Γ))

/-- The complex-linear extension `u ↦ u_ℂ`, as a continuous complex-linear map from `𝓓'_Γ(M; V)` to
the complex-valued distributional sections with wave front set in `Γ`. It is a closed embedding
(`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.isClosedEmbedding_toBundleWaveFrontSpace`).
-/
def toBundleWaveFrontSpace :
    ComplexBundleWaveFrontSpace F V Γ →L[ℂ] BundleWaveFrontSpace F V ℂ Γ :=
  (complexLinearSubmodule F V Γ).subtypeL

/-- The range of `u ↦ u_ℂ` is the subspace of complex-linear functionals. -/
theorem range_toBundleWaveFrontSpace :
    LinearMap.range (toBundleWaveFrontSpace :
      ComplexBundleWaveFrontSpace F V Γ →L[ℂ] _).toLinearMap = complexLinearSubmodule F V Γ :=
  Submodule.range_subtype _

/-- An element `S` of `𝓓'_Γ(M; V ⊗_ℝ ℂ)` is of the form `u_ℂ` with `u ∈ 𝓓'_Γ(M; V)` exactly when
multiplication by `i` on the fibres acts on it as multiplication of its values by `i`. -/
theorem mem_range_toBundleWaveFrontSpace_iff {S : BundleWaveFrontSpace F V ℂ Γ} :
    S ∈ LinearMap.range (toBundleWaveFrontSpace :
        ComplexBundleWaveFrontSpace F V Γ →L[ℂ] _).toLinearMap ↔
      BundleWaveFrontSpace.mapCLM (contMDiff_fiberSMulCLM F V Complex.I) S = Complex.I • S := by
  rw [range_toBundleWaveFrontSpace, mem_complexLinearSubmodule_iff_mapCLM_eq]

/-- The underlying distributional section `u` of an element of `𝓓'_Γ(M; V)`. -/
def toBundleDistribution : ComplexBundleWaveFrontSpace F V Γ →ₗ[ℝ] BundleDistribution I M F V :=
  (Complex.reCLM.postcompCompactConvergenceCLM _).toLinearMap ∘ₗ
    (BundleWaveFrontSpace.toBundleDistribution ∘ₗ
      toBundleWaveFrontSpace.toLinearMap).restrictScalars ℝ

/-- The distributional section of `u` is defined as the real part of `u_ℂ`. -/
private theorem toBundleDistribution_eq_postcomp (u : ComplexBundleWaveFrontSpace F V Γ) :
    u.toBundleDistribution = Complex.reCLM.postcompCompactConvergenceCLM _
      u.toBundleWaveFrontSpace.toBundleDistribution :=
  (rfl)

/-- The complex-linear extension of the distributional section of `u` is `u_ℂ`. -/
@[simp]
theorem toBundleDistribution_toBundleWaveFrontSpace (u : ComplexBundleWaveFrontSpace F V Γ) :
    u.toBundleWaveFrontSpace.toBundleDistribution = extendComplexCLM u.toBundleDistribution := by
  obtain ⟨v, hv⟩ := mem_complexLinearSubmodule_iff.1
    (range_toBundleWaveFrontSpace.le (LinearMap.mem_range_self _ u))
  rw [ContinuousLinearMap.coe_coe] at hv
  rw [toBundleDistribution_eq_postcomp, ← hv, re_postcomp_extendComplexCLM]

theorem toBundleWaveFrontSpace_injective :
    Injective (toBundleWaveFrontSpace : ComplexBundleWaveFrontSpace F V Γ → _) :=
  Subtype.val_injective

theorem toBundleDistribution_injective :
    Injective (toBundleDistribution : ComplexBundleWaveFrontSpace F V Γ → _) := fun u v h ↦
  toBundleWaveFrontSpace_injective <| BundleWaveFrontSpace.ext <| by simp [h]

@[ext]
theorem ext {u v : ComplexBundleWaveFrontSpace F V Γ}
    (h : u.toBundleDistribution = v.toBundleDistribution) : u = v :=
  toBundleDistribution_injective h

/-- Complex scalars act on `𝓓'_Γ(M; V)` through the fibres of `V`. -/
@[simp]
theorem toBundleDistribution_smul (c : ℂ) (u : ComplexBundleWaveFrontSpace F V Γ) :
    (c • u).toBundleDistribution = constSMulCLM c u.toBundleDistribution := by
  refine extendComplexCLM_injective ?_
  rw [← toBundleDistribution_toBundleWaveFrontSpace, map_smul, extendComplexCLM_constSMulCLM,
    BundleWaveFrontSpace.toBundleDistribution_smul, toBundleDistribution_toBundleWaveFrontSpace]

/-- The complex-linear extension of an element of `𝓓'_Γ(M; V)` has wave front set in `Γ`. -/
theorem waveFrontSet_extendComplexCLM_toBundleDistribution_subset
    (u : ComplexBundleWaveFrontSpace F V Γ) :
    BundleTest.waveFrontSet I (extendComplexCLM u.toBundleDistribution) ⊆ Γ :=
  toBundleDistribution_toBundleWaveFrontSpace u ▸
    u.toBundleWaveFrontSpace.waveFrontSet_toBundleDistribution_subset

/-- A distributional section whose complex-linear extension has wave front set in `Γ`, as an element
of `𝓓'_Γ(M; V)`. -/
def mk (T : BundleDistribution I M F V)
    (hT : BundleTest.waveFrontSet I (extendComplexCLM T) ⊆ Γ) :
    ComplexBundleWaveFrontSpace F V Γ :=
  ⟨BundleWaveFrontSpace.mk (extendComplexCLM T) hT, mem_complexLinearSubmodule_iff.2 (by simp)⟩

@[simp]
theorem toBundleWaveFrontSpace_mk (T : BundleDistribution I M F V)
    (hT : BundleTest.waveFrontSet I (extendComplexCLM T) ⊆ Γ) :
    (mk T hT).toBundleWaveFrontSpace = BundleWaveFrontSpace.mk (extendComplexCLM T) hT :=
  (rfl)

@[simp]
theorem toBundleDistribution_mk (T : BundleDistribution I M F V)
    (hT : BundleTest.waveFrontSet I (extendComplexCLM T) ⊆ Γ) :
    (mk T hT).toBundleDistribution = T :=
  extendComplexCLM_injective <| by
    rw [← toBundleDistribution_toBundleWaveFrontSpace, toBundleWaveFrontSpace_mk,
      BundleWaveFrontSpace.toBundleDistribution_mk]

@[simp]
theorem mk_toBundleDistribution (u : ComplexBundleWaveFrontSpace F V Γ) :
    mk u.toBundleDistribution u.waveFrontSet_extendComplexCLM_toBundleDistribution_subset = u :=
  ext (by simp)

/-- The distributional sections in `𝓓'_Γ(M; V)` are those whose complex-linear extension has wave
front set in `Γ`. -/
theorem mem_range_toBundleDistribution_iff {T : BundleDistribution I M F V} :
    T ∈ LinearMap.range (toBundleDistribution : ComplexBundleWaveFrontSpace F V Γ →ₗ[ℝ] _) ↔
      BundleTest.waveFrontSet I (extendComplexCLM T) ⊆ Γ :=
  ⟨by rintro ⟨u, rfl⟩; exact u.waveFrontSet_extendComplexCLM_toBundleDistribution_subset,
    fun h ↦ ⟨mk T h, by simp⟩⟩

/-! ### The normal topology -/

/-- The map `u ↦ u_ℂ` identifies `𝓓'_Γ(M; V)` with a closed subspace of the space of complex-valued
distributional sections with wave front set in `Γ`. -/
theorem isClosedEmbedding_toBundleWaveFrontSpace :
    Topology.IsClosedEmbedding (toBundleWaveFrontSpace : ComplexBundleWaveFrontSpace F V Γ → _) :=
  (isClosed_complexLinearSubmodule F V Γ).isClosedEmbedding_subtypeVal

/-- **Continuity into `𝓓'_Γ(M; V)`** is continuity of the complex-linear extensions. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X]
    {f : X → ComplexBundleWaveFrontSpace F V Γ} :
    Continuous f ↔ Continuous fun a ↦ (f a).toBundleWaveFrontSpace :=
  isClosedEmbedding_toBundleWaveFrontSpace.isInducing.continuous_iff

/-- **Convergence in `𝓓'_Γ(M; V)`** is convergence of the complex-linear extensions. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → ComplexBundleWaveFrontSpace F V Γ}
    {u : ComplexBundleWaveFrontSpace F V Γ} :
    Tendsto f l (𝓝 u) ↔
      Tendsto (fun i ↦ (f i).toBundleWaveFrontSpace) l (𝓝 u.toBundleWaveFrontSpace) :=
  isClosedEmbedding_toBundleWaveFrontSpace.isInducing.tendsto_nhds_iff

/-- **Continuity into continuous linear maps with values in `𝓓'_Γ(M; V)`**, for the topology of
uniform convergence on bounded sets, is continuity of their compositions with `u ↦ u_ℂ`. -/
theorem continuous_clm_iff {D X : Type*} [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
    [TopologicalSpace X] {Φ : X → D →L[ℂ] ComplexBundleWaveFrontSpace F V Γ} :
    Continuous Φ ↔ Continuous fun a ↦ toBundleWaveFrontSpace.comp (Φ a) :=
  (ContinuousLinearMap.isInducing_postcomp toBundleWaveFrontSpace
    isClosedEmbedding_toBundleWaveFrontSpace.isInducing).continuous_iff

/-- A family `Φ` of continuous linear maps with values in `𝓓'_Γ(M; V)` is continuous, for the
topology of uniform convergence on bounded sets, if the complex-linear extensions `(Φ a d)_ℂ` are
the values `T (A a (j d))` of a continuous family `A` of continuous linear maps, for fixed
continuous linear maps `T` and `j`. -/
theorem continuous_clm_of_toBundleWaveFrontSpace_eq {D D' G X : Type*}
    [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
    [AddCommGroup D'] [Module ℂ D'] [TopologicalSpace D']
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousConstSMul ℂ G] [TopologicalSpace X]
    {Φ : X → D →L[ℂ] ComplexBundleWaveFrontSpace F V Γ} {A : X → D' →L[ℂ] G}
    (hA : Continuous A) (T : G →L[ℂ] BundleWaveFrontSpace F V ℂ Γ)
    (j : D →L[ℂ] D') (h : ∀ a d, (Φ a d).toBundleWaveFrontSpace = T (A a (j d))) :
    Continuous Φ :=
  continuous_clm_iff.2 <|
    ((ContinuousLinearMap.postcomp _ T).continuous.comp
      ((ContinuousLinearMap.precomp _ j).continuous.comp hA)).congr fun a ↦
        ContinuousLinearMap.ext fun d ↦ (h a d).symm

variable (F V Γ) in
/-- The continuous projection `S ↦ ½ (S - i (i S))` of the complex-valued distributional sections
with wave front set in `Γ` onto the complex-linear ones, where the inner `i` acts on the fibres and
the outer one on the values. It is a left inverse of `u ↦ u_ℂ`. -/
def complexLinearProjection :
    BundleWaveFrontSpace F V ℂ Γ →L[ℂ] ComplexBundleWaveFrontSpace F V Γ :=
  ContinuousLinearMap.codRestrict
    ((2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ (BundleWaveFrontSpace F V ℂ Γ) +
      (-Complex.I) • BundleWaveFrontSpace.mapCLM (contMDiff_fiberSMulCLM F V Complex.I)))
    (complexLinearSubmodule F V Γ) fun S ↦ by
      have hI : BundleDistribution.mapCLM (contMDiff_fiberSMulCLM F V Complex.I)
          (BundleDistribution.mapCLM (contMDiff_fiberSMulCLM F V Complex.I)
            S.toBundleDistribution) = -S.toBundleDistribution := by
        ext τ
        rw [mapCLM_apply, mapCLM_apply, precompCLM_I_precompCLM_I, map_neg, _root_.neg_apply]
      rw [mem_complexLinearSubmodule_iff, mem_range_extendComplexCLM_iff]
      simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.id_apply, map_smul,
        map_add, BundleWaveFrontSpace.toBundleDistribution_mapCLM, mapCLM_smul, hI,
        smul_comm Complex.I (2⁻¹ : ℂ), smul_add, smul_smul, smul_neg]
      have hc : -(Complex.I * ((2⁻¹ : ℂ) * Complex.I)) = 2⁻¹ := by
        rw [mul_left_comm, Complex.I_mul_I, mul_neg_one, neg_neg]
      simp [add_comm, ← neg_smul, hc]

theorem toBundleWaveFrontSpace_complexLinearProjection (S : BundleWaveFrontSpace F V ℂ Γ) :
    (complexLinearProjection F V Γ S).toBundleWaveFrontSpace =
      (2⁻¹ : ℂ) • (S + (-Complex.I) •
        BundleWaveFrontSpace.mapCLM (contMDiff_fiberSMulCLM F V Complex.I) S) :=
  (rfl)

@[simp]
theorem complexLinearProjection_toBundleWaveFrontSpace (u : ComplexBundleWaveFrontSpace F V Γ) :
    complexLinearProjection F V Γ u.toBundleWaveFrontSpace = u := by
  refine toBundleWaveFrontSpace_injective <| BundleWaveFrontSpace.ext ?_
  rw [toBundleWaveFrontSpace_complexLinearProjection,
    BundleWaveFrontSpace.toBundleDistribution_smul, map_add,
    BundleWaveFrontSpace.toBundleDistribution_smul,
    BundleWaveFrontSpace.toBundleDistribution_mapCLM, toBundleDistribution_toBundleWaveFrontSpace]
  exact two_inv_smul_extendComplexCLM_add_smul_mapCLM u.toBundleDistribution

section OfToBundleWaveFrontSpaceEq

variable {D : Type*} [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
  (f : D → ComplexBundleWaveFrontSpace F V Γ) (L : D →L[ℂ] BundleWaveFrontSpace F V ℂ Γ)
  (h : ∀ d, (f d).toBundleWaveFrontSpace = L d)

/-- A map `f` into `𝓓'_Γ(M; V)` whose complex-linear extensions `(f d)_ℂ = L d` are the values of a
continuous linear map `L`, as a continuous linear map: it is the composition of `L` with
`TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.complexLinearProjection`, with values
`f`. -/
def clmOfToBundleWaveFrontSpaceEq : D →L[ℂ] ComplexBundleWaveFrontSpace F V Γ :=
  (complexLinearProjection F V Γ ∘L L).copy f <| funext fun d ↦ by
    rw [ContinuousLinearMap.comp_apply, ← h, complexLinearProjection_toBundleWaveFrontSpace]

@[simp]
theorem coe_clmOfToBundleWaveFrontSpaceEq : ⇑(clmOfToBundleWaveFrontSpaceEq f L h) = f :=
  (rfl)

end OfToBundleWaveFrontSpaceEq

/-- The inclusion `𝓓'_Γ(M; V) → 𝓓'_Γ'(M; V)` for `Γ ⊆ Γ'`, a continuous linear map. -/
def inclusionCLM (h : Γ ⊆ Γ') :
    ComplexBundleWaveFrontSpace F V Γ →L[ℂ] ComplexBundleWaveFrontSpace F V Γ' :=
  clmOfToBundleWaveFrontSpaceEq
    (fun u ↦ mk u.toBundleDistribution
      (u.waveFrontSet_extendComplexCLM_toBundleDistribution_subset.trans h))
    (BundleWaveFrontSpace.inclusionCLM h ∘L toBundleWaveFrontSpace) fun u ↦
      BundleWaveFrontSpace.ext (by simp)

@[simp]
theorem toBundleDistribution_inclusionCLM (h : Γ ⊆ Γ') (u : ComplexBundleWaveFrontSpace F V Γ) :
    (inclusionCLM h u).toBundleDistribution = u.toBundleDistribution :=
  toBundleDistribution_mk _ _

/-- The inclusions of cones commute with `u ↦ u_ℂ`. -/
@[simp]
theorem toBundleWaveFrontSpace_inclusionCLM (h : Γ ⊆ Γ') (u : ComplexBundleWaveFrontSpace F V Γ) :
    (inclusionCLM h u).toBundleWaveFrontSpace =
      BundleWaveFrontSpace.inclusionCLM h u.toBundleWaveFrontSpace :=
  BundleWaveFrontSpace.ext (by simp)

/-! ### Complex-linear smooth bundle maps -/

section BundleMap

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W] [ContMDiffVectorBundle ∞ G W I]
  {A : ∀ x, V x →L[ℝ] W x}
  (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (A x)))
  (hAI : ∀ x v, A x (Complex.I • v) = Complex.I • A x v)

/-- A **complex-linear smooth bundle map** `A : V → W` acts continuously from `𝓓'_Γ(M; V)` to
`𝓓'_Γ(M; W)`. -/
def mapCLM : ComplexBundleWaveFrontSpace F V Γ →L[ℂ] ComplexBundleWaveFrontSpace G W Γ :=
  clmOfToBundleWaveFrontSpaceEq
    (fun u ↦ mk (BundleDistribution.mapCLM hA u.toBundleDistribution)
      (extendComplexCLM_mapCLM hA hAI u.toBundleDistribution ▸
        (waveFrontSet_mapCLM_subset hA _).trans
          u.waveFrontSet_extendComplexCLM_toBundleDistribution_subset))
    (BundleWaveFrontSpace.mapCLM hA ∘L toBundleWaveFrontSpace) fun u ↦
      BundleWaveFrontSpace.ext (by simp [extendComplexCLM_mapCLM hA hAI])

@[simp]
theorem toBundleDistribution_mapCLM (u : ComplexBundleWaveFrontSpace F V Γ) :
    (mapCLM hA hAI u).toBundleDistribution =
      BundleDistribution.mapCLM hA u.toBundleDistribution :=
  toBundleDistribution_mk _ _

/-- Complex-linear smooth bundle maps commute with `u ↦ u_ℂ`: `(A u)_ℂ = A u_ℂ`. -/
@[simp]
theorem toBundleWaveFrontSpace_mapCLM (u : ComplexBundleWaveFrontSpace F V Γ) :
    (mapCLM hA hAI u).toBundleWaveFrontSpace =
      BundleWaveFrontSpace.mapCLM hA u.toBundleWaveFrontSpace :=
  BundleWaveFrontSpace.ext (by simp [extendComplexCLM_mapCLM hA hAI])

end BundleMap

end ComplexBundleWaveFrontSpace

end TauCeti.BundleDistribution
