/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ConstSMul
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Density
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap.Ext

/-!
# Densities with values in a complex bundle with wave front set in a cone

Let `V → M` be a smooth complex vector bundle of finite rank over a manifold without boundary
modelled on a finite-dimensional real inner product space, and let `Γ` be a set of covectors of
`M`, typically a closed cone of nonzero covectors. For `V = B*`, the dual of a complex bundle `B`,
the continuous real functionals `T` on the tests of `V` are the distribution densities on `M` with
values in `B`. Such a `T` is the real part of exactly one complex-linear functional
`T_ℂ s = T s - i T (i s)` (`CompactConvergenceCLM.extendComplexCLM`), and `T_ℂ` carries the finer
microlocal information: `WF(T) = WF(T_ℂ) ∪ -WF(T_ℂ)` is symmetric under `ξ ↦ -ξ`, while `WF(T_ℂ)`
need not be (`TauCeti.BundleTest.waveFrontSet_eq_waveFrontSet_extendComplexCLM_union`). This file
defines Hörmander's space `𝓓'_Γ` of the functionals `T` with `WF(T_ℂ) ⊆ Γ`, with its *normal
topology* (`TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace F V Γ`). It is the counterpart
for densities of the space `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace` of
distributional sections of a complex bundle, whose tests carry an extra density factor, and it is
the space on which densities are pushed forward.

The space `𝓓'_Γ` of complex-valued functionals on the tests of the real bundle underlying `V`
(`TauCeti.BundleTest.BundleDensityWaveFrontSpace F V ℂ Γ`) consists of the densities with values in
the complexification `B ⊗_ℝ ℂ`. The functionals `T_ℂ` are its elements `S` with `S (i s) = i S s`.
So `T ↦ T_ℂ` identifies the space defined here with a closed complex subspace, and the normal
topology is the topology of this subspace
(`TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.isClosedEmbedding_toBundleDensityWaveFrontSpace`).
A complex scalar `c` acts on a functional `T` through the fibres of `V`, as `s ↦ T (c s)`
(`TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.toFunctional_smul`).

A complex-linear smooth bundle map `ϕ : V → W` gives a continuous complex-linear map `T ↦ T ∘ ϕ`
from `𝓓'_Γ(M; W)` to `𝓓'_Γ(M; V)`, for every `Γ`
(`TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.precompMapCLM`). Since
`(T ∘ ϕ)_ℂ = T_ℂ ∘ ϕ` (`TauCeti.BundleTest.extendComplexCLM_precompCompactConvergenceCLM_mapCLM`),
its continuity follows from that of
`TauCeti.BundleTest.BundleDensityWaveFrontSpace.precompMapCLM` with values in `ℂ`. The construction
follows that of `TauCeti.BundleDistribution.ComplexBundleWaveFrontSpace.mapCLM`, the action of a
complex-linear smooth bundle map on distributional sections.

## Main declarations

* `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace F V Γ`: the space `𝓓'_Γ` of real
  functionals on the tests of a complex bundle with its normal topology, with
  `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.toFunctional` and
  `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.mk`.
* `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.toBundleDensityWaveFrontSpace`: the closed
  embedding `T ↦ T_ℂ`, whose range is described by
  `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.mem_range_toBundleDensityWaveFrontSpace_iff`.
* `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.continuous_iff`,
  `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.tendsto_nhds_iff`: continuity and
  convergence are those of the complex-linear extensions.
* `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.clmOfToBundleDensityWaveFrontSpaceEq`: a
  map into `𝓓'_Γ` whose complex-linear extensions are given by a continuous linear map is itself a
  continuous linear map.
* `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.supportedIn`: the members of `𝓓'_Γ`
  supported in a set.
* `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.precompMapCLM` and
  `TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.precompMapSupportedInCLM`: precomposition
  with a complex-linear smooth bundle map, on `𝓓'_Γ` and on its members supported in a set.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities with values in complex vector bundles) and §8.2
  (the space `𝓓'_Γ`, Definition 8.2.2, and its definition for vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology).
-/

public section

noncomputable section

open Bundle CompactConvergenceCLM Filter Set Function
open scoped Manifold ContDiff Topology CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V I]

/-! ### The space `𝓓'_Γ` of densities with values in a complex bundle -/

variable (F V) in
/-- The complex subspace of the space `𝓓'_Γ` of complex-valued functionals on the tests of `V`
which consists of the complex-linear functionals `S`, those with `S (i s) = i S s`. -/
def complexLinearSubmodule (Γ : Set (CotangentBundle I M)) :
    Submodule ℂ (BundleDensityWaveFrontSpace F V ℂ Γ) where
  carrier := {S | precompSMulCLM (RingHom.id ℝ) ℂ Complex.I S.toFunctional =
    Complex.I • S.toFunctional}
  add_mem' {S T} hS hT := by
    rw [mem_ofPred_eq] at hS hT ⊢
    rw [map_add, map_add, hS, hT, smul_add]
  zero_mem' := by
    rw [mem_ofPred_eq, map_zero, map_zero]
    ext s
    rw [_root_.smul_apply, _root_.zero_apply, smul_zero]
  smul_mem' c S hS := by
    rw [mem_ofPred_eq] at hS ⊢
    ext s
    have hs := DFunLike.congr_fun hS s
    rw [precompSMulCLM_apply, _root_.smul_apply] at hs
    rw [map_smul, precompSMulCLM_apply, _root_.smul_apply, _root_.smul_apply, _root_.smul_apply,
      hs, smul_comm]

omit [LindelofSpace M] in
/-- The elements of `complexLinearSubmodule F V Γ` are the functionals on which multiplication by
`i` on the fibres is multiplication of the values by `i`. -/
theorem mem_complexLinearSubmodule_iff_precompSMulCLM_eq {Γ : Set (CotangentBundle I M)}
    {S : BundleDensityWaveFrontSpace F V ℂ Γ} :
    S ∈ complexLinearSubmodule F V Γ ↔
      precompSMulCLM (RingHom.id ℝ) ℂ Complex.I S.toFunctional = Complex.I • S.toFunctional :=
  Iff.rfl

omit [LindelofSpace M] in
/-- The elements of `complexLinearSubmodule F V Γ` are the complex-linear extensions `T_ℂ`. -/
theorem mem_complexLinearSubmodule_iff {Γ : Set (CotangentBundle I M)}
    {S : BundleDensityWaveFrontSpace F V ℂ Γ} :
    S ∈ complexLinearSubmodule F V Γ ↔
      S.toFunctional ∈ range (extendComplexCLM : (BundleTest I F V →L_c[ℝ] ℝ) →L[ℝ] _) := by
  rw [mem_range_extendComplexCLM_iff, mem_complexLinearSubmodule_iff_precompSMulCLM_eq]

variable (F V) in
/-- The complex-linear functionals form a closed subspace of `𝓓'_Γ`: they are the functionals `S`
whose contractions satisfy `⟨S, i s⟩ = i ⟨S, s⟩` for all smooth sections `s` of `V`. -/
theorem isClosed_complexLinearSubmodule (Γ : Set (CotangentBundle I M)) :
    IsClosed (complexLinearSubmodule F V Γ : Set (BundleDensityWaveFrontSpace F V ℂ Γ)) := by
  -- The tests `i (φ s)` and `φ (i s)` agree.
  have hs (s : Cₛ^∞⟮I; F, V⟯) (φ : BundleTest I ℝ (Trivial M ℝ)) :
      Complex.I • smulSectionCLM s φ = smulSectionCLM (Complex.I • s) φ :=
    BundleTest.ext fun x ↦ by
      rw [smul_apply_of_normedAlgebra, smulSectionCLM_apply, smulSectionCLM_apply,
        ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, smul_comm]
  have h : (complexLinearSubmodule F V Γ : Set (BundleDensityWaveFrontSpace F V ℂ Γ)) =
      ⋂ s : Cₛ^∞⟮I; F, V⟯, {S | BundleDensityWaveFrontSpace.contractCLM (Complex.I • s) S =
        (Complex.I • BundleDensityWaveFrontSpace.contractCLM s) S} := by
    ext S
    simp only [SetLike.mem_coe, mem_complexLinearSubmodule_iff_precompSMulCLM_eq, mem_iInter,
      mem_ofPred_eq]
    refine ⟨fun h s ↦ ChartWaveFrontSpace.ext ?_,
      fun h ↦ eq_of_forall_smulSectionCLM_eq fun s φ ↦ ?_⟩
    · simp only [_root_.smul_apply, ChartWaveFrontSpace.toFunctional_smul,
        BundleDensityWaveFrontSpace.toFunctional_contractCLM]
      ext φ
      rw [smulSectionDualCLM_apply, _root_.smul_apply, smulSectionDualCLM_apply, ← hs,
        ← precompSMulCLM_apply (σ := RingHom.id ℝ), h, _root_.smul_apply]
    · have hφ := DFunLike.congr_fun (congrArg ChartWaveFrontSpace.toFunctional (h s)) φ
      rw [precompSMulCLM_apply, hs, _root_.smul_apply]
      simpa using hφ
  rw [h]
  exact isClosed_iInter fun s ↦ isClosed_eq (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _)

variable (F V) in
/-- **Hörmander's space `𝓓'_Γ` of densities with values in a complex bundle**, with the *normal
topology*: the space of the continuous real functionals `T` on the tests of the complex bundle `V`
whose complex-linear extension `T_ℂ` (`CompactConvergenceCLM.extendComplexCLM`) has wave front set
in `Γ`, with the coarsest topology for which `T ↦ T_ℂ` is continuous into the space
`TauCeti.BundleTest.BundleDensityWaveFrontSpace F V ℂ Γ` of complex-valued functionals with its
normal topology. For `V = B*` these are the distribution densities with values in the complex
bundle `B`. It is a complex vector space, with complex scalars acting through the fibres of `V`. -/
def ComplexBundleDensityWaveFrontSpace (Γ : Set (CotangentBundle I M)) : Type _ :=
  complexLinearSubmodule F V Γ

namespace ComplexBundleDensityWaveFrontSpace

variable {Γ Γ' : Set (CotangentBundle I M)}

instance : AddCommGroup (ComplexBundleDensityWaveFrontSpace F V Γ) :=
  inferInstanceAs (AddCommGroup (complexLinearSubmodule F V Γ))

instance : Module ℂ (ComplexBundleDensityWaveFrontSpace F V Γ) :=
  inferInstanceAs (Module ℂ (complexLinearSubmodule F V Γ))

/-- The **normal topology** on `𝓓'_Γ`, induced by `T ↦ T_ℂ` from the normal topology on
complex-valued functionals. -/
instance : TopologicalSpace (ComplexBundleDensityWaveFrontSpace F V Γ) :=
  inferInstanceAs (TopologicalSpace (complexLinearSubmodule F V Γ))

instance : IsTopologicalAddGroup (ComplexBundleDensityWaveFrontSpace F V Γ) :=
  inferInstanceAs (IsTopologicalAddGroup (complexLinearSubmodule F V Γ))

instance : ContinuousSMul ℂ (ComplexBundleDensityWaveFrontSpace F V Γ) :=
  inferInstanceAs (ContinuousSMul ℂ (complexLinearSubmodule F V Γ))

instance : T2Space (ComplexBundleDensityWaveFrontSpace F V Γ) :=
  inferInstanceAs (T2Space (complexLinearSubmodule F V Γ))

/-- The complex-linear extension `T ↦ T_ℂ`, as a continuous complex-linear map from `𝓓'_Γ` to the
complex-valued functionals with wave front set in `Γ`. It is a closed embedding
(`TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.isClosedEmbedding_toBundleDensityWaveFrontSpace`).
-/
def toBundleDensityWaveFrontSpace :
    ComplexBundleDensityWaveFrontSpace F V Γ →L[ℂ] BundleDensityWaveFrontSpace F V ℂ Γ :=
  (complexLinearSubmodule F V Γ).subtypeL

/-- The range of `T ↦ T_ℂ` is the subspace of complex-linear functionals. -/
theorem range_toBundleDensityWaveFrontSpace :
    LinearMap.range (toBundleDensityWaveFrontSpace :
      ComplexBundleDensityWaveFrontSpace F V Γ →L[ℂ] _).toLinearMap =
        complexLinearSubmodule F V Γ :=
  Submodule.range_subtype _

/-- A complex-valued functional `S` with wave front set in `Γ` is of the form `T_ℂ` exactly when
multiplication by `i` on the fibres acts on it as multiplication of its values by `i`. -/
theorem mem_range_toBundleDensityWaveFrontSpace_iff {S : BundleDensityWaveFrontSpace F V ℂ Γ} :
    S ∈ LinearMap.range (toBundleDensityWaveFrontSpace :
        ComplexBundleDensityWaveFrontSpace F V Γ →L[ℂ] _).toLinearMap ↔
      precompSMulCLM (RingHom.id ℝ) ℂ Complex.I S.toFunctional = Complex.I • S.toFunctional := by
  rw [range_toBundleDensityWaveFrontSpace, mem_complexLinearSubmodule_iff_precompSMulCLM_eq]

/-- The underlying real functional `T` of an element of `𝓓'_Γ`. -/
def toFunctional : ComplexBundleDensityWaveFrontSpace F V Γ →ₗ[ℝ] BundleTest I F V →L_c[ℝ] ℝ :=
  (Complex.reCLM.postcompCompactConvergenceCLM _).toLinearMap ∘ₗ
    (BundleDensityWaveFrontSpace.toFunctional ∘ₗ
      toBundleDensityWaveFrontSpace.toLinearMap).restrictScalars ℝ

/-- The real functional of `u` is defined as the real part of its complex-linear extension. -/
private theorem toFunctional_eq_postcomp (u : ComplexBundleDensityWaveFrontSpace F V Γ) :
    u.toFunctional = Complex.reCLM.postcompCompactConvergenceCLM _
      u.toBundleDensityWaveFrontSpace.toFunctional :=
  (rfl)

/-- The functional underlying `toBundleDensityWaveFrontSpace u` is the complex-linear extension of
the real functional of `u`. -/
@[simp]
theorem toFunctional_toBundleDensityWaveFrontSpace
    (u : ComplexBundleDensityWaveFrontSpace F V Γ) :
    u.toBundleDensityWaveFrontSpace.toFunctional = extendComplexCLM u.toFunctional := by
  obtain ⟨T, hT⟩ := mem_complexLinearSubmodule_iff.1
    (range_toBundleDensityWaveFrontSpace.le (LinearMap.mem_range_self _ u))
  rw [ContinuousLinearMap.coe_coe] at hT
  rw [toFunctional_eq_postcomp, ← hT, re_postcomp_extendComplexCLM]

theorem toBundleDensityWaveFrontSpace_injective :
    Injective (toBundleDensityWaveFrontSpace : ComplexBundleDensityWaveFrontSpace F V Γ → _) :=
  Subtype.val_injective

theorem toFunctional_injective :
    Injective (toFunctional : ComplexBundleDensityWaveFrontSpace F V Γ → _) := fun u v h ↦
  toBundleDensityWaveFrontSpace_injective <| BundleDensityWaveFrontSpace.ext <| by simp [h]

@[ext]
theorem ext {u v : ComplexBundleDensityWaveFrontSpace F V Γ}
    (h : u.toFunctional = v.toFunctional) : u = v :=
  toFunctional_injective h

/-- Complex scalars act on `𝓓'_Γ` through the fibres of `V`: `c T` is `s ↦ T (c s)`. -/
@[simp]
theorem toFunctional_smul (c : ℂ) (u : ComplexBundleDensityWaveFrontSpace F V Γ) :
    (c • u).toFunctional = precompSMulCLM (RingHom.id ℝ) ℝ c u.toFunctional := by
  refine extendComplexCLM_injective ?_
  rw [← toFunctional_toBundleDensityWaveFrontSpace, map_smul, extendComplexCLM_precompSMulCLM,
    BundleDensityWaveFrontSpace.toFunctional_smul, toFunctional_toBundleDensityWaveFrontSpace]

/-- The complex-linear extension of an element of `𝓓'_Γ` has wave front set in `Γ`. -/
theorem waveFrontSet_extendComplexCLM_toFunctional_subset
    (u : ComplexBundleDensityWaveFrontSpace F V Γ) :
    waveFrontSet I (extendComplexCLM u.toFunctional) ⊆ Γ :=
  toFunctional_toBundleDensityWaveFrontSpace u ▸
    u.toBundleDensityWaveFrontSpace.waveFrontSet_toFunctional_subset

/-- A real functional whose complex-linear extension has wave front set in `Γ`, as an element of
`𝓓'_Γ`. -/
def mk (T : BundleTest I F V →L_c[ℝ] ℝ) (hT : waveFrontSet I (extendComplexCLM T) ⊆ Γ) :
    ComplexBundleDensityWaveFrontSpace F V Γ :=
  ⟨BundleDensityWaveFrontSpace.mk (extendComplexCLM T) hT,
    mem_complexLinearSubmodule_iff.2 (by simp)⟩

@[simp]
theorem toBundleDensityWaveFrontSpace_mk (T : BundleTest I F V →L_c[ℝ] ℝ)
    (hT : waveFrontSet I (extendComplexCLM T) ⊆ Γ) :
    (mk T hT).toBundleDensityWaveFrontSpace =
      BundleDensityWaveFrontSpace.mk (extendComplexCLM T) hT :=
  (rfl)

@[simp]
theorem toFunctional_mk (T : BundleTest I F V →L_c[ℝ] ℝ)
    (hT : waveFrontSet I (extendComplexCLM T) ⊆ Γ) : (mk T hT).toFunctional = T :=
  extendComplexCLM_injective <| by
    rw [← toFunctional_toBundleDensityWaveFrontSpace, toBundleDensityWaveFrontSpace_mk,
      BundleDensityWaveFrontSpace.toFunctional_mk]

@[simp]
theorem mk_toFunctional (u : ComplexBundleDensityWaveFrontSpace F V Γ) :
    mk u.toFunctional u.waveFrontSet_extendComplexCLM_toFunctional_subset = u :=
  ext (by simp)

/-- The functionals in `𝓓'_Γ` are those whose complex-linear extension has wave front set in
`Γ`. -/
theorem mem_range_toFunctional_iff {T : BundleTest I F V →L_c[ℝ] ℝ} :
    T ∈ LinearMap.range (toFunctional : ComplexBundleDensityWaveFrontSpace F V Γ →ₗ[ℝ] _) ↔
      waveFrontSet I (extendComplexCLM T) ⊆ Γ :=
  ⟨by rintro ⟨u, rfl⟩; exact u.waveFrontSet_extendComplexCLM_toFunctional_subset,
    fun h ↦ ⟨mk T h, by simp⟩⟩

/-! ### The normal topology -/

/-- The map `T ↦ T_ℂ` identifies `𝓓'_Γ` with a closed subspace of the space of complex-valued
functionals with wave front set in `Γ`. -/
theorem isClosedEmbedding_toBundleDensityWaveFrontSpace :
    Topology.IsClosedEmbedding
      (toBundleDensityWaveFrontSpace : ComplexBundleDensityWaveFrontSpace F V Γ → _) :=
  (isClosed_complexLinearSubmodule F V Γ).isClosedEmbedding_subtypeVal

/-- **Continuity into `𝓓'_Γ`** is continuity of the complex-linear extensions. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X]
    {f : X → ComplexBundleDensityWaveFrontSpace F V Γ} :
    Continuous f ↔ Continuous fun a ↦ (f a).toBundleDensityWaveFrontSpace :=
  isClosedEmbedding_toBundleDensityWaveFrontSpace.isInducing.continuous_iff

/-- **Convergence in `𝓓'_Γ`** is convergence of the complex-linear extensions. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι}
    {f : ι → ComplexBundleDensityWaveFrontSpace F V Γ}
    {u : ComplexBundleDensityWaveFrontSpace F V Γ} :
    Tendsto f l (𝓝 u) ↔ Tendsto (fun i ↦ (f i).toBundleDensityWaveFrontSpace) l
      (𝓝 u.toBundleDensityWaveFrontSpace) :=
  isClosedEmbedding_toBundleDensityWaveFrontSpace.isInducing.tendsto_nhds_iff

section OfToBundleDensityWaveFrontSpaceEq

variable {D : Type*} [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
  (f : D → ComplexBundleDensityWaveFrontSpace F V Γ)
  (L : D →L[ℂ] BundleDensityWaveFrontSpace F V ℂ Γ)
  (h : ∀ d, (f d).toBundleDensityWaveFrontSpace = L d)

/-- A map `f` into `𝓓'_Γ` whose complex-linear extensions `(f d)_ℂ = L d` are the values of a
continuous linear map `L`, as a continuous linear map. -/
def clmOfToBundleDensityWaveFrontSpaceEq : D →L[ℂ] ComplexBundleDensityWaveFrontSpace F V Γ where
  toFun := f
  map_add' a b := toBundleDensityWaveFrontSpace_injective (by simp only [map_add, h])
  map_smul' c a := toBundleDensityWaveFrontSpace_injective (by
    simp only [map_smul, h, RingHom.id_apply])
  cont := continuous_iff.2 (L.continuous.congr fun d ↦ (h d).symm)

@[simp]
theorem coe_clmOfToBundleDensityWaveFrontSpaceEq :
    ⇑(clmOfToBundleDensityWaveFrontSpaceEq f L h) = f :=
  (rfl)

end OfToBundleDensityWaveFrontSpaceEq

/-- The inclusion `𝓓'_Γ → 𝓓'_Γ'` for `Γ ⊆ Γ'`, a continuous linear map. -/
def inclusionCLM (h : Γ ⊆ Γ') :
    ComplexBundleDensityWaveFrontSpace F V Γ →L[ℂ] ComplexBundleDensityWaveFrontSpace F V Γ' :=
  clmOfToBundleDensityWaveFrontSpaceEq
    (fun u ↦ mk u.toFunctional (u.waveFrontSet_extendComplexCLM_toFunctional_subset.trans h))
    (BundleDensityWaveFrontSpace.inclusionCLM h ∘L toBundleDensityWaveFrontSpace) fun u ↦
      BundleDensityWaveFrontSpace.ext (by simp)

@[simp]
theorem toFunctional_inclusionCLM (h : Γ ⊆ Γ') (u : ComplexBundleDensityWaveFrontSpace F V Γ) :
    (inclusionCLM h u).toFunctional = u.toFunctional :=
  toFunctional_mk _ _

/-- The inclusions of cones commute with `T ↦ T_ℂ`. -/
@[simp]
theorem toBundleDensityWaveFrontSpace_inclusionCLM (h : Γ ⊆ Γ')
    (u : ComplexBundleDensityWaveFrontSpace F V Γ) :
    (inclusionCLM h u).toBundleDensityWaveFrontSpace =
      BundleDensityWaveFrontSpace.inclusionCLM h u.toBundleDensityWaveFrontSpace :=
  BundleDensityWaveFrontSpace.ext (by simp)

/-! ### Members supported in a set -/

variable (F V Γ) in
/-- The members of `𝓓'_Γ` supported in a set `C`, as a complex subspace. With the subspace topology,
this is the carrier on which the pushforward along a map proper on `C` is continuous
(`TauCeti.BundleTest.ComplexBundleDensityWaveFrontSpace.pushforwardCLM`). -/
def supportedIn (C : Set M) : Submodule ℂ (ComplexBundleDensityWaveFrontSpace F V Γ) :=
  (BundleDensityWaveFrontSpace.supportedIn F V ℂ Γ C).comap
    toBundleDensityWaveFrontSpace.toLinearMap

@[simp]
theorem mem_supportedIn {C : Set M} {u : ComplexBundleDensityWaveFrontSpace F V Γ} :
    u ∈ supportedIn F V Γ C ↔ dsupport ⇑u.toFunctional ⊆ C := by
  rw [supportedIn, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    BundleDensityWaveFrontSpace.mem_supportedIn, toFunctional_toBundleDensityWaveFrontSpace,
    dsupport_extendComplexCLM]

variable (F V Γ) in
/-- The complex-linear extension `T ↦ T_ℂ` on the members of `𝓓'_Γ` supported in `C`. It has values
in the complex-valued functionals supported in `C`, since `T_ℂ` has the support of `T`. -/
def supportedInToBundleDensityWaveFrontSpace (C : Set M) :
    supportedIn F V Γ C →L[ℂ] BundleDensityWaveFrontSpace.supportedIn F V ℂ Γ C :=
  toBundleDensityWaveFrontSpace.restrict fun _ hu ↦ hu

@[simp]
theorem coe_supportedInToBundleDensityWaveFrontSpace {C : Set M} (u : supportedIn F V Γ C) :
    (supportedInToBundleDensityWaveFrontSpace F V Γ C u : BundleDensityWaveFrontSpace F V ℂ Γ) =
      u.val.toBundleDensityWaveFrontSpace :=
  (rfl)

/-! ### Precomposition with a complex-linear smooth bundle map -/

section Precomp

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]
  [ContMDiffVectorBundle ∞ G W I]
  {C : Set M}
  (ϕ : ∀ x, V x →ₗ[ℝ] W x)
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F V ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G W)))
  (hϕI : ∀ x v, ϕ x (Complex.I • v) = Complex.I • ϕ x v)

include hϕI in
/-- The functional `(T ∘ ϕ)_ℂ = T_ℂ ∘ ϕ` is that of the precomposition of `T_ℂ` with `ϕ` on
Hörmander's space of complex-valued functionals. -/
private theorem extendComplexCLM_precomp_toFunctional
    (u : ComplexBundleDensityWaveFrontSpace G W Γ) :
    extendComplexCLM ((mapCLM ϕ hϕ).precompCompactConvergenceCLM ℝ u.toFunctional) =
      (BundleDensityWaveFrontSpace.precompMapCLM ϕ hϕ
        u.toBundleDensityWaveFrontSpace).toFunctional := by
  rw [extendComplexCLM_precompCompactConvergenceCLM_mapCLM hϕ hϕI,
    BundleDensityWaveFrontSpace.toFunctional_precompMapCLM,
    toFunctional_toBundleDensityWaveFrontSpace]

/-- **Precomposition with a complex-linear smooth bundle map is continuous in the normal topology.**
For a smooth family of complex-linear maps `ϕ x : V x → W x`, the map `T ↦ T ∘ ϕ` is a continuous
complex-linear map from `𝓓'_Γ(M; W)` to `𝓓'_Γ(M; V)`. For `V = B₂*`, `W = B₁*` and
`ϕ x τ = τ ∘ A x` this is the action of a smooth map `A` of complex bundles from `B₁` to `B₂` on the
distribution densities with values in `B₁`. -/
def precompMapCLM :
    ComplexBundleDensityWaveFrontSpace G W Γ →L[ℂ] ComplexBundleDensityWaveFrontSpace F V Γ :=
  clmOfToBundleDensityWaveFrontSpaceEq
    (fun u ↦ mk ((mapCLM ϕ hϕ).precompCompactConvergenceCLM ℝ u.toFunctional)
      (extendComplexCLM_precomp_toFunctional ϕ hϕ hϕI u ▸
        BundleDensityWaveFrontSpace.waveFrontSet_toFunctional_subset _))
    (BundleDensityWaveFrontSpace.precompMapCLM ϕ hϕ ∘L toBundleDensityWaveFrontSpace) fun u ↦
      BundleDensityWaveFrontSpace.ext (by
        rw [toFunctional_toBundleDensityWaveFrontSpace, toFunctional_mk,
          extendComplexCLM_precomp_toFunctional ϕ hϕ hϕI, ContinuousLinearMap.comp_apply])

/-- The functional underlying `precompMapCLM ϕ hϕ hϕI u` is `T ∘ ϕ`, for the functional `T` of
`u`. -/
@[simp]
theorem toFunctional_precompMapCLM (u : ComplexBundleDensityWaveFrontSpace G W Γ) :
    (precompMapCLM ϕ hϕ hϕI u).toFunctional =
      (mapCLM ϕ hϕ).precompCompactConvergenceCLM ℝ u.toFunctional := by
  rw [precompMapCLM, coe_clmOfToBundleDensityWaveFrontSpaceEq, toFunctional_mk]

/-- Precomposition with a complex-linear bundle map commutes with `T ↦ T_ℂ`:
`(T ∘ ϕ)_ℂ = T_ℂ ∘ ϕ`. -/
@[simp]
theorem toBundleDensityWaveFrontSpace_precompMapCLM
    (u : ComplexBundleDensityWaveFrontSpace G W Γ) :
    (precompMapCLM ϕ hϕ hϕI u).toBundleDensityWaveFrontSpace =
      BundleDensityWaveFrontSpace.precompMapCLM ϕ hϕ u.toBundleDensityWaveFrontSpace :=
  BundleDensityWaveFrontSpace.ext (by
    rw [toFunctional_toBundleDensityWaveFrontSpace, toFunctional_precompMapCLM,
      extendComplexCLM_precomp_toFunctional ϕ hϕ hϕI])

/-- Precomposition with the identity bundle map is the identity. -/
@[simp]
theorem precompMapCLM_id (u : ComplexBundleDensityWaveFrontSpace F V Γ) :
    precompMapCLM (fun x ↦ (LinearMap.id : V x →ₗ[ℝ] V x)) contMDiff_id (fun _ _ ↦ rfl) u = u :=
  toBundleDensityWaveFrontSpace_injective (by
    rw [toBundleDensityWaveFrontSpace_precompMapCLM, BundleDensityWaveFrontSpace.precompMapCLM_id])

/-- Precomposition with a complex-linear smooth bundle map `ϕ` from `V` to `W`, as a continuous
complex-linear map between the members of `𝓓'_Γ` supported in a fixed set `C`: the support of
`T ∘ ϕ` lies in that of `T`. -/
def precompMapSupportedInCLM : supportedIn G W Γ C →L[ℂ] supportedIn F V Γ C :=
  (precompMapCLM ϕ hϕ hϕI).restrict fun u hu ↦ mem_supportedIn.2 <| by
    rw [toFunctional_precompMapCLM]
    exact (dsupport_precompCompactConvergenceCLM_mapCLM_subset ϕ hϕ _).trans (mem_supportedIn.1 hu)

@[simp]
theorem coe_precompMapSupportedInCLM (u : supportedIn G W Γ C) :
    (precompMapSupportedInCLM ϕ hϕ hϕI u : ComplexBundleDensityWaveFrontSpace F V Γ) =
      precompMapCLM ϕ hϕ hϕI u :=
  (rfl)

end Precomp

end ComplexBundleDensityWaveFrontSpace

end TauCeti.BundleTest
