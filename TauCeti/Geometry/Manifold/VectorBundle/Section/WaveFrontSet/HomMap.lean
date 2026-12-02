/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.WaveFrontSet
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Topology

/-!
# Bundle homomorphisms acting on distributional sections

Let `A` be a smooth bundle homomorphism from `W₁` to `W₂` over a manifold `M`, that is, a smooth
section of the bundle `Hom(W₁, W₂)`. Precomposition with `A` sends a bundle test `s` with values in
`Hom(W₂, L)`, for a third bundle `L`, to the test `x ↦ s x ∘ A x` with values in `Hom(W₁, L)`, and
this is a continuous linear map for the test topologies (`TauCeti.BundleTest.precompHomCLM`). Its
transpose `T ↦ T ∘ (s ↦ s ∘ A)` (`TauCeti.BundleTest.precompHomDualCLM`) acts on continuous linear
functionals on the tests.

For `L` the density line, the functionals on the tests with values in `Hom(W, L)` are the
distributional sections of `W` (`TauCeti.BundleDistribution`), and the transpose of `A` is the
action of `A` on distributional sections, `u ↦ A u`: on a section `u` the pairing with a test `s`
is the integral of the density `x ↦ s x (u x)`, and `(s ∘ A) (u x) = s (A u x)`. Two cases are the
pairing of a distributional section of `V` with a smooth section `σ` of the dual bundle
`Hom(V, ℝ)`, a scalar distribution, and the product of a scalar distribution with a smooth section
`e` of `V`, the bundle map `ℝ → V`, `r ↦ r e`. They are how distributional sections of a bundle are
read through scalar distributions in local frames.

## Main declarations

* `TauCeti.BundleTest.precompHomCLM`: precomposition of bundle tests with a smooth bundle
  homomorphism, with `TauCeti.BundleTest.precompHomCLM_apply`; it does not enlarge supports
  (`TauCeti.BundleTest.closure_precompHomCLM_ne_zero_subset`).
* `TauCeti.BundleTest.precompHomDualCLM`: its transpose on functionals on bundle tests, with
  `TauCeti.BundleTest.precompHomDualCLM_apply`. On the distributional section of a continuous
  section `u` it gives the distributional section of `x ↦ A x (u x)`
  (`TauCeti.BundleTest.precompHomDualCLM_ofSection`).
* `TauCeti.BundleTest.IsMicrolocallySmoothAt.precompHomDualCLM`,
  `TauCeti.BundleTest.waveFrontSet_precompHomDualCLM_subset`: bundle homomorphisms do not enlarge
  wave front sets, `WF(A u) ⊆ WF(u)`, since they act on sections as operators of order `0`
  (`TauCeti.mapLinearMap_mem_differentialOperators_zero`), whose transposes do not enlarge wave
  front sets (`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_subset`).
-/

public noncomputable section

open Bundle Set Function TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold CompactConvergenceCLM

namespace TauCeti

section General

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F₁ F₂ G : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W₁ : M → Type*} [∀ x, AddCommGroup (W₁ x)] [∀ x, Module ℝ (W₁ x)]
  [∀ x, TopologicalSpace (W₁ x)] [TopologicalSpace (TotalSpace F₁ W₁)]
  [FiberBundle F₁ W₁] [VectorBundle ℝ F₁ W₁]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [∀ x, TopologicalSpace (W₂ x)] [∀ x, IsTopologicalAddGroup (W₂ x)]
  [∀ x, ContinuousSMul ℝ (W₂ x)] [TopologicalSpace (TotalSpace F₂ W₂)]
  [FiberBundle F₂ W₂] [VectorBundle ℝ F₂ W₂]
  {L : M → Type*} [∀ x, AddCommGroup (L x)] [∀ x, Module ℝ (L x)]
  [∀ x, TopologicalSpace (L x)] [∀ x, IsTopologicalAddGroup (L x)]
  [∀ x, ContinuousSMul ℝ (L x)] [TopologicalSpace (TotalSpace G L)]
  [FiberBundle G L] [VectorBundle ℝ G L]

/-- Precomposition with a smooth bundle homomorphism `A : W₁ → W₂` is smooth on the total spaces of
the hom bundles `Hom(W₂, L)` and `Hom(W₁, L)`. -/
private theorem contMDiff_precomp (A : Cₛ^∞⟮I; F₁ →L[ℝ] F₂, fun x ↦ W₁ x →L[ℝ] W₂ x⟯) :
    ContMDiff (I.prod 𝓘(ℝ, F₂ →L[ℝ] G)) (I.prod 𝓘(ℝ, F₁ →L[ℝ] G)) ∞
      (fun p : TotalSpace (F₂ →L[ℝ] G) (fun x ↦ W₂ x →L[ℝ] L x) ↦
        (⟨p.proj, (ContinuousLinearMap.precomp (L p.proj) (A p.proj)).toLinearMap p.snd⟩ :
          TotalSpace (F₁ →L[ℝ] G) (fun x ↦ W₁ x →L[ℝ] L x))) :=
  ContMDiff.clm_bundle_comp (V₂ := W₂) (V₃ := L) contMDiff_id
    (A.contMDiff.comp (contMDiff_proj _))

namespace BundleTest

variable [IsManifold I ∞ M] [LocallyCompactSpace E] [ContMDiffVectorBundle ∞ F₁ W₁ I]
  [ContMDiffVectorBundle ∞ F₂ W₂ I] [ContMDiffVectorBundle ∞ G L I]

variable (G L) in
/-- **Precomposition of bundle tests with a smooth bundle homomorphism** `A : W₁ → W₂`: a test `s`
with values in `Hom(W₂, L)` is sent to the test `x ↦ s x ∘ A x` with values in `Hom(W₁, L)`, as a
continuous linear map for the test topologies. -/
def precompHomCLM (A : Cₛ^∞⟮I; F₁ →L[ℝ] F₂, fun x ↦ W₁ x →L[ℝ] W₂ x⟯) :
    BundleTest I (F₂ →L[ℝ] G) (fun x ↦ W₂ x →L[ℝ] L x) →L[ℝ]
      BundleTest I (F₁ →L[ℝ] G) (fun x ↦ W₁ x →L[ℝ] L x) where
  toLinearMap := (ofCompactlySupported I _ _).toLinearMap ∘ₗ
    (mapLinearMap (fun x ↦ (ContinuousLinearMap.precomp (L x) (A x)).toLinearMap)
      (contMDiff_precomp A)).restrict
      (fun s hs ↦ mem_compactlySupported.2 <| (mem_compactlySupported.1 hs).of_isClosed_subset
        (isClosed_tsupport _) (tsupport_mapLinearMap_subset _ _ s)) ∘ₗ
    (ofCompactlySupported I _ _).symm.toLinearMap
  cont := by
    let := frameTopology (I := I) (n := ∞)
      (fun x : M ↦ trivializationAt (F₂ →L[ℝ] G) (fun x ↦ W₂ x →L[ℝ] L x) x)
      (fun x ↦ ⟨_, (trivializationAt (F₂ →L[ℝ] G) (fun x ↦ W₂ x →L[ℝ] L x) x).open_baseSet⟩)
      fun _ ↦ subset_rfl
    let := frameTopology (I := I) (n := ∞)
      (fun x : M ↦ trivializationAt (F₁ →L[ℝ] G) (fun x ↦ W₁ x →L[ℝ] L x) x)
      (fun x ↦ ⟨_, (trivializationAt (F₁ →L[ℝ] G) (fun x ↦ W₁ x →L[ℝ] L x) x).open_baseSet⟩)
      fun _ ↦ subset_rfl
    have hc := continuous_map_frameTopology (I := I) (n := ∞)
      (fun x ↦ (ContinuousLinearMap.precomp (L x) (A x)).toLinearMap)
      (contMDiff_precomp A)
      (fun x : M ↦ trivializationAt (F₂ →L[ℝ] G) (fun x ↦ W₂ x →L[ℝ] L x) x)
      (fun x ↦ ⟨_, (trivializationAt (F₂ →L[ℝ] G) (fun x ↦ W₂ x →L[ℝ] L x) x).open_baseSet⟩)
      (fun _ ↦ subset_rfl)
      (fun x : M ↦ trivializationAt (F₁ →L[ℝ] G) (fun x ↦ W₁ x →L[ℝ] L x) x)
      (fun x ↦ ⟨_, (trivializationAt (F₁ →L[ℝ] G) (fun x ↦ W₁ x →L[ℝ] L x) x).open_baseSet⟩)
      (fun _ ↦ subset_rfl) fun x ↦ ⟨x, mem_baseSet_trivializationAt _ _ x⟩
    refine (continuous_iff_continuous_comp _).2 fun K ↦ ?_
    -- Precomposition maps the stage of tests supported in `K` into itself, continuously for the
    -- frame topologies.
    refine ((continuous_ofSupportedIn K).comp
      ((hc.comp continuous_subtypeVal).subtype_mk fun s ↦ mem_supportedIn.2 <| by
        simpa only [comp_apply, coe_mapLinearMap] using (tsupport_mapLinearMap_subset
          (fun x ↦ (ContinuousLinearMap.precomp (L x) (A x)).toLinearMap)
          (contMDiff_precomp A) s.val).trans
            (mem_supportedIn.1 s.property))).congr fun s ↦ ?_
    simp [LinearMap.restrict_apply, Subtype.ext_iff, coe_mapLinearMap]

@[simp]
theorem precompHomCLM_apply (A : Cₛ^∞⟮I; F₁ →L[ℝ] F₂, fun x ↦ W₁ x →L[ℝ] W₂ x⟯)
    (s : BundleTest I (F₂ →L[ℝ] G) (fun x ↦ W₂ x →L[ℝ] L x)) (x : M) :
    precompHomCLM G L A s x = (s x).comp (A x) := by
  simp [precompHomCLM, LinearMap.restrict_apply]

/-- Precomposition with a bundle homomorphism does not enlarge the support of a test. -/
theorem closure_precompHomCLM_ne_zero_subset
    (A : Cₛ^∞⟮I; F₁ →L[ℝ] F₂, fun x ↦ W₁ x →L[ℝ] W₂ x⟯)
    (s : BundleTest I (F₂ →L[ℝ] G) (fun x ↦ W₂ x →L[ℝ] L x)) :
    closure {x | precompHomCLM G L A s x ≠ 0} ⊆ closure {x | s x ≠ 0} :=
  closure_mono fun x hx hsx ↦ hx (by simp [hsx])

section Dual

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [ContinuousConstSMul ℝ Z]

variable (G L Z) in
/-- **A smooth bundle homomorphism acting on functionals on bundle tests**: the transpose of
precomposition with `A : W₁ → W₂`, sending a functional `T` on the tests with values in
`Hom(W₁, L)` to `s ↦ T (s ∘ A)`, as a continuous linear map for the topologies of uniform
convergence on compact sets of tests. For `L` the density line this is the action `u ↦ A u` of `A`
on distributional sections. -/
def precompHomDualCLM (A : Cₛ^∞⟮I; F₁ →L[ℝ] F₂, fun x ↦ W₁ x →L[ℝ] W₂ x⟯) :
    (BundleTest I (F₁ →L[ℝ] G) (fun x ↦ W₁ x →L[ℝ] L x) →L_c[ℝ] Z) →L[ℝ]
      BundleTest I (F₂ →L[ℝ] G) (fun x ↦ W₂ x →L[ℝ] L x) →L_c[ℝ] Z :=
  (precompHomCLM G L A).precompCompactConvergenceCLM Z

@[simp]
theorem precompHomDualCLM_apply (A : Cₛ^∞⟮I; F₁ →L[ℝ] F₂, fun x ↦ W₁ x →L[ℝ] W₂ x⟯)
    (T : BundleTest I (F₁ →L[ℝ] G) (fun x ↦ W₁ x →L[ℝ] L x) →L_c[ℝ] Z)
    (s : BundleTest I (F₂ →L[ℝ] G) (fun x ↦ W₂ x →L[ℝ] L x)) :
    precompHomDualCLM G L Z A T s = T (precompHomCLM G L A s) :=
  (rfl)

end Dual

end BundleTest

end General

/-! ### Distributional sections of continuous sections -/

section OfSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {W₁ : M → Type*} [∀ x, AddCommGroup (W₁ x)] [∀ x, Module ℝ (W₁ x)]
  [∀ x, TopologicalSpace (W₁ x)] [TopologicalSpace (TotalSpace F₁ W₁)]
  [FiberBundle F₁ W₁] [VectorBundle ℝ F₁ W₁] [ContMDiffVectorBundle ∞ F₁ W₁ I]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [∀ x, TopologicalSpace (W₂ x)] [∀ x, IsTopologicalAddGroup (W₂ x)]
  [∀ x, ContinuousSMul ℝ (W₂ x)] [TopologicalSpace (TotalSpace F₂ W₂)]
  [FiberBundle F₂ W₂] [VectorBundle ℝ F₂ W₂] [ContMDiffVectorBundle ∞ F₂ W₂ I]

/-- A smooth bundle homomorphism `A` sends the distributional section of a continuous section `u`
to the distributional section of the continuous section `x ↦ A x (u x)`. -/
theorem BundleTest.precompHomDualCLM_ofSection
    (A : Cₛ^∞⟮I; F₁ →L[ℝ] F₂, fun x ↦ W₁ x →L[ℝ] W₂ x⟯) {u : (x : M) → W₁ x}
    (hu : Continuous fun x ↦ TotalSpace.mk' F₁ x (u x)) :
    BundleTest.precompHomDualCLM ℝ (DensityBundle I M) ℝ A (BundleDistribution.ofSection I F₁ u) =
      BundleDistribution.ofSection I F₂ fun x ↦ A x (u x) := by
  have hAu : Continuous fun x ↦ TotalSpace.mk' F₂ x (A x (u x)) :=
    A.contMDiff.continuous.clm_bundle_apply hu
  ext s
  rw [BundleTest.precompHomDualCLM_apply,
    BundleDistribution.ofSection_apply (hu.locallyIntegrableSection I),
    BundleDistribution.ofSection_apply (hAu.locallyIntegrableSection I)]
  simp

end OfSection

/-! ### Wave front sets -/

section WaveFrontSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [LindelofSpace M]
  {F₁ F₂ G : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W₁ : M → Type*} [∀ x, AddCommGroup (W₁ x)] [∀ x, Module ℝ (W₁ x)]
  [∀ x, TopologicalSpace (W₁ x)] [TopologicalSpace (TotalSpace F₁ W₁)]
  [FiberBundle F₁ W₁] [VectorBundle ℝ F₁ W₁] [ContMDiffVectorBundle ∞ F₁ W₁ 𝓘(ℝ, E)]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [∀ x, TopologicalSpace (W₂ x)] [∀ x, IsTopologicalAddGroup (W₂ x)]
  [∀ x, ContinuousSMul ℝ (W₂ x)] [TopologicalSpace (TotalSpace F₂ W₂)]
  [FiberBundle F₂ W₂] [VectorBundle ℝ F₂ W₂] [ContMDiffVectorBundle ∞ F₂ W₂ 𝓘(ℝ, E)]
  {L : M → Type*} [∀ x, AddCommGroup (L x)] [∀ x, Module ℝ (L x)]
  [∀ x, TopologicalSpace (L x)] [∀ x, IsTopologicalAddGroup (L x)]
  [∀ x, ContinuousSMul ℝ (L x)] [TopologicalSpace (TotalSpace G L)]
  [FiberBundle G L] [VectorBundle ℝ G L] [ContMDiffVectorBundle ∞ G L 𝓘(ℝ, E)]

namespace BundleTest

omit [FiniteDimensional ℝ F₁] in
/-- Precomposition with `A` is the action on tests of the bundle map `s ↦ s ∘ A`, an operator of
order `0` between sections of the hom bundles. -/
private theorem precompHomDualCLM_eq_localOperatorDualCLM
    (A : Cₛ^∞⟮𝓘(ℝ, E); F₁ →L[ℝ] F₂, fun x ↦ W₁ x →L[ℝ] W₂ x⟯)
    (T : BundleTest 𝓘(ℝ, E) (F₁ →L[ℝ] G) (fun x ↦ W₁ x →L[ℝ] L x) →L_c[ℝ] ℝ) :
    precompHomDualCLM G L ℝ A T = localOperatorDualCLM
      (mapLinearMap (fun x ↦ (ContinuousLinearMap.precomp (L x) (A x)).toLinearMap)
        (contMDiff_precomp A))
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
        (mapLinearMap_mem_differentialOperators_zero _ _)) T := by
  ext s
  simp only [precompHomDualCLM_apply, localOperatorDualCLM_apply]
  congr 1
  ext x
  simp

/-- **Bundle homomorphisms preserve microlocal smoothness.** If a functional `T` on the tests with
values in `Hom(W₁, L)` is microlocally smooth at a covector, so is `s ↦ T (s ∘ A)`, for a smooth
bundle homomorphism `A : W₁ → W₂`. -/
theorem IsMicrolocallySmoothAt.precompHomDualCLM
    (A : Cₛ^∞⟮𝓘(ℝ, E); F₁ →L[ℝ] F₂, fun x ↦ W₁ x →L[ℝ] W₂ x⟯)
    {T : BundleTest 𝓘(ℝ, E) (F₁ →L[ℝ] G) (fun x ↦ W₁ x →L[ℝ] L x) →L_c[ℝ] ℝ} {x : M}
    {ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (h : IsMicrolocallySmoothAt T x ξ) :
    IsMicrolocallySmoothAt (precompHomDualCLM G L ℝ A T) x ξ := by
  rw [precompHomDualCLM_eq_localOperatorDualCLM]
  exact h.localOperatorDualCLM (mapLinearMap_mem_differentialOperators_zero _ _)

/-- **Bundle homomorphisms do not enlarge wave front sets**: the wave front set of
`s ↦ T (s ∘ A)` lies in that of `T`. For distributional sections, `WF(A u) ⊆ WF(u)`. -/
theorem waveFrontSet_precompHomDualCLM_subset
    (A : Cₛ^∞⟮𝓘(ℝ, E); F₁ →L[ℝ] F₂, fun x ↦ W₁ x →L[ℝ] W₂ x⟯)
    (T : BundleTest 𝓘(ℝ, E) (F₁ →L[ℝ] G) (fun x ↦ W₁ x →L[ℝ] L x) →L_c[ℝ] ℝ) :
    waveFrontSet 𝓘(ℝ, E) (precompHomDualCLM G L ℝ A T) ⊆ waveFrontSet 𝓘(ℝ, E) T :=
  fun _ hp ↦ mem_waveFrontSet_iff.2 ⟨(mem_waveFrontSet_iff.1 hp).1,
    fun h ↦ (mem_waveFrontSet_iff.1 hp).2 (h.precompHomDualCLM A)⟩

end BundleTest

end WaveFrontSet

end TauCeti
