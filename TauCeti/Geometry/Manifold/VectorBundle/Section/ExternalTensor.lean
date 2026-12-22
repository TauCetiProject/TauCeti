/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SmulLeft
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.CompactSupport
public import TauCeti.Analysis.Distribution.TestFunction.Prod

/-!
# External tensor products of bundle tests

Let `V → M` and `W → N` be finite-rank smooth real vector bundles. The external tensor product of
a bundle test `s` of `V` and a bundle test `t` of `W` is the bundle test

`(s ⊠ t)(x, y) = s x ⊗ t y`

of the external tensor product bundle `V ⊠ W` over `M × N` (`TauCeti.BundleTest.externalTensor`).
It is bilinear (`TauCeti.BundleTest.externalTensorₗ`), supported in the product of the supports
(`TauCeti.BundleTest.tsupport_externalTensor_subset`), and multiplying it by `(x, y) ↦ f x * g y`
multiplies the factors by `f` and `g` (`TauCeti.BundleTest.smulLeftCLM_mulProd_externalTensor`).
It is continuous in each factor for the test topologies
(`TauCeti.BundleTest.externalTensorRightCLM`, `TauCeti.BundleTest.externalTensorLeftCLM`): with
`t` fixed, `s ↦ s ⊠ t` is the pullback of `s` along the first projection `M × N → M` followed by
the smooth fibre maps `v ↦ v ⊗ t y`, and it sends the tests supported in a compact set `K` to tests
supported in `K × supp t`.

In a product chart `c × d` with the frame of `V ⊠ W` induced by frames `t` of `V` and `t'` of `W`
(`Bundle.Trivialization.externalTensor`), extending the test function
`(u, u') ↦ ψ u' φ u • (v ⊗ w)` gives the external tensor product of the extensions of `φ • v`
through `c` and `t` and of `ψ • w` through `d` and `t'`
(`Bundle.Trivialization.chartTestCLM_externalTensor_prodSMulCLM`). This is how statements about
tests of `V ⊠ W` reduce to statements about scalar test functions in product charts.

Fibrewise linear equivalences `φ x : V x ≃ V' x` that read as smooth families of continuous linear
maps in the preferred frames, in both directions, transport the bundle tests of `V ⊠ W` to those of
`V' ⊠ W` along `φ ⊗ id` (`TauCeti.BundleTest.externalTensorRTensorCLE`), sending `s ⊠ t` to
`φ s ⊠ t`.

External tensor products of bundle tests are the tests on which a distributional kernel with
coefficients in vector bundles is evaluated, as tensor products of scalar tests
(`TauCeti.BundleTest.tensor`) are for scalar kernels.

## Main declarations

* `TauCeti.BundleTest.externalTensor`: the external tensor product `s ⊠ t` of bundle tests.
* `TauCeti.BundleTest.externalTensor_apply`: its values `s x ⊗ t y`.
* `TauCeti.BundleTest.externalTensorRightCLM`, `TauCeti.BundleTest.externalTensorLeftCLM`: the
  external tensor product with a fixed test on the right or on the left, as continuous linear
  maps.
* `Bundle.Trivialization.chartTestCLM_externalTensor_prodSMulCLM`: chart extensions of tensor
  products of test functions in product charts.
* `TauCeti.BundleTest.externalTensorRTensorCLE`: the transport of bundle tests of `V ⊠ W` along
  `φ ⊗ id`.
-/

public noncomputable section

open Bundle Set Function ContMDiffSection ContinuousLinearMap
open scoped ContDiff Manifold TensorProduct Distributions

namespace TauCeti.BundleTest

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]

/-- The **external tensor product** `(s ⊠ t)(x, y) = s x ⊗ t y` of a bundle test `s` of `V` over
`M` and a bundle test `t` of `W` over `N`, a bundle test of `V ⊠ W` over `M × N`. -/
def externalTensor (s : BundleTest I F V) (t : BundleTest J G W) :
    BundleTest (I.prod J) (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W) :=
  ofCompactlySupported _ _ _
    ⟨((ofCompactlySupported I F V).symm s).val.externalTensor
        ((ofCompactlySupported J G W).symm t).val,
      mem_compactlySupported.2 <|
        (s.isCompact_tsupport.prod t.isCompact_tsupport).of_isClosed_subset
        (ContMDiffSection.isClosed_tsupport _) (by
          simpa only [tsupport_def] using ContMDiffSection.tsupport_externalTensor_subset _ _)⟩

/-- The external tensor product of bundle tests is `(s ⊠ t)(x, y) = s x ⊗ t y`. -/
@[simp]
theorem externalTensor_apply (s : BundleTest I F V) (t : BundleTest J G W) (p : M × N) :
    s.externalTensor t p = (s p.1 ⊗ₜ[ℝ] t p.2 : ExternalTensor ℝ V W p) := by
  rw [externalTensor, coe_ofCompactlySupported]
  exact ContMDiffSection.externalTensor_apply _ _ p

/-- The closed support of `s ⊠ t` lies in the product of the closed supports of `s` and `t`. -/
theorem tsupport_externalTensor_subset (s : BundleTest I F V) (t : BundleTest J G W) :
    closure {p | s.externalTensor t p ≠ 0} ⊆ closure {x | s x ≠ 0} ×ˢ closure {y | t y ≠ 0} := by
  rw [externalTensor, LinearEquiv.symm_apply_apply]
  simpa only [tsupport_def] using ContMDiffSection.tsupport_externalTensor_subset _ _

/-- The external tensor product with the zero test on the left vanishes. -/
@[simp]
theorem zero_externalTensor (t : BundleTest J G W) :
    (0 : BundleTest I F V).externalTensor t = 0 :=
  BundleTest.ext fun p ↦ by
    simp only [externalTensor_apply, zero_apply]; exact TensorProduct.zero_tmul _ _

/-- The external tensor product with the zero test on the right vanishes. -/
@[simp]
theorem externalTensor_zero (s : BundleTest I F V) :
    s.externalTensor (0 : BundleTest J G W) = 0 :=
  BundleTest.ext fun p ↦ by
    simp only [externalTensor_apply, zero_apply]; exact TensorProduct.tmul_zero _ _

/-- The external tensor product of bundle tests is additive in its first factor. -/
theorem add_externalTensor (s s' : BundleTest I F V) (t : BundleTest J G W) :
    (s + s').externalTensor t = s.externalTensor t + s'.externalTensor t :=
  BundleTest.ext fun p ↦ by
    simp only [externalTensor_apply, add_apply]; exact TensorProduct.add_tmul _ _ _

/-- The external tensor product of bundle tests is additive in its second factor. -/
theorem externalTensor_add (s : BundleTest I F V) (t t' : BundleTest J G W) :
    s.externalTensor (t + t') = s.externalTensor t + s.externalTensor t' :=
  BundleTest.ext fun p ↦ by
    simp only [externalTensor_apply, add_apply]; exact TensorProduct.tmul_add _ _ _

/-- The external tensor product of bundle tests is homogeneous in its first factor. -/
theorem smul_externalTensor (a : ℝ) (s : BundleTest I F V) (t : BundleTest J G W) :
    (a • s).externalTensor t = a • s.externalTensor t :=
  BundleTest.ext fun p ↦ by
    simpa only [externalTensor_apply, smul_apply, one_smul, mul_one] using
      ExternalTensor.smul_tmul_smul a 1 (s p.1) (t p.2)

/-- The external tensor product of bundle tests is homogeneous in its second factor. -/
theorem externalTensor_smul (a : ℝ) (s : BundleTest I F V) (t : BundleTest J G W) :
    s.externalTensor (a • t) = a • s.externalTensor t :=
  BundleTest.ext fun p ↦ by
    simpa only [externalTensor_apply, smul_apply, one_smul, one_mul] using
      ExternalTensor.smul_tmul_smul 1 a (s p.1) (t p.2)

/-- The external tensor product of bundle tests, as a bilinear map. -/
def externalTensorₗ :
    BundleTest I F V →ₗ[ℝ] BundleTest J G W →ₗ[ℝ]
      BundleTest (I.prod J) (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W) :=
  LinearMap.mk₂ ℝ externalTensor add_externalTensor smul_externalTensor externalTensor_add
    externalTensor_smul

@[simp]
theorem externalTensorₗ_apply (s : BundleTest I F V) (t : BundleTest J G W) :
    externalTensorₗ s t = s.externalTensor t :=
  (rfl)

variable [IsManifold I ∞ M] [IsManifold J ∞ N] [ContMDiffVectorBundle ∞ F V I]
  [ContMDiffVectorBundle ∞ G W J]

/-- Multiplying `s ⊠ t` by the smooth function `(x, y) ↦ f x * g y` multiplies `s` by `f` and `t`
by `g`. -/
theorem smulLeftCLM_mulProd_externalTensor (f : C^∞⟮I, M; ℝ⟯) (g : C^∞⟮J, N; ℝ⟯)
    (s : BundleTest I F V) (t : BundleTest J G W) :
    smulLeftCLM (f.mulProd g) (s.externalTensor t) =
      (smulLeftCLM f s).externalTensor (smulLeftCLM g t) := by
  refine BundleTest.ext fun p ↦ ?_
  simp only [smulLeftCLM_apply, externalTensor_apply, ContMDiffMap.mulProd_apply]
  exact (ExternalTensor.smul_tmul_smul _ _ _ _).symm

/-! ### Continuity in each factor -/

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [ContMDiffVectorBundle ∞ F V I]
  [ContMDiffVectorBundle ∞ G W J] in
/-- The fibre maps `v ↦ v ⊗ t y` from the pullback of `V` along the first projection to `V ⊠ W`,
over `(x, y)`, form a smooth map of total spaces. -/
private theorem contMDiff_totalSpace_tmul_right (t : BundleTest J G W) :
    ContMDiff ((I.prod J).prod 𝓘(ℝ, F)) ((I.prod J).prod 𝓘(ℝ, ProjectiveTensor ℝ F G)) ∞
      (fun p : TotalSpace F
          (ContinuousMap.ofClass (ContMDiffMap.fst : C^∞⟮I.prod J, M × N; I, M⟯) *ᵖ V) ↦
        (⟨p.proj, (p.snd ⊗ₜ[ℝ] (t p.proj.2 : W p.proj.2) : ExternalTensor ℝ V W p.proj)⟩ :
          TotalSpace (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W))) := by
  refine ContMDiff.tmul_section (b := TotalSpace.proj) contMDiff_id ?_
  refine (Pullback.contMDiff_iff (ContinuousMap.snd : C(M × N, N)) contMDiff_snd).2
    ⟨contMDiff_proj _, ?_⟩
  exact t.contMDiff.comp (contMDiff_snd.comp (contMDiff_proj _))

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [ContMDiffVectorBundle ∞ F V I]
  [ContMDiffVectorBundle ∞ G W J] in
/-- The fibre maps `w ↦ s x ⊗ w` from the pullback of `W` along the second projection to
`V ⊠ W`, over `(x, y)`, form a smooth map of total spaces. -/
private theorem contMDiff_totalSpace_tmul_left (s : BundleTest I F V) :
    ContMDiff ((I.prod J).prod 𝓘(ℝ, G)) ((I.prod J).prod 𝓘(ℝ, ProjectiveTensor ℝ F G)) ∞
      (fun p : TotalSpace G
          (ContinuousMap.ofClass (ContMDiffMap.snd : C^∞⟮I.prod J, M × N; J, N⟯) *ᵖ W) ↦
        (⟨p.proj, ((s p.proj.1 : V p.proj.1) ⊗ₜ[ℝ] p.snd : ExternalTensor ℝ V W p.proj)⟩ :
          TotalSpace (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W))) := by
  refine ContMDiff.tmul_section (b := TotalSpace.proj) ?_ contMDiff_id
  refine (Pullback.contMDiff_iff (ContinuousMap.fst : C(M × N, M)) contMDiff_fst).2
    ⟨contMDiff_proj _, ?_⟩
  exact s.contMDiff.comp (contMDiff_fst.comp (contMDiff_proj _))

variable [LocallyCompactSpace EM] [LocallyCompactSpace EN]

/-- The external tensor product `s ↦ s ⊠ t` with a fixed bundle test `t` of `W`, a continuous
linear map from the bundle tests of `V` to those of `V ⊠ W`. -/
def externalTensorRightCLM (t : BundleTest J G W) :
    BundleTest I F V →L[ℝ] BundleTest (I.prod J) (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W)
    where
  toLinearMap := externalTensorₗ.flip t
  cont := continuous_of_apply_eq_pullback ContMDiffMap.fst
    (fun p v ↦ (v ⊗ₜ[ℝ] (t p.2 : W p.2) : ExternalTensor ℝ V W p))
    (contMDiff_totalSpace_tmul_right t) _ (fun s p ↦ externalTensor_apply s t p) fun K ↦
      ⟨⟨(K : Set M) ×ˢ closure {y | t y ≠ 0}, K.isCompact.prod t.isCompact_tsupport⟩,
        fun s hs ↦ (tsupport_externalTensor_subset s t).trans (prod_mono hs subset_rfl)⟩

@[simp]
theorem externalTensorRightCLM_apply (t : BundleTest J G W) (s : BundleTest I F V) :
    externalTensorRightCLM t s = s.externalTensor t :=
  (rfl)

/-- The external tensor product `t ↦ s ⊠ t` with a fixed bundle test `s` of `V`, a continuous
linear map from the bundle tests of `W` to those of `V ⊠ W`. -/
def externalTensorLeftCLM (s : BundleTest I F V) :
    BundleTest J G W →L[ℝ] BundleTest (I.prod J) (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W)
    where
  toLinearMap := externalTensorₗ s
  cont := continuous_of_apply_eq_pullback ContMDiffMap.snd
    (fun p w ↦ ((s p.1 : V p.1) ⊗ₜ[ℝ] w : ExternalTensor ℝ V W p))
    (contMDiff_totalSpace_tmul_left s) _ (fun t p ↦ externalTensor_apply s t p) fun K ↦
      ⟨⟨closure {x | s x ≠ 0} ×ˢ (K : Set N), s.isCompact_tsupport.prod K.isCompact⟩,
        fun t ht ↦ (tsupport_externalTensor_subset s t).trans (prod_mono subset_rfl ht)⟩

@[simp]
theorem externalTensorLeftCLM_apply (s : BundleTest I F V) (t : BundleTest J G W) :
    externalTensorLeftCLM s t = s.externalTensor t :=
  (rfl)

end TauCeti.BundleTest

namespace Bundle.Trivialization

open TauCeti TestFunction

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [LocallyCompactSpace EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [LocallyCompactSpace EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [T2Space N] [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W J]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
  (t' : Trivialization G (π G W)) [MemTrivializationAtlas t']
  {c : OpenPartialHomeomorph M EM} (hc : ContMDiffOn I 𝓘(ℝ, EM) ∞ c c.source)
  (hct : c.source ⊆ t.baseSet)
  {d : OpenPartialHomeomorph N EN} (hd : ContMDiffOn J 𝓘(ℝ, EN) ∞ d d.source)
  (hdt : d.source ⊆ t'.baseSet)
  {e : OpenPartialHomeomorph (M × N) (EM × EN)} (he : e = c.prod d)
  (hce : ContMDiffOn (I.prod J) 𝓘(ℝ, EM × EN) ∞ e e.source)
  (hcet : e.source ⊆ (t.externalTensor ℝ t').baseSet)

include he in
/-- **Chart extensions of tensor products in product charts.** Extending the test function
`(u, u') ↦ ψ u' φ u • (v ⊗ w)` through a product chart `e = c × d` and the frame of `V ⊠ W`
induced by `t` and `t'` gives the external tensor product of the extension of `φ • v` through `c`
and `t` and the extension of `ψ • w` through `d` and `t'`. -/
theorem chartTestCLM_externalTensor_prodSMulCLM
    (hV : (c.target : Set EM) ×ˢ (d.target : Set EN) ⊆ e.target)
    (φ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (ψ : 𝓓(⟨d.target, d.open_target⟩, ℝ)) (v : F)
    (w : G) :
    (t.externalTensor ℝ t').chartTestCLM e hce hcet
        (postcompCLM (toSpanSingleton ℝ (ProjectiveTensor.mk (v ⊗ₜ[ℝ] w)))
          (prodSMulCLM (V := ⟨e.target, e.open_target⟩) ψ hV φ)) =
      (t.chartTestCLM c hc hct (postcompCLM (toSpanSingleton ℝ v) φ)).externalTensor
        (t'.chartTestCLM d hd hdt (postcompCLM (toSpanSingleton ℝ w) ψ)) := by
  subst he
  refine BundleTest.ext fun z ↦ ?_
  rw [BundleTest.externalTensor_apply]
  by_cases hz : z ∈ (c.prod d).source
  · have hz' : z.1 ∈ c.source ∧ z.2 ∈ d.source := by
      rwa [OpenPartialHomeomorph.prod_source] at hz
    rw [chartTestCLM_apply_of_mem _ _ _ _ _ hz, chartTestCLM_apply_of_mem _ _ _ _ _ hz'.1,
      chartTestCLM_apply_of_mem _ _ _ _ _ hz'.2]
    simp only [postcompCLM_apply, Function.comp_apply, toSpanSingleton_apply, prodSMulCLM_apply,
      OpenPartialHomeomorph.prod_apply, map_smul]
    rw [symmL_apply _ (hcet hz), symmL_apply _ (hct hz'.1), symmL_apply _ (hdt hz'.2)]
    rw [externalTensor_symm_apply_tmul ⟨hct hz'.1, hdt hz'.2⟩, smul_smul, mul_comm]
    exact (ExternalTensor.smul_tmul_smul _ _ _ _).symm
  · rw [chartTestCLM_apply_of_notMem _ _ _ _ _ hz]
    rw [OpenPartialHomeomorph.prod_source, mem_prod, not_and_or] at hz
    rcases hz with hz | hz
    · rw [chartTestCLM_apply_of_notMem _ _ _ _ _ hz]
      exact (TensorProduct.zero_tmul _ _).symm
    · rw [chartTestCLM_apply_of_notMem _ _ _ _ _ hz]
      exact (TensorProduct.tmul_zero _ _).symm

end Bundle.Trivialization

namespace TauCeti.BundleTest

/-! ### Transport along the first factor -/

section RTensor

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I ∞ M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : M → Type*} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)]
  [∀ x, TopologicalSpace (V' x)] [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V']
  [VectorBundle ℝ F' V'] [ContMDiffVectorBundle ∞ F' V' I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W J]
  (φ : ∀ x, V x ≃ₗ[ℝ] V' x)
  (hφ : ∀ a, ∃ Ψ : M → F →L[ℝ] F', ContMDiffOn I 𝓘(ℝ, F →L[ℝ] F') ∞ Ψ
      ((trivializationAt F V a).baseSet ∩ (trivializationAt F' V' a).baseSet) ∧
    ∀ x ∈ (trivializationAt F V a).baseSet ∩ (trivializationAt F' V' a).baseSet, ∀ v,
      (trivializationAt F' V' a ⟨x, φ x v⟩).2 = Ψ x (trivializationAt F V a ⟨x, v⟩).2)
  (hφ' : ∀ a, ∃ Ψ : M → F' →L[ℝ] F, ContMDiffOn I 𝓘(ℝ, F' →L[ℝ] F) ∞ Ψ
      ((trivializationAt F' V' a).baseSet ∩ (trivializationAt F V a).baseSet) ∧
    ∀ x ∈ (trivializationAt F' V' a).baseSet ∩ (trivializationAt F V a).baseSet, ∀ v,
      (trivializationAt F V a ⟨x, (φ x).symm v⟩).2 = Ψ x (trivializationAt F' V' a ⟨x, v⟩).2)

local notation "P₁" => ProjectiveTensor ℝ F G
local notation "P₂" => ProjectiveTensor ℝ F' G

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [FiniteDimensional ℝ G] in
/-- A smooth family `Ψ` of continuous linear maps on `S` gives the smooth family
`(x, y) ↦ Ψ x ⊗ id` on the projective tensor products, on `S × N`. -/
private theorem contMDiffOn_mapL_fst {S : Set M} {Ψ : M → F →L[ℝ] F'}
    (hΨ : ContMDiffOn I 𝓘(ℝ, F →L[ℝ] F') ∞ Ψ S) :
    ContMDiffOn (I.prod J) 𝓘(ℝ, P₁ →L[ℝ] P₂) ∞
      (fun q : M × N ↦ ProjectiveTensor.mapL (Ψ q.1) (ContinuousLinearMap.id ℝ G))
      (Prod.fst ⁻¹' S) := by
  have hL : ContDiff ℝ ∞ ((ProjectiveTensor.mapLBilinear ℝ F F' G G).flip
      (ContinuousLinearMap.id ℝ G)) :=
    ContinuousLinearMap.contDiff _
  simpa only [Function.comp_def, ContinuousLinearMap.flip_apply,
    ProjectiveTensor.mapLBilinear_apply] using
    hL.contMDiff.comp_contMDiffOn
      (hΨ.comp (contMDiff_fst (I := I) (J := J)).contMDiffOn fun _ h ↦ h)

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ F' V' I]
  [ContMDiffVectorBundle ∞ G W J] in
/-- The common base set at `p₀` of the preferred trivializations of `V ⊠ W` and `V' ⊠ W` lies over
the common base set at `p₀.1` of those of `V` and `V'`. -/
private theorem fst_mem_baseSet_inter {p₀ q : M × N}
    (hq : q ∈ (trivializationAt P₁ (ExternalTensor ℝ V W) p₀).baseSet ∩
      (trivializationAt P₂ (ExternalTensor ℝ V' W) p₀).baseSet) :
    q.1 ∈ (trivializationAt F V p₀.1).baseSet ∩ (trivializationAt F' V' p₀.1).baseSet := by
  obtain ⟨h₁, h₂⟩ := hq
  rw [ExternalTensor.trivializationAt_eq, Trivialization.baseSet_externalTensor] at h₁ h₂
  exact ⟨h₁.1, h₂.1⟩

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ F' V' I]
  [ContMDiffVectorBundle ∞ G W J] in
/-- If `φ` reads as `Ψ` in the preferred frames of `V` and `V'` at `p₀.1`, then `φ ⊗ id` reads as
`Ψ ⊗ id` in the preferred frames of `V ⊠ W` and `V' ⊠ W` at `p₀`. -/
private theorem rTensor_inFrame {p₀ p : M × N} {Ψ : M → F →L[ℝ] F'}
    (hΨ : ∀ x ∈ (trivializationAt F V p₀.1).baseSet ∩ (trivializationAt F' V' p₀.1).baseSet,
      ∀ v, (trivializationAt F' V' p₀.1 ⟨x, φ x v⟩).2 = Ψ x (trivializationAt F V p₀.1 ⟨x, v⟩).2)
    (hp : p ∈ (trivializationAt P₁ (ExternalTensor ℝ V W) p₀).baseSet ∩
      (trivializationAt P₂ (ExternalTensor ℝ V' W) p₀).baseSet)
    (u : ExternalTensor ℝ V W p) :
    (trivializationAt P₂ (ExternalTensor ℝ V' W) p₀ ⟨p, ExternalTensor.rTensor W φ p u⟩).2 =
      ProjectiveTensor.mapL (Ψ p.1) (ContinuousLinearMap.id ℝ G)
        (trivializationAt P₁ (ExternalTensor ℝ V W) p₀ ⟨p, u⟩).2 := by
  have h : (trivializationAt P₂ (ExternalTensor ℝ V' W) p₀).linearMapAt ℝ p ∘ₗ
        (ExternalTensor.rTensor W φ p).toLinearMap =
      (ProjectiveTensor.mapL (Ψ p.1) (ContinuousLinearMap.id ℝ G)).toLinearMap ∘ₗ
        (trivializationAt P₁ (ExternalTensor ℝ V W) p₀).linearMapAt ℝ p := by
    refine TensorProduct.ext' fun (v : V p.1) (w : W p.2) ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe,
      Trivialization.coe_linearMapAt_of_mem _ hp.1, Trivialization.coe_linearMapAt_of_mem _ hp.2]
    rw [ExternalTensor.rTensor_tmul, ExternalTensor.trivializationAt_apply_mk_tmul hp.2,
      ExternalTensor.trivializationAt_apply_mk_tmul hp.1, ProjectiveTensor.mapL_tmul,
      hΨ p.1 (fst_mem_baseSet_inter hp), ContinuousLinearMap.id_apply]
  simpa [Trivialization.coe_linearMapAt_of_mem _ hp.1, Trivialization.coe_linearMapAt_of_mem _ hp.2]
    using LinearMap.congr_fun h u

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ F' V' I]
  [ContMDiffVectorBundle ∞ G W J] in
include hφ in
/-- The fibre maps `φ ⊗ id` form a smooth map of total spaces `V ⊠ W → V' ⊠ W`. -/
private theorem contMDiff_rTensor :
    ContMDiff ((I.prod J).prod 𝓘(ℝ, P₁)) ((I.prod J).prod 𝓘(ℝ, P₂)) ∞
      (fun q : TotalSpace P₁ (ExternalTensor ℝ V W) ↦
        TotalSpace.mk' P₂ (E := ExternalTensor ℝ V' W) q.proj
          (ExternalTensor.rTensor W φ q.proj q.snd)) :=
  contMDiff_bundleMap_of_contMDiffOn_coordinates (fun p ↦ ExternalTensor.rTensor W φ p)
    fun a ↦ have ⟨_, hΨ, hΨφ⟩ := hφ a.1
      ⟨_, (contMDiffOn_mapL_fst hΨ).mono fun _ hq ↦ fst_mem_baseSet_inter hq,
        fun _ hq u ↦ rTensor_inFrame φ hΨφ hq u⟩

variable (W) in
include hφ hφ' in
/-- **Transport of bundle tests along the first factor.** Fibrewise linear equivalences
`φ x : V x ≃ V' x`, which read in the preferred frames as smooth families of continuous linear maps
in both directions, induce an isomorphism of topological vector spaces between the bundle tests of
`V ⊠ W` and of `V' ⊠ W` over `M × N`: a test `s` goes to `p ↦ (φ ⊗ id) (s p)`
(`TauCeti.BundleTest.externalTensorRTensorCLE_apply`). -/
def externalTensorRTensorCLE :
    BundleTest (I.prod J) P₁ (ExternalTensor ℝ V W) ≃L[ℝ]
      BundleTest (I.prod J) P₂ (ExternalTensor ℝ V' W) :=
  BundleTest.mapCLE (I := I.prod J)
    (fun a ↦ trivializationAt P₁ (ExternalTensor ℝ V W) a)
    (fun a ↦ trivializationAt P₂ (ExternalTensor ℝ V' W) a)
    (fun a ↦ ⟨(trivializationAt P₁ (ExternalTensor ℝ V W) a).baseSet ∩
        (trivializationAt P₂ (ExternalTensor ℝ V' W) a).baseSet,
      (trivializationAt P₁ (ExternalTensor ℝ V W) a).open_baseSet.inter
        (trivializationAt P₂ (ExternalTensor ℝ V' W) a).open_baseSet⟩)
    (fun _ ↦ Set.inter_subset_left) (fun _ ↦ Set.inter_subset_right)
    (fun p ↦ ⟨p, mem_baseSet_trivializationAt _ _ p, mem_baseSet_trivializationAt _ _ p⟩)
    (ExternalTensor.rTensor W φ) (contMDiff_rTensor φ hφ)
    (by simpa only [ExternalTensor.rTensor_symm] using
      contMDiff_rTensor (fun x ↦ (φ x).symm) hφ')
    (fun a ↦ ⟨_, (contMDiffOn_mapL_fst (hφ a.1).choose_spec.1).comp_contMDiff
      contMDiff_subtypeVal fun q ↦ fst_mem_baseSet_inter q.property⟩)
    (fun a ↦ ⟨_, (contMDiffOn_mapL_fst (hφ' a.1).choose_spec.1).comp_contMDiff
      contMDiff_subtypeVal fun q ↦ fst_mem_baseSet_inter ⟨q.property.2, q.property.1⟩⟩)
    (fun a s x ↦ by
      simp only [Trivialization.frameCoordinates_apply, ContMDiffSection.mapEquiv_apply]
      exact rTensor_inFrame φ (hφ a.1).choose_spec.2 x.property _)
    (fun a s x ↦ by
      simp only [Trivialization.frameCoordinates_apply, ContMDiffSection.mapEquiv_symm,
        ContMDiffSection.mapEquiv_apply, ExternalTensor.rTensor_symm]
      exact rTensor_inFrame (fun x ↦ (φ x).symm) (hφ' a.1).choose_spec.2
        ⟨x.property.2, x.property.1⟩ _)

/-- A test goes to the test of the values `(φ ⊗ id) (s p)`. -/
@[simp]
theorem externalTensorRTensorCLE_apply (s : BundleTest (I.prod J) P₁ (ExternalTensor ℝ V W))
    (p : M × N) :
    externalTensorRTensorCLE W φ hφ hφ' s p = ExternalTensor.rTensor W φ p (s p) :=
  BundleTest.mapCLE_apply ..

/-- The inverse transport sends a test to the test of the values `(φ⁻¹ ⊗ id) (s p)`. -/
@[simp]
theorem externalTensorRTensorCLE_symm_apply
    (s : BundleTest (I.prod J) P₂ (ExternalTensor ℝ V' W)) (p : M × N) :
    (externalTensorRTensorCLE W φ hφ hφ').symm s p = (ExternalTensor.rTensor W φ p).symm (s p) :=
  BundleTest.mapCLE_symm_apply ..

/-- The transport of an external tensor product `s ⊠ t` is `φ s ⊠ t`, where `φ s` is the test
`x ↦ φ x (s x)` of `V'` (`TauCeti.BundleTest.mapCLM`). -/
@[simp]
theorem externalTensorRTensorCLE_externalTensor [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [∀ x, IsTopologicalAddGroup (V' x)]
    [∀ x, ContinuousSMul ℝ (V' x)] [∀ y, IsTopologicalAddGroup (W y)]
    [∀ y, ContinuousSMul ℝ (W y)] (s : BundleTest I F V) (t : BundleTest J G W) :
    externalTensorRTensorCLE W φ hφ hφ' (s.externalTensor t) =
      (mapCLM (fun x ↦ (φ x).toLinearMap)
        (contMDiff_bundleMap_of_contMDiffOn_coordinates (fun x ↦ φ x) hφ) s).externalTensor t := by
  ext p
  rw [externalTensorRTensorCLE_apply, externalTensor_apply, externalTensor_apply, mapCLM_apply]
  exact ExternalTensor.rTensor_tmul φ _ _

end RTensor

end TauCeti.BundleTest
