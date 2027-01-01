/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ExternalTensor
import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Basic

/-!
# Pushforward of external tensor products of bundle-valued distribution densities

Let `f : M → X` and `g : N → Y` be smooth maps and `V → X`, `W → Y` finite-rank smooth vector
bundles. A functional `S` on the tests of the pullback `f*V` over `M` and a functional `T` on the
tests of `g*W` over `N` have an external tensor product `S ⊠ T`, a functional on the tests of
`f*V ⊠ g*W` over `M × N` (`TauCeti.BundleTest.externalTensorProduct`). When `V = B*` and `W = C*`
are dual bundles, `S` and `T` are distribution densities with values in `f*B` and `g*C`, and
`S ⊠ T` is the distribution density with values in `f*B ⊠ g*C = (f × g)*(B ⊠ C)`.

The bundle `f*V ⊠ g*W` is the pullback of `V ⊠ W` along `f × g`: both have the fibre
`V (f x) ⊗ W (g y)` over `(x, y)`, and the identity of these fibres is smooth
(`TauCeti.ExternalTensor.contMDiff_totalSpace_pullbackProdMap`). So a test `s` of `V ⊠ W` over
`X × Y`, cut off by a smooth compactly supported function `χ` on `M × N`, pulls back to the test
`(x, y) ↦ χ (x, y) • s (f x, g y)` of `f*V ⊠ g*W`
(`TauCeti.BundleTest.Pullback.cutoffCompExternalTensorCLM`). These cutoff pullbacks form a family
of cutoff pullbacks along `f × g`
(`TauCeti.BundleTest.Pullback.isCutoffPullback_cutoffCompExternalTensorCLM`), through which a
functional on the tests of `f*V ⊠ g*W` whose support `f × g` is proper on has a pushforward along
`f × g`, a functional on the tests of `V ⊠ W`.

**Pushforward commutes with the external tensor product.** If `f` is proper on the support of `S`
and `g` on that of `T`, then `f × g` is proper on the support of `S ⊠ T`
(`TauCeti.BundleTest.IsProperOnSupport.externalTensorProduct`) and

`(f × g)_* (S ⊠ T) = f_* S ⊠ g_* T`

(`TauCeti.BundleTest.Pullback.pushforward_externalTensorProduct`). This is the bundle-valued form
of `TauCeti.BundleTest.pushforward_tensorProduct`, whose tests are scalar.

The same holds for the pushforward through bundle morphisms
(`TauCeti.BundleTest.Pullback.mapPushforward`). For functionals `S` and `T` on the tests of
smooth vector bundles of finite rank `V₀` over `M` and `W₀` over `N`, and smooth families of linear
maps `ϕ x : V (f x) → V₀ x` and `ψ y : W (g y) → W₀ y`,

`(f × g)_*^(ϕ ⊗ ψ) (S ⊠ T) = f_*^ϕ S ⊠ g_*^ψ T`

(`TauCeti.BundleTest.Pullback.mapPushforward_externalTensorProduct`).

## Main declarations

* `TauCeti.BundleTest.Pullback.cutoffCompExternalTensorCLM`: the cutoff pullback
  `s ↦ χ (f × g)^*s` from the tests of `V ⊠ W` to those of `f*V ⊠ g*W`.
* `TauCeti.BundleTest.Pullback.isCutoffPullback_cutoffCompExternalTensorCLM`: these form a family
  of cutoff pullbacks along `f × g`.
* `TauCeti.BundleTest.Pullback.pushforward_externalTensorProduct`:
  `(f × g)_* (S ⊠ T) = f_* S ⊠ g_* T`.
* `TauCeti.BundleTest.Pullback.mapPushforward_externalTensorProduct`:
  `(f × g)_*^(ϕ ⊗ ψ) (S ⊠ T) = f_*^ϕ S ⊠ g_*^ψ T`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.1 (tensor products of distributions), §6.3 (distributions and densities on
  manifolds, with values in vector bundles) and §8.2 (pushforward).
* C. Brouder, N. V. Dang and F. Hélein, *Continuity of the fundamental operations on
  distributions having a specified wave front set (with a counter example by Semyon Alesker)*,
  Studia Math. 232 (2016), arXiv:1409.7662v2, §§3–4 (pushforward and tensor products of
  distributions).
-/

public noncomputable section

open Bundle Set Filter Function TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold Topology CompactConvergenceCLM TensorProduct

namespace TauCeti.BundleTest.Pullback

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V IX]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : Y → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W IY]

/-! ### Pulling tests of `V ⊠ W` back along `f × g` -/

section CutoffComp

/-- The test `(x, y) ↦ χ (x, y) • s (f x, g y)` of `f*V ⊠ g*W`, for a test `s` of `V ⊠ W`. -/
private def cutoffCompExternalTensorFun (χ : C^∞⟮I.prod J, M × N; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, M; IX, X⟯) (g : C^∞⟮J, N; IY, Y⟯)
    (s : BundleTest (IX.prod IY) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W)) :
    BundleTest (I.prod J) (ProjectiveTensor ℝ F F')
      (ExternalTensor ℝ (ContinuousMap.ofClass f *ᵖ V) (ContinuousMap.ofClass g *ᵖ W)) :=
  ofCompactlySupported (I.prod J) (ProjectiveTensor ℝ F F') _
    ⟨χ • ContMDiffSection.map (F := ProjectiveTensor ℝ F F') (G := ProjectiveTensor ℝ F F')
        (V := ContinuousMap.ofClass (f.prodMap g) *ᵖ (ExternalTensor ℝ V W))
        (W := ExternalTensor ℝ (ContinuousMap.ofClass f *ᵖ V) (ContinuousMap.ofClass g *ᵖ W))
        -- The two bundles have the same fibres, so their total spaces unify; elaborate the
        -- smoothness proof only once the instances of both bundles are fixed.
        (fun _ v ↦ v) (by exact ExternalTensor.contMDiff_totalSpace_pullbackProdMap f g)
        (((ofCompactlySupported (IX.prod IY) (ProjectiveTensor ℝ F F')
          (ExternalTensor ℝ V W)).symm s).val.pullback (f.prodMap g)),
      smul_function_mem_compactlySupported_of_hasCompactSupport χ hχ _⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold J ∞ N]
  [FiniteDimensional ℝ EX] [IsManifold IX ∞ X] [FiniteDimensional ℝ EY] [IsManifold IY ∞ Y]
  [ContMDiffVectorBundle ∞ F V IX] [ContMDiffVectorBundle ∞ F' W IY] in
private theorem cutoffCompExternalTensorFun_apply (χ : C^∞⟮I.prod J, M × N; ℝ⟯)
    (hχ : HasCompactSupport χ) (f : C^∞⟮I, M; IX, X⟯) (g : C^∞⟮J, N; IY, Y⟯)
    (s : BundleTest (IX.prod IY) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W)) (q : M × N) :
    cutoffCompExternalTensorFun χ hχ f g s q =
      χ q • (s (f q.1, g q.2) :
        ExternalTensor ℝ (ContinuousMap.ofClass f *ᵖ V) (ContinuousMap.ofClass g *ᵖ W) q) := by
  simp only [cutoffCompExternalTensorFun, ContMDiffSection.smul_apply, LinearEquiv.symm_apply_apply]
  -- The pullback along `(x, y) ↦ (f x, g y)` evaluates `s` at `(f x, g y)`.
  erw [ContMDiffSection.map_apply, ContMDiffSection.pullback_apply]
  rfl

/-- The linear map underlying `TauCeti.BundleTest.Pullback.cutoffCompExternalTensorCLM`. -/
private def cutoffCompExternalTensorLinearMap (χ : C^∞⟮I.prod J, M × N; ℝ⟯)
    (hχ : HasCompactSupport χ) (f : C^∞⟮I, M; IX, X⟯) (g : C^∞⟮J, N; IY, Y⟯) :
    BundleTest (IX.prod IY) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →ₗ[ℝ]
      BundleTest (I.prod J) (ProjectiveTensor ℝ F F')
        (ExternalTensor ℝ (ContinuousMap.ofClass f *ᵖ V) (ContinuousMap.ofClass g *ᵖ W)) where
  toFun := cutoffCompExternalTensorFun χ hχ f g
  map_add' s t := BundleTest.ext fun q ↦ by
    simp only [cutoffCompExternalTensorFun_apply, add_apply]
    exact smul_add (χ q) _ _
  map_smul' a s := BundleTest.ext fun q ↦ by
    simp only [cutoffCompExternalTensorFun_apply, smul_apply, RingHom.id_apply]
    rw [smul_smul, mul_comm, ← smul_smul]
    -- Both sides read `a • χ q • s (f q.1, g q.2)`; on one side `a` acts through the fibre of
    -- `f*V ⊠ g*W` at `q`, on the other through that of `V ⊠ W` at `(f q.1, g q.2)`, and these
    -- fibres are the same module by definition.
    rfl

/-- The **pullback of tests of `V ⊠ W` along `f × g`, cut off by `χ`**: a test `s` of `V ⊠ W`
over `X × Y` is sent to the test `(x, y) ↦ χ (x, y) • s (f x, g y)` of `f*V ⊠ g*W` over `M × N`,
for a smooth compactly supported function `χ` on `M × N`. It is a continuous linear map for the
test topologies. These maps form a family of cutoff pullbacks along `f × g`
(`TauCeti.BundleTest.Pullback.isCutoffPullback_cutoffCompExternalTensorCLM`), through which
functionals on the tests of `f*V ⊠ g*W` are pushed forward along `f × g`. -/
def cutoffCompExternalTensorCLM (χ : C^∞⟮I.prod J, M × N; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, M; IX, X⟯) (g : C^∞⟮J, N; IY, Y⟯) :
    BundleTest (IX.prod IY) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ]
      BundleTest (I.prod J) (ProjectiveTensor ℝ F F')
        (ExternalTensor ℝ (ContinuousMap.ofClass f *ᵖ V) (ContinuousMap.ofClass g *ᵖ W)) where
  toLinearMap := cutoffCompExternalTensorLinearMap χ hχ f g
  -- On sections, the map is the pullback along `f × g` followed by the identification of
  -- `(f × g)*(V ⊠ W)` with `f*V ⊠ g*W` and multiplication by `χ`; it sends every test into the
  -- tests supported in `tsupport χ`.
  cont := by
    refine continuous_of_apply_eq_pullback (f.prodMap g) (F := ProjectiveTensor ℝ F F')
      (V := ExternalTensor ℝ V W) (F' := ProjectiveTensor ℝ F F')
      (V' := ExternalTensor ℝ (ContinuousMap.ofClass f *ᵖ V) (ContinuousMap.ofClass g *ᵖ W))
      (fun q (v : ExternalTensor ℝ (ContinuousMap.ofClass f *ᵖ V)
        (ContinuousMap.ofClass g *ᵖ W) q) ↦ χ q • v)
      (by
        exact (χ.contMDiff.comp (contMDiff_proj _)).smul_totalSpace
          (ExternalTensor.contMDiff_totalSpace_pullbackProdMap f g)) _
      (fun s q ↦ cutoffCompExternalTensorFun_apply χ hχ f g s q)
      fun _ ↦ ⟨⟨tsupport χ, hχ.isCompact⟩, fun s _ ↦ ?_⟩
    rw [Compacts.coe_mk]
    refine closure_minimal (fun q hq ↦ subset_tsupport χ ?_) (isClosed_tsupport χ)
    rw [Set.mem_ofPred_eq] at hq
    exact left_ne_zero_of_smul ((cutoffCompExternalTensorFun_apply χ hχ f g s q).symm.trans_ne hq)

-- Not `@[simp]`, like `TauCeti.BundleTest.Pullback.cutoffCompCLM_apply`: the pullback bundles
-- `ofClass f *ᵖ V` and `ofClass g *ᵖ W` in the type of the left-hand side are rewritten by
-- `ContinuousMap.coe_ofClass`.
/-- The cutoff pullback of a test `s` of `V ⊠ W` is `(x, y) ↦ χ (x, y) • s (f x, g y)`. -/
theorem cutoffCompExternalTensorCLM_apply (χ : C^∞⟮I.prod J, M × N; ℝ⟯)
    (hχ : HasCompactSupport χ) (f : C^∞⟮I, M; IX, X⟯) (g : C^∞⟮J, N; IY, Y⟯)
    (s : BundleTest (IX.prod IY) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W)) (q : M × N) :
    cutoffCompExternalTensorCLM χ hχ f g s q =
      χ q • (s (f q.1, g q.2) :
        ExternalTensor ℝ (ContinuousMap.ofClass f *ᵖ V) (ContinuousMap.ofClass g *ᵖ W) q) :=
  cutoffCompExternalTensorFun_apply χ hχ f g s q

variable (f : C^∞⟮I, M; IX, X⟯) (g : C^∞⟮J, N; IY, Y⟯) in
/-- The cutoff pullbacks `s ↦ χ (f × g)^*s` from the tests of `V ⊠ W` to those of `f*V ⊠ g*W` form
a family of cutoff pullbacks along `f × g`, so the generic pushforward theory of
`TauCeti.BundleTest.IsCutoffPullback` applies to them. -/
theorem isCutoffPullback_cutoffCompExternalTensorCLM :
    IsCutoffPullback (f.prodMap g) fun χ hχ ↦
      cutoffCompExternalTensorCLM (V := V) (W := W) (F := F) (F' := F') χ hχ f g where
  closure_ne_zero_subset χ hχ s :=
    closure_minimal (fun q hq ↦ by
        rw [Set.mem_ofPred_eq, cutoffCompExternalTensorCLM_apply] at hq
        refine ⟨subset_tsupport _ (left_ne_zero_of_smul hq), ?_⟩
        rw [Set.mem_preimage, ContMDiffMap.prodMap_apply]
        exact subset_closure (right_ne_zero_of_smul hq))
      ((_root_.isClosed_tsupport _).inter
        (isClosed_closure.preimage (f.prodMap g).contMDiff.continuous))
  closure_sub_ne_zero_subset {χ χ'} hχ hχ' s :=
    closure_mono fun q hq h ↦ hq <| by
      rw [sub_apply, cutoffCompExternalTensorCLM_apply, cutoffCompExternalTensorCLM_apply, h]
      exact sub_self _

end CutoffComp


/-! ### Pushforward of external tensor products -/

section Pushforward

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [J.Boundaryless] [T2Space N]
  [SigmaCompactSpace N] [T2Space X] [T2Space Y]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {f : C^∞⟮I, M; IX, X⟯} {g : C^∞⟮J, N; IY, Y⟯}

section IsProperOnSupport

variable {V₀ : M → Type*} [∀ x, AddCommGroup (V₀ x)] [∀ x, Module ℝ (V₀ x)]
  [∀ x, TopologicalSpace (V₀ x)] [∀ x, IsTopologicalAddGroup (V₀ x)]
  [∀ x, ContinuousSMul ℝ (V₀ x)] [TopologicalSpace (TotalSpace F V₀)] [FiberBundle F V₀]
  [VectorBundle ℝ F V₀] [ContMDiffVectorBundle ∞ F V₀ I]
  {W₀ : N → Type*} [∀ y, AddCommGroup (W₀ y)] [∀ y, Module ℝ (W₀ y)]
  [∀ y, TopologicalSpace (W₀ y)] [∀ y, IsTopologicalAddGroup (W₀ y)]
  [∀ y, ContinuousSMul ℝ (W₀ y)] [TopologicalSpace (TotalSpace F' W₀)] [FiberBundle F' W₀]
  [VectorBundle ℝ F' W₀] [ContMDiffVectorBundle ∞ F' W₀ J]
  {S : BundleTest I F V₀ →L_c[ℝ] A} {T : BundleTest J F' W₀ →L_c[ℝ] A}

omit [FiniteDimensional ℝ EX] [IsManifold IX ∞ X] [FiniteDimensional ℝ EY] [IsManifold IY ∞ Y] in
/-- If `f` is proper on the support of `S` and `g` on that of `T`, then `f × g` is proper on the
support of `S ⊠ T`. Here `S` and `T` are functionals on the tests of any bundles `V₀` over `M` and
`W₀` over `N`. -/
theorem _root_.TauCeti.BundleTest.IsProperOnSupport.externalTensorProduct
    (hS : IsProperOnSupport ⇑S f) (hT : IsProperOnSupport ⇑T g) :
    IsProperOnSupport ⇑(BundleTest.externalTensorProduct S T) (f.prodMap g) := by
  rw [ContMDiffMap.coe_prodMap]
  exact hS.prodMap hT (dsupport_externalTensorProduct_subset S T) f.contMDiff.continuous
    g.contMDiff.continuous

end IsProperOnSupport

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [IX.Boundaryless] [SigmaCompactSpace X] [IY.Boundaryless] [SigmaCompactSpace Y]
  {S : BundleTest I F (ContinuousMap.ofClass f *ᵖ V) →L_c[ℝ] A}
  {T : BundleTest J F' (ContinuousMap.ofClass g *ᵖ W) →L_c[ℝ] A}

/-- **Pushforward commutes with the external tensor product.** If `f` is proper on the support of
`S` and `g` on that of `T`, then `(f × g)_* (S ⊠ T) = f_* S ⊠ g_* T`. Here `S ⊠ T` is a functional
on the tests of `f*V ⊠ g*W`, the pullback of `V ⊠ W` along `f × g`, and it is pushed forward along
`f × g` through the cutoff pullbacks `TauCeti.BundleTest.Pullback.cutoffCompExternalTensorCLM`. -/
theorem pushforward_externalTensorProduct (hS : IsProperOnSupport ⇑S f)
    (hT : IsProperOnSupport ⇑T g) :
    (isCutoffPullback_cutoffCompExternalTensorCLM f g).pushforward
        (BundleTest.externalTensorProduct S T) (hS.externalTensorProduct hT) =
      BundleTest.externalTensorProduct (pushforward S hS) (pushforward T hT) := by
  refine eq_externalTensorProduct_iff.2 fun s t ↦ ?_
  -- Cutoffs equal to one near the parts of the supports of `S` and `T` over those of `s` and `t`;
  -- their product serves `S ⊠ T` and `s ⊠ t`.
  obtain ⟨χ, hχc, hχ⟩ := hS.exists_eventually_eq_one s.isCompact_tsupport
  obtain ⟨χ', hχc', hχ'⟩ := hT.exists_eventually_eq_one t.isCompact_tsupport
  have hχχ' : ∀ᶠ z in 𝓝ˢ (dsupport ⇑(BundleTest.externalTensorProduct S T) ∩
      ⇑(f.prodMap g) ⁻¹' closure {y | s.externalTensor t y ≠ 0}), χ.mulProd χ' z = 1 := by
    refine ((hχ.prod_mk hχ').filter_mono (nhdsSet_prod_le _ _) |>.mono fun z hz ↦ ?_)
      |>.filter_mono (nhdsSet_mono fun z hz ↦ ?_)
    · rw [ContMDiffMap.mulProd_apply, hz.1, hz.2, one_mul]
    · obtain ⟨hzS, hzT⟩ := dsupport_externalTensorProduct_subset S T hz.1
      have hz₂ := hz.2
      rw [Set.mem_preimage, ContMDiffMap.prodMap_apply] at hz₂
      obtain ⟨hzs, hzt⟩ := tsupport_externalTensor_subset s t hz₂
      exact ⟨⟨hzS, hzs⟩, hzT, hzt⟩
  rw [(isCutoffPullback_cutoffCompExternalTensorCLM f g).pushforward_apply_eq _ _
      ((hχc.isCompact.prod hχc'.isCompact).of_isClosed_subset (_root_.isClosed_tsupport _)
        (ContMDiffMap.tsupport_mulProd_subset χ χ')) hχχ',
    pushforward_apply_eq_cutoffCompCLM hS s hχc hχ,
    pushforward_apply_eq_cutoffCompCLM hT t hχc' hχ',
    ← externalTensorProduct_externalTensor]
  congr 1
  refine BundleTest.ext fun z ↦ (cutoffCompExternalTensorCLM_apply _ _ f g _ z).trans ?_
  rw [externalTensor_apply, externalTensor_apply,
    cutoffCompCLM_apply, cutoffCompCLM_apply, ContMDiffMap.mulProd_apply]
  exact (ExternalTensor.smul_tmul_smul (χ z.1) (χ' z.2) _ _).symm

section MapPushforward

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {V₀ : M → Type*} [∀ x, AddCommGroup (V₀ x)] [∀ x, Module ℝ (V₀ x)]
  [∀ x, TopologicalSpace (V₀ x)] [∀ x, IsTopologicalAddGroup (V₀ x)]
  [∀ x, ContinuousSMul ℝ (V₀ x)] [TopologicalSpace (TotalSpace G V₀)] [FiberBundle G V₀]
  [VectorBundle ℝ G V₀] [ContMDiffVectorBundle ∞ G V₀ I]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {W₀ : N → Type*} [∀ y, AddCommGroup (W₀ y)] [∀ y, Module ℝ (W₀ y)]
  [∀ y, TopologicalSpace (W₀ y)] [∀ y, IsTopologicalAddGroup (W₀ y)]
  [∀ y, ContinuousSMul ℝ (W₀ y)] [TopologicalSpace (TotalSpace G' W₀)] [FiberBundle G' W₀]
  [VectorBundle ℝ G' W₀] [ContMDiffVectorBundle ∞ G' W₀ J]
  {ϕ : ∀ x, (ContinuousMap.ofClass f *ᵖ V) x →ₗ[ℝ] V₀ x}
  {ψ : ∀ y, (ContinuousMap.ofClass g *ᵖ W) y →ₗ[ℝ] W₀ y}

/-- **Pushforward through bundle morphisms commutes with the external tensor product.** Let `f` be
proper on the support of `S` and `g` on that of `T`, for functionals `S` and `T` on the tests of
bundles `V₀` over `M` and `W₀` over `N`. For smooth families of linear maps `ϕ x : V (f x) → V₀ x`
and `ψ y : W (g y) → W₀ y`, pushing `S ⊠ T` forward along `f × g` through `ϕ x ⊗ ψ y` gives
`f_*^ϕ S ⊠ g_*^ψ T`. -/
theorem mapPushforward_externalTensorProduct
    (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
      (fun p : TotalSpace F (ContinuousMap.ofClass f *ᵖ V) ↦
        (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G V₀)))
    (hψ : ContMDiff (J.prod 𝓘(ℝ, F')) (J.prod 𝓘(ℝ, G')) ∞
      (fun p : TotalSpace F' (ContinuousMap.ofClass g *ᵖ W) ↦
        (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace G' W₀)))
    {S : BundleTest I G V₀ →L_c[ℝ] A} {T : BundleTest J G' W₀ →L_c[ℝ] A}
    (hS : IsProperOnSupport ⇑S f) (hT : IsProperOnSupport ⇑T g) :
    mapPushforward (f := f.prodMap g) (V := ExternalTensor ℝ V W) (U := ExternalTensor ℝ V₀ W₀)
        (fun z ↦ (TensorProduct.map (ϕ z.1) (ψ z.2) :
          V (f z.1) ⊗[ℝ] W (g z.2) →ₗ[ℝ] V₀ z.1 ⊗[ℝ] W₀ z.2))
        (ExternalTensor.contMDiff_totalSpace_map_pullbackProdMap f g hϕ hψ)
        (BundleTest.externalTensorProduct S T) (hS.externalTensorProduct hT) =
      BundleTest.externalTensorProduct (mapPushforward ϕ hϕ S hS) (mapPushforward ψ hψ T hT) := by
  refine eq_externalTensorProduct_iff.2 fun s t ↦ ?_
  obtain ⟨χ, hχc, hχ⟩ := hS.exists_eventually_eq_one s.isCompact_tsupport
  obtain ⟨χ', hχc', hχ'⟩ := hT.exists_eventually_eq_one t.isCompact_tsupport
  rw [mapPushforward_apply_eq_cutoffCompCLM ϕ hϕ hS s hχc hχ,
    mapPushforward_apply_eq_cutoffCompCLM ψ hψ hT t hχc' hχ',
    ← externalTensorProduct_externalTensor]
  -- Near the support of `S ⊠ T`, the tensor product of the cut-off pullbacks of `s` and `t` is the
  -- pullback of `s ⊠ t`.
  refine mapPushforward_apply_of_eventuallyEq _ _ _ _ fun z hz ↦ ?_
  obtain ⟨hzS, hzT⟩ := dsupport_externalTensorProduct_subset S T hz
  filter_upwards [(cutoffCompCLM_eventuallyEq hχc f s hχ hzS).prodMk_nhds
    (cutoffCompCLM_eventuallyEq hχc' g t hχ' hzT)] with w hw
  rw [externalTensor_apply, mapCLM_apply, mapCLM_apply, hw.1, hw.2]
  -- The fibre at `w` of the pullback of `V ⊠ W` is `V (f w.1) ⊗ W (g w.2)` by definition, so the
  -- value of `s ⊠ t` is substituted as a term instead of by `rw`.
  exact ((congrArg (TensorProduct.map (ϕ w.1) (ψ w.2))
    (externalTensor_apply s t (f w.1, g w.2))).trans (TensorProduct.map_tmul ..)).symm

end MapPushforward

end Pushforward

end TauCeti.BundleTest.Pullback
