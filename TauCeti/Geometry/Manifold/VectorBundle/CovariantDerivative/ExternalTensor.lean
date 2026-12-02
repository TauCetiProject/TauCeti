/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# The external product connection

Let `V → M` and `W → N` be finite-rank vector bundles with covariant derivatives `∇^V` and `∇^W`.
The external tensor product `V ⊠ W` (`TauCeti.ExternalTensor`) is the tensor product of the
pullbacks of `V` and `W` along the two projections of `M × N`, so it carries the tensor product
(`CovariantDerivative.tensorProduct`) of the pulled-back connections
(`CovariantDerivative.pullback`): the **external product connection** `∇^V ⊠ ∇^W`
(`CovariantDerivative.externalTensor`), that is `∇^V ⊗ 1 + 1 ⊗ ∇^W`. On the pure tensor
`s ⊠ t : (x, y) ↦ s x ⊗ t y` of sections differentiable at `p = (x, y)` it differentiates each
factor along its own component of the tangent vector:

`(∇^V ⊠ ∇^W)_(u, w) (s ⊠ t) = ∇^V_u s ⊗ t y + s x ⊗ ∇^W_w t`

(`CovariantDerivative.externalTensor_tmul_apply`), and this rule characterizes it
(`CovariantDerivative.eq_externalTensor`). Smooth connections on `V` and `W` give a smooth
connection on `V ⊠ W` (`CovariantDerivative.instContMDiffCovariantDerivativeExternalTensor`), since
pullbacks of smooth connections along the smooth projections are smooth
(`CovariantDerivative.contMDiffCovariantDerivative_pullback`).

This is the connection with which the rough Laplacian of `V ⊠ W` splits as
`∇*∇ ⊗ 1 + 1 ⊗ ∇*∇` over a product of Riemannian manifolds.

## Main definitions and results

* `CovariantDerivative.externalTensor`: the external product connection on `V ⊠ W`.
* `CovariantDerivative.externalTensor_def`: it is the tensor product of the pulled-back connections.
* `CovariantDerivative.externalTensor_tmul_apply`: its value on pure tensors of sections, with
  `CovariantDerivative.externalTensor_tmul_apply_mk_zero` and
  `CovariantDerivative.externalTensor_tmul_apply_zero_mk` along vectors tangent to one factor.
* `CovariantDerivative.eq_externalTensor`: this Leibniz rule characterizes it.
* `CovariantDerivative.instContMDiffCovariantDerivativeExternalTensor`: it is smooth when the
  connections on `V` and `W` are.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 4
  (connections induced on tensor bundles by the product rule).
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff TensorProduct Topology

noncomputable section

namespace CovariantDerivative

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {I : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN]
  {J : ModelWithCorners 𝕜 EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module 𝕜 (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul 𝕜 (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  [ContMDiffVectorBundle 1 G W J]

variable (covV : CovariantDerivative I F V) (covW : CovariantDerivative J G W)

/-- The **external product connection** `∇^V ⊠ ∇^W` on the external tensor product `V ⊠ W` of
bundles over `M` and `N`: the tensor product of the pullbacks of `∇^V` and `∇^W` along the two
projections of `M × N`. On pure tensors it differentiates each factor along its own component of
the tangent vector (`CovariantDerivative.externalTensor_tmul_apply`). -/
def externalTensor :
    CovariantDerivative (I.prod J) (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) :=
  (covV.pullback (J := I.prod J) (ContinuousMap.fst : C(M × N, M))).tensorProduct
    (covW.pullback (J := I.prod J) (ContinuousMap.snd : C(M × N, N)))

/-- The external product connection is the tensor product of the pullbacks of `∇^V` and `∇^W` along
the two projections of `M × N`. -/
theorem externalTensor_def :
    covV.externalTensor covW =
      (covV.pullback (J := I.prod J) (ContinuousMap.fst : C(M × N, M))).tensorProduct
        (covW.pullback (J := I.prod J) (ContinuousMap.snd : C(M × N, N))) :=
  (rfl)

/-- At a section that is not differentiable at `p`, the external product connection vanishes. -/
@[simp] theorem externalTensor_eq_zero_of_not_mdifferentiableAt
    {σ : Π q : M × N, ExternalTensor 𝕜 V W q} {p : M × N}
    (hσ : ¬ MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
      (fun q ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G) (E := ExternalTensor 𝕜 V W) q (σ q)) p) :
    covV.externalTensor covW σ p = 0 := by
  rw [externalTensor_def]
  exact tensorProduct_eq_zero_of_not_mdifferentiableAt _ _ hσ

/-- **The Leibniz rule of the external product connection.** On the pure tensor
`s ⊠ t : (x, y) ↦ s x ⊗ t y` of sections differentiable at `p = (x, y)`,
`(∇^V ⊠ ∇^W)_(u, w) (s ⊠ t) = ∇^V_u s ⊗ t y + s x ⊗ ∇^W_w t`. -/
theorem externalTensor_tmul_apply {s : Π x : M, V x} {t : Π y : N, W y} {p : M × N}
    (hs : MDiffAt (T% s) p.1) (ht : MDiffAt (T% t) p.2) (u : TangentSpace I p.1)
    (w : TangentSpace J p.2) :
    covV.externalTensor covW (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p
        ((u, w) : TangentSpace I p.1 × TangentSpace J p.2) =
      covV s p.1 u ⊗ₜ[𝕜] t p.2 + s p.1 ⊗ₜ[𝕜] covW t p.2 w := by
  have hfst : MDifferentiableAt (I.prod J) I (ContinuousMap.fst : C(M × N, M)) p :=
    mdifferentiableAt_fst
  have hsnd : MDifferentiableAt (I.prod J) J (ContinuousMap.snd : C(M × N, N)) p :=
    mdifferentiableAt_snd
  -- The pullbacks `q ↦ s q.1` and `q ↦ t q.2` are differentiable sections of the pullbacks.
  have hs' : MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, F))
      (fun q ↦ TotalSpace.mk' F (E := (ContinuousMap.fst : C(M × N, M)) *ᵖ V) q (s q.1)) p :=
    (Bundle.Pullback.mdifferentiableAt_iff _ hfst).2 ⟨mdifferentiableAt_id, hs.comp p hfst⟩
  have ht' : MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, G))
      (fun q ↦ TotalSpace.mk' G (E := (ContinuousMap.snd : C(M × N, N)) *ᵖ W) q (t q.2)) p :=
    (Bundle.Pullback.mdifferentiableAt_iff _ hsnd).2 ⟨mdifferentiableAt_id, ht.comp p hsnd⟩
  rw [externalTensor_def]
  refine (tensorProduct_tmul_apply _ _ hs' ht' _).trans ?_
  have h₁ : mfderiv (I.prod J) I (ContinuousMap.fst : C(M × N, M)) p (u, w) = u :=
    congrArg (fun L : TangentSpace (I.prod J) p →L[𝕜] TangentSpace I p.1 ↦ L (u, w)) mfderiv_fst
  have h₂ : mfderiv (I.prod J) J (ContinuousMap.snd : C(M × N, N)) p (u, w) = w :=
    congrArg (fun L : TangentSpace (I.prod J) p →L[𝕜] TangentSpace J p.2 ↦ L (u, w)) mfderiv_snd
  -- The sections `q ↦ s q.1` and `q ↦ s (fst q)` of the pullback agree only up to unfolding
  -- `ContinuousMap.fst`, so state `pullback_apply_comp` for the former before rewriting.
  have hs'' : covV.pullback (J := I.prod J) (ContinuousMap.fst : C(M × N, M)) (fun q ↦ s q.1) p =
      (covV s p.1).comp (mfderiv (I.prod J) I (ContinuousMap.fst : C(M × N, M)) p) :=
    pullback_apply_comp covV _ hfst hs
  have ht'' : covW.pullback (J := I.prod J) (ContinuousMap.snd : C(M × N, N)) (fun q ↦ t q.2) p =
      (covW t p.2).comp (mfderiv (I.prod J) J (ContinuousMap.snd : C(M × N, N)) p) :=
    pullback_apply_comp covW _ hsnd ht
  rw [hs'', ht'']
  exact congrArg₂ (fun (a : V p.1) (b : W p.2) ↦
      (a ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) + (s p.1 ⊗ₜ[𝕜] b : ExternalTensor 𝕜 V W p))
    (congrArg (covV s p.1) h₁) (congrArg (covW t p.2) h₂)

/-- Along a vector `(u, 0)` tangent to the first factor, the external product connection only
differentiates the first factor of a pure tensor: `(∇^V ⊠ ∇^W)_(u, 0) (s ⊠ t) = ∇^V_u s ⊗ t y`. -/
theorem externalTensor_tmul_apply_mk_zero {s : Π x : M, V x} {t : Π y : N, W y} {p : M × N}
    (hs : MDiffAt (T% s) p.1) (ht : MDiffAt (T% t) p.2) (u : TangentSpace I p.1) :
    covV.externalTensor covW (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p
        ((u, 0) : TangentSpace I p.1 × TangentSpace J p.2) =
      (covV s p.1 u ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) := by
  rw [externalTensor_tmul_apply covV covW hs ht, map_zero, TensorProduct.tmul_zero, add_zero]
  -- The two sides differ only in how the fibre `V p.1` of the pullback is presented.
  rfl

/-- Along a vector `(0, w)` tangent to the second factor, the external product connection only
differentiates the second factor of a pure tensor: `(∇^V ⊠ ∇^W)_(0, w) (s ⊠ t) = s x ⊗ ∇^W_w t`. -/
theorem externalTensor_tmul_apply_zero_mk {s : Π x : M, V x} {t : Π y : N, W y} {p : M × N}
    (hs : MDiffAt (T% s) p.1) (ht : MDiffAt (T% t) p.2) (w : TangentSpace J p.2) :
    covV.externalTensor covW (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p
        ((0, w) : TangentSpace I p.1 × TangentSpace J p.2) =
      (s p.1 ⊗ₜ[𝕜] covW t p.2 w : ExternalTensor 𝕜 V W p) := by
  rw [externalTensor_tmul_apply covV covW hs ht, map_zero, TensorProduct.zero_tmul, zero_add]
  -- The two sides differ only in how the fibre `W p.2` of the pullback is presented.
  rfl

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [ContMDiffVectorBundle 1 F V I] [∀ y, IsTopologicalAddGroup (W y)]
  [∀ y, ContinuousSMul 𝕜 (W y)] [ContMDiffVectorBundle 1 G W J] in
/-- Over the product of the base sets of trivializations `e` of `V` and `e'` of `W`, the frame of
`V ⊠ W` induced by them consists of the pure tensors `eᵢ ⊠ fⱼ` of their frames. -/
private theorem localFrame_externalTensor (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (e' : Trivialization G (π G W)) [MemTrivializationAtlas e'] {ι κ : Type*}
    (b₁ : Module.Basis ι 𝕜 F) (b₂ : Module.Basis κ 𝕜 G) {p : M × N}
    (hp : p ∈ e.baseSet ×ˢ e'.baseSet) (k : ι × κ) :
    (e.externalTensor 𝕜 e').localFrame (ProjectiveTensor.basis b₁ b₂) k p =
      (e.localFrame b₁ k.1 p.1 ⊗ₜ[𝕜] e'.localFrame b₂ k.2 p.2 : ExternalTensor 𝕜 V W p) := by
  have hp' : p ∈ (e.externalTensor 𝕜 e').baseSet := by
    rwa [Trivialization.baseSet_externalTensor]
  rw [Trivialization.localFrame_apply_of_mem_baseSet _ _ hp',
    Trivialization.localFrame_apply_of_mem_baseSet _ _ hp.1,
    Trivialization.localFrame_apply_of_mem_baseSet _ _ hp.2]
  simp only [Trivialization.basisAt, Module.Basis.map_apply,
    Trivialization.linearEquivAt_symm_apply, ProjectiveTensor.basis_apply]
  exact Trivialization.externalTensor_symm_apply_tmul hp _ _

/-- **The Leibniz rule characterizes the external product connection.** If a covariant derivative
on `V ⊠ W` differentiates pure tensors `s ⊠ t` of sections differentiable at `p = (x, y)` by
`∇_(u, w) (s ⊠ t) = ∇^V_u s ⊗ t y + s x ⊗ ∇^W_w t`, then it agrees at `p` with
`CovariantDerivative.externalTensor` on every section differentiable at `p`. -/
theorem eq_externalTensor_apply
    {cov : CovariantDerivative (I.prod J) (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W)}
    {p : M × N}
    (h : ∀ (s : Π x : M, V x) (t : Π y : N, W y), MDiffAt (T% s) p.1 → MDiffAt (T% t) p.2 →
      ∀ (u : TangentSpace I p.1) (w : TangentSpace J p.2),
        cov (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p
            ((u, w) : TangentSpace I p.1 × TangentSpace J p.2) =
          covV s p.1 u ⊗ₜ[𝕜] t p.2 + s p.1 ⊗ₜ[𝕜] covW t p.2 w)
    {σ : Π q : M × N, ExternalTensor 𝕜 V W q}
    (hσ : MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
      (fun q ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G) (E := ExternalTensor 𝕜 V W) q (σ q)) p) :
    cov σ p = covV.externalTensor covW σ p := by
  -- Compare the two on the frame `eᵢ ⊠ fⱼ` induced by the trivializations of `V` and `W` at `p`.
  set e := trivializationAt F V p.1
  set e' := trivializationAt G W p.2
  set b₁ := Module.finBasis 𝕜 F
  set b₂ := Module.finBasis 𝕜 G
  have hp : p ∈ e.baseSet ×ˢ e'.baseSet :=
    ⟨mem_baseSet_trivializationAt F V p.1, mem_baseSet_trivializationAt G W p.2⟩
  have hp' : p ∈ (e.externalTensor 𝕜 e').baseSet := by
    rwa [Trivialization.baseSet_externalTensor]
  refine TauCeti.Manifold.covariantDerivative_eq_of_localFrame_eq (ProjectiveTensor.basis b₁ b₂)
    (e := e.externalTensor 𝕜 e') cov.isCovariantDerivativeOn
    (covV.externalTensor covW).isCovariantDerivativeOn hp' (fun k ↦ ?_) hσ
  have hs : MDiffAt (T% (e.localFrame b₁ k.1)) p.1 :=
    (contMDiffAt_localFrame_of_mem (n := 1) e b₁ k.1 hp.1).mdifferentiableAt one_ne_zero
  have ht : MDiffAt (T% (e'.localFrame b₂ k.2)) p.2 :=
    (contMDiffAt_localFrame_of_mem (n := 1) e' b₂ k.2 hp.2).mdifferentiableAt one_ne_zero
  have hk := (contMDiffAt_localFrame_of_mem (n := 1) (I := I.prod J) _
    (ProjectiveTensor.basis b₁ b₂) k hp').mdifferentiableAt one_ne_zero
  -- Near `p` the frame vector `eᵢ ⊠ fⱼ` is the pure tensor of the frame sections, on which both
  -- covariant derivatives follow the Leibniz rule.
  have heq : ∀ᶠ q in 𝓝 p,
      (e.externalTensor 𝕜 e').localFrame (ProjectiveTensor.basis b₁ b₂) k q =
        (e.localFrame b₁ k.1 q.1 ⊗ₜ[𝕜] e'.localFrame b₂ k.2 q.2 : ExternalTensor 𝕜 V W q) := by
    filter_upwards [(e.open_baseSet.prod e'.open_baseSet).mem_nhds hp] with q hq
    exact localFrame_externalTensor e e' b₁ b₂ hq k
  rw [cov.isCovariantDerivativeOn.congr_of_eventuallyEq_of_mem hk heq,
    (covV.externalTensor covW).isCovariantDerivativeOn.congr_of_eventuallyEq_of_mem hk heq]
  ext v
  exact (h _ _ hs ht v.1 v.2).trans (externalTensor_tmul_apply covV covW hs ht v.1 v.2).symm

/-- **The Leibniz rule characterizes the external product connection.** A covariant derivative on
`V ⊠ W` that differentiates pure tensors `s ⊠ t` of differentiable sections by
`∇_(u, w) (s ⊠ t) = ∇^V_u s ⊗ t y + s x ⊗ ∇^W_w t` and vanishes on sections that are not
differentiable at the base point is `CovariantDerivative.externalTensor`. -/
theorem eq_externalTensor
    {cov : CovariantDerivative (I.prod J) (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W)}
    (h : ∀ (p : M × N) (s : Π x : M, V x) (t : Π y : N, W y), MDiffAt (T% s) p.1 →
      MDiffAt (T% t) p.2 → ∀ (u : TangentSpace I p.1) (w : TangentSpace J p.2),
        cov (fun q ↦ (s q.1 ⊗ₜ[𝕜] t q.2 : ExternalTensor 𝕜 V W q)) p
            ((u, w) : TangentSpace I p.1 × TangentSpace J p.2) =
          covV s p.1 u ⊗ₜ[𝕜] t p.2 + s p.1 ⊗ₜ[𝕜] covW t p.2 w)
    (h₀ : ∀ (σ : Π q : M × N, ExternalTensor 𝕜 V W q) (p : M × N),
      ¬ MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
        (fun q ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G) (E := ExternalTensor 𝕜 V W) q (σ q)) p →
        cov σ p = 0) :
    cov = covV.externalTensor covW := by
  ext σ p : 3
  by_cases hσ : MDifferentiableAt (I.prod J) ((I.prod J).prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G))
    (fun q ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G) (E := ExternalTensor 𝕜 V W) q (σ q)) p
  · exact eq_externalTensor_apply covV covW (h p) hσ
  · rw [h₀ σ p hσ, externalTensor_eq_zero_of_not_mdifferentiableAt covV covW hσ]

end General

section Smooth

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N] [T2Space N]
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
  (covV : CovariantDerivative I F V) (covW : CovariantDerivative J G W)
  [ContMDiffCovariantDerivative covV ∞] [ContMDiffCovariantDerivative covW ∞]

/-- Smooth connections on `V` and `W` induce a smooth external product connection on `V ⊠ W`. -/
instance instContMDiffCovariantDerivativeExternalTensor :
    ContMDiffCovariantDerivative (covV.externalTensor covW) ∞ := by
  have := covV.contMDiffCovariantDerivative_pullback (J := I.prod J)
    (f := (ContinuousMap.fst : C(M × N, M))) contMDiff_fst
  have := covW.contMDiffCovariantDerivative_pullback (J := I.prod J)
    (f := (ContinuousMap.snd : C(M × N, N))) contMDiff_snd
  rw [externalTensor_def]
  infer_instance

end Smooth

end CovariantDerivative
