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

(`CovariantDerivative.externalTensor_tmul_apply`). Smooth connections on `V` and `W` give a smooth
connection on `V ⊠ W` (`CovariantDerivative.instContMDiffCovariantDerivativeExternalTensor`), since
pullbacks of smooth connections along the smooth projections are smooth
(`CovariantDerivative.contMDiffCovariantDerivative_pullback`).

This is the connection with which the rough Laplacian of `V ⊠ W` splits as
`∇*∇ ⊗ 1 + 1 ⊗ ∇*∇` over a product of Riemannian manifolds.

## Main definitions and results

* `CovariantDerivative.externalTensor`: the external product connection on `V ⊠ W`.
* `CovariantDerivative.externalTensor_tmul_apply`: its value on pure tensors of sections.
* `CovariantDerivative.instContMDiffCovariantDerivativeExternalTensor`: it is smooth when the
  connections on `V` and `W` are.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 4
  (connections induced on tensor bundles by the product rule).
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff TensorProduct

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
  rw [externalTensor]
  refine (tensorProduct_tmul_apply _ _ hs' ht' _).trans ?_
  have h₁ : mfderiv (I.prod J) I (ContinuousMap.fst : C(M × N, M)) p (u, w) = u :=
    congrArg (fun L : TangentSpace (I.prod J) p →L[𝕜] TangentSpace I p.1 ↦ L (u, w)) mfderiv_fst
  have h₂ : mfderiv (I.prod J) J (ContinuousMap.snd : C(M × N, N)) p (u, w) = w :=
    congrArg (fun L : TangentSpace (I.prod J) p →L[𝕜] TangentSpace J p.2 ↦ L (u, w)) mfderiv_snd
  -- The sections `q ↦ s q.1` and `q ↦ s (fst q)` of the pullback agree only up to unfolding
  -- `ContinuousMap.fst`, so `rw` cannot find the pattern of `pullback_apply_comp`.
  erw [pullback_apply_comp covV _ hfst hs, pullback_apply_comp covW _ hsnd ht]
  exact congrArg₂ (fun (a : V p.1) (b : W p.2) ↦
      (a ⊗ₜ[𝕜] t p.2 : ExternalTensor 𝕜 V W p) + (s p.1 ⊗ₜ[𝕜] b : ExternalTensor 𝕜 V W p))
    (congrArg (covV s p.1) h₁) (congrArg (covW t p.2) h₂)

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
  rw [externalTensor]
  infer_instance

end Smooth

end CovariantDerivative
