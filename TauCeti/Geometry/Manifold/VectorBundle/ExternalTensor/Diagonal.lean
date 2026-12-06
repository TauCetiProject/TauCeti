/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelWithCorners.ProdWithLp
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic

/-!
# External tensor products along the diagonal

Let `V` and `W` be finite-rank vector bundles over a manifold `M`. The pullback `Δ*(V ⊠ W)` of
their external tensor product along the diagonal `Δ : M → M × M` (`TauCeti.diagonalWithLp`) and
their tensor product `V ⊗ W` are bundles over `M` with the same fibre `V x ⊗ W x` over `x`. This
file identifies the two fibres (`TauCeti.ExternalTensor.diagonalEquiv`) and shows that the
identification and its inverse are `C^n` sections of the hom bundles between `Δ*(V ⊠ W)` and
`V ⊗ W` (`TauCeti.ExternalTensor.contMDiff_diagonalEquiv`), so that it acts on sections and on
distributional sections. In the trivializations induced by trivializations `t` of `V` and `t'` of
`W`, both bundles read a pure tensor `v ⊗ w` as `t v ⊗ t' w`, so the identification has identity
coordinates.

The restriction of `V ⊠ W` to the diagonal is how products are obtained from external tensor
products: the product of a section of `V` and a section of `W`, a section of `V ⊗ W`, is the
restriction to the diagonal of their external tensor product.

## Main declarations

* `TauCeti.ExternalTensor.diagonalEquiv`: the identification of the fibres of `Δ*(V ⊠ W)` and
  `V ⊗ W`.
* `TauCeti.ExternalTensor.contMDiff_diagonalEquiv`,
  `TauCeti.ExternalTensor.contMDiff_diagonalEquiv_symm`: it and its inverse are `C^n` sections of
  the hom bundles.

## References

* J. M. Lee, *Introduction to Smooth Manifolds* (2nd ed.), Chapter 10 (pullbacks and tensor
  products of vector bundles).
-/

public noncomputable section

open Bundle Set
open scoped Manifold TensorProduct ContDiff

namespace TauCeti.ExternalTensor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {n : WithTop ℕ∞}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  [∀ x, TopologicalSpace (V x ⊗[𝕜] W x)] [∀ x, IsModuleTopology 𝕜 (V x ⊗[𝕜] W x)]

variable (I V W) in
/-- **The external tensor product along the diagonal.** The fibre over `x` of the pullback
`Δ*(V ⊠ W)` of the external tensor product along the diagonal is `V x ⊗ W x`, the fibre of the
tensor product `V ⊗ W`. Both carry their module topology. -/
def diagonalEquiv (x : M) :
    ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor 𝕜 V W)) x ≃L[𝕜]
      V x ⊗[𝕜] W x :=
  haveI : IsModuleTopology 𝕜 (((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ
      (ExternalTensor 𝕜 V W)) x) :=
    inferInstanceAs (IsModuleTopology 𝕜 (ExternalTensor 𝕜 V W (x, x)))
  -- The two fibres are `V x ⊗ W x` by definition.
  let e : ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor 𝕜 V W)) x ≃ₗ[𝕜]
      V x ⊗[𝕜] W x :=
    LinearEquiv.refl 𝕜 (V x ⊗[𝕜] W x)
  e.toContinuousLinearEquivOfIsModuleTopology

omit [CompleteSpace 𝕜] [∀ x, TopologicalSpace (V x)] [∀ x, TopologicalSpace (W x)] in
/-- The identification of the fibres of `Δ*(V ⊠ W)` and of `V ⊗ W` keeps every vector. -/
theorem diagonalEquiv_apply (x : M)
    (z : ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor 𝕜 V W)) x) :
    diagonalEquiv I V W x z = z :=
  -- The module topology of the pullback fibre, as in `diagonalEquiv`.
  haveI : IsModuleTopology 𝕜 (((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ
      (ExternalTensor 𝕜 V W)) x) :=
    inferInstanceAs (IsModuleTopology 𝕜 (ExternalTensor 𝕜 V W (x, x)))
  congrFun (LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology _) z

omit [CompleteSpace 𝕜] [∀ x, TopologicalSpace (V x)] [∀ x, TopologicalSpace (W x)] in
/-- The inverse identification of the fibres of `V ⊗ W` and of `Δ*(V ⊠ W)` keeps every vector. -/
theorem diagonalEquiv_symm_apply (x : M) (z : V x ⊗[𝕜] W x) :
    (diagonalEquiv I V W x).symm z = z :=
  (diagonalEquiv I V W x).symm_apply_eq.2 (diagonalEquiv_apply x z).symm

/-- Over the base sets of the preferred trivializations of `V` and `W` at `a`, the preferred
trivializations at `a` of `V ⊗ W` and of `Δ*(V ⊠ W)` give a vector the same coordinates. -/
private theorem snd_trivializationAt_tensorProduct_eq (a : M) {x : M}
    (hx : x ∈ (trivializationAt F V a).baseSet ∩ (trivializationAt G W a).baseSet)
    (z : ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor 𝕜 V W)) x) :
    (trivializationAt (ProjectiveTensor 𝕜 F G) (fun x ↦ V x ⊗[𝕜] W x) a
        ⟨x, diagonalEquiv I V W x z⟩).2 =
      (trivializationAt (ProjectiveTensor 𝕜 F G)
        ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor 𝕜 V W)) a ⟨x, z⟩).2 := by
  -- The preferred trivialization of a pullback is the pullback of the preferred one, which reads
  -- a vector over `x` as the preferred trivialization of `V ⊠ W` at `(a, a)` reads it over
  -- `(x, x)`.
  have h : trivializationAt (ProjectiveTensor 𝕜 F G)
      ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor 𝕜 V W)) a =
        (trivializationAt (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) (a, a)).pullback
          (ContinuousMap.ofClass (diagonalWithLp I M)) :=
    FiberBundle.pullback_trivializationAt' _ a
  rw [h]
  have hxx : (x, x) ∈ (trivializationAt (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W)
      (a, a)).baseSet := by
    rw [trivializationAt_eq, Trivialization.baseSet_externalTensor]
    exact ⟨hx.1, hx.2⟩
  -- Both sides are linear in `z`, so it suffices to compare them on pure tensors, which both
  -- read as `t v ⊗ t' w`.
  have hT := Trivialization.coe_linearMapAt_of_mem (R := 𝕜)
    ((trivializationAt F V a).tensorProduct 𝕜 (trivializationAt G W a)) (b := x)
    (by rwa [Trivialization.baseSet_tensorProduct])
  have hS := Trivialization.coe_linearMapAt_of_mem (R := 𝕜)
    (trivializationAt (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) (a, a)) (b := (x, x)) hxx
  have hL (v : V x) (w : W x) :
      ((trivializationAt F V a).tensorProduct 𝕜 (trivializationAt G W a) ⟨x, v ⊗ₜ[𝕜] w⟩).2 =
        ProjectiveTensor.mk ((trivializationAt F V a ⟨x, v⟩).2 ⊗ₜ[𝕜]
          (trivializationAt G W a ⟨x, w⟩).2) :=
    congrArg Prod.snd (Trivialization.tensorProduct_apply_mk_tmul hx v w)
  have hR (v : V x) (w : W x) :
      (trivializationAt (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) (a, a)
          ⟨(x, x), (v ⊗ₜ[𝕜] w : ExternalTensor 𝕜 V W (x, x))⟩).2 =
        ProjectiveTensor.mk ((trivializationAt F V a ⟨x, v⟩).2 ⊗ₜ[𝕜]
          (trivializationAt G W a ⟨x, w⟩).2) :=
    trivializationAt_apply_mk_tmul hxx v w
  -- The pulled-back trivialization reads `z` over `x` as the trivialization of `V ⊠ W` reads it
  -- over `Δ x`.
  rw [tensorProduct_trivializationAt, Trivialization.pullback_apply]
  -- `Pullback.lift` keeps every vector and `Δ x = (x, x)`. The fibres `Δ*(V ⊠ W) x` and
  -- `(V ⊠ W) (Δ x)` agree only by definition, so `Pullback.lift_mk` and `diagonalWithLp_apply`
  -- cannot be rewritten here (the rewritten vector `z` is ill-typed in its new fibre, or the
  -- pattern is not found up to reducible unfolding). Restate the goal instead.
  change ((trivializationAt F V a).tensorProduct 𝕜 (trivializationAt G W a)
      ⟨x, diagonalEquiv I V W x z⟩).2 =
    (trivializationAt (ProjectiveTensor 𝕜 F G) (ExternalTensor 𝕜 V W) (a, a) ⟨(x, x), z⟩).2
  rw [← congrFun hT, ← congrFun hS z]
  -- `diagonalEquiv` keeps every vector; then compare the two linear maps on pure tensors.
  refine (congrArg _ (diagonalEquiv_apply x z)).trans ?_
  exact LinearMap.congr_fun (TensorProduct.ext' fun v w ↦ ((congrFun hT _).trans
    ((hL v w).trans ((hR v w).symm.trans (congrFun hS _).symm)))) z

/-- **The external tensor product along the diagonal is the tensor product.** The identification
of the fibres of `Δ*(V ⊠ W)` and of `V ⊗ W` (`TauCeti.ExternalTensor.diagonalEquiv`) is a `C^n`
section of the hom bundle from `Δ*(V ⊠ W)` to `V ⊗ W`. -/
theorem contMDiff_diagonalEquiv :
    ContMDiff I (I.prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G →L[𝕜] ProjectiveTensor 𝕜 F G)) n
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G →L[𝕜] ProjectiveTensor 𝕜 F G)
        (E := fun x ↦ ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor 𝕜 V W)) x
          →L[𝕜] V x ⊗[𝕜] W x) x (diagonalEquiv I V W x : _ →L[𝕜] _)) := by
  -- In the preferred trivializations at each point the identification has identity coordinates.
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ContinuousLinearMap.id 𝕜 (ProjectiveTensor 𝕜 F G)) fun a x hx₁ hx₂ ↦ ?_
  have hx : x ∈ (trivializationAt F V a).baseSet ∩ (trivializationAt G W a).baseSet := by
    rwa [tensorProduct_trivializationAt_baseSet] at hx₂
  ext u
  rw [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply_of_mem _ _ hx₂,
    ContinuousLinearEquiv.coe_coe, snd_trivializationAt_tensorProduct_eq a hx,
    Trivialization.symmL_apply _ hx₁, Trivialization.apply_mk_symm _ hx₁,
    ContinuousLinearMap.id_apply]

/-- The inverse identification of `V ⊗ W` with `Δ*(V ⊠ W)`
(`TauCeti.ExternalTensor.contMDiff_diagonalEquiv`) is a `C^n` section of the hom bundle as well. -/
theorem contMDiff_diagonalEquiv_symm :
    ContMDiff I (I.prod 𝓘(𝕜, ProjectiveTensor 𝕜 F G →L[𝕜] ProjectiveTensor 𝕜 F G)) n
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 F G →L[𝕜] ProjectiveTensor 𝕜 F G)
        (E := fun x ↦ V x ⊗[𝕜] W x →L[𝕜]
          ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor 𝕜 V W)) x) x
        ((diagonalEquiv I V W x).symm : _ →L[𝕜] _)) := by
  -- In the preferred trivializations at each point the inverse has identity coordinates too.
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ContinuousLinearMap.id 𝕜 (ProjectiveTensor 𝕜 F G)) fun a x hx₁ hx₂ ↦ ?_
  have hx : x ∈ (trivializationAt F V a).baseSet ∩ (trivializationAt G W a).baseSet := by
    rwa [tensorProduct_trivializationAt_baseSet] at hx₁
  ext u
  rw [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply_of_mem _ _ hx₂,
    ContinuousLinearEquiv.coe_coe, ← snd_trivializationAt_tensorProduct_eq a hx,
    ContinuousLinearEquiv.apply_symm_apply, Trivialization.symmL_apply _ hx₁,
    Trivialization.apply_mk_symm _ hx₁, ContinuousLinearMap.id_apply]

end TauCeti.ExternalTensor
