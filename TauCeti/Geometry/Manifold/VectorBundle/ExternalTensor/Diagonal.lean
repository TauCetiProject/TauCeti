/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelWithCorners.ProdWithLp
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.ModelChange
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The external tensor product along the diagonal

Let `V` and `W` be finite-rank vector bundles over a manifold `M`, and let
`Δ : M → M × M`, `x ↦ (x, x)`, be the diagonal, smooth for the Euclidean product model
`I.prodWithLp I` (`TauCeti.diagonalWithLp`). The pullback `Δ*(V ⊠ W)` of the external tensor
product and the tensor product bundle `V ⊗ W` are bundles over `M` with the same fibre
`V x ⊗ W x` over `x`. This file shows that the identity of these fibres
(`TauCeti.ExternalTensor.diagonalEquiv`) is a `C^n` section of the Hom bundle from `Δ*(V ⊠ W)`
to `V ⊗ W` (`TauCeti.ExternalTensor.contMDiff_diagonalEquiv`), and so is its inverse. In the
trivializations induced by trivializations `t` of `V` and `t'` of `W`, both bundles read a pure
tensor `v ⊗ w` as `t v ⊗ t' w`, so the identification has identity coordinates.

The scalars `R` of the bundles may be larger than the field `𝕜` of the manifold, as for complex
vector bundles over a real manifold: the tensor products are taken over `R`, and the identification
is a `𝕜`-linear map, a section of the Hom bundle of the underlying bundles over `𝕜`.

A smooth section of a Hom bundle acts on distributional sections
(`TauCeti.BundleDistribution.mapCLM`). Through this identification, the pullback along the
diagonal of the external tensor product `S ⊠ T` of distributional sections of `V` and `W`, a
distributional section of `Δ*(V ⊠ W)`, is compared with their product, a distributional section of
`V ⊗ W` (`TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product.BundleDiagonal` for
real bundles, and its submodule `Complex` for complex ones).

## Main declarations

* `TauCeti.ExternalTensor.diagonalEquiv`: the identification `(Δ*(V ⊠ W))_x ≃ V x ⊗ W x`.
* `TauCeti.ExternalTensor.contMDiff_diagonalEquiv`,
  `TauCeti.ExternalTensor.contMDiff_diagonalEquiv_symm`: it and its inverse are `C^n` sections of
  the Hom bundles.

## References

* J. M. Lee, *Introduction to Smooth Manifolds* (2nd ed.), Chapter 10 (pullbacks and tensor
  products of vector bundles).
-/

public noncomputable section

open Bundle Set
open scoped Manifold TensorProduct ContDiff

namespace TauCeti.ExternalTensor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {R : Type*} [NontriviallyNormedField R] [Module 𝕜 R]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module R (V x)]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module R (W x)]
  [∀ x, TopologicalSpace (V x ⊗[R] W x)] [∀ x, IsModuleTopology R (V x ⊗[R] W x)]
  [∀ x, Module 𝕜 (V x ⊗[R] W x)] [∀ x, IsScalarTower 𝕜 R (V x ⊗[R] W x)]
  [∀ p, Module 𝕜 (ExternalTensor R V W p)] [∀ p, IsScalarTower 𝕜 R (ExternalTensor R V W p)]

variable (I R V W) in
/-- **The external tensor product restricted to the diagonal.** The fibre at `x` of the pullback
`Δ*(V ⊠ W)` of the external tensor product along the diagonal `Δ : x ↦ (x, x)` is
`(V ⊠ W)_{(x, x)} = V x ⊗ W x`, the fibre at `x` of the tensor product bundle `V ⊗ W`. Both carry
their module topology over the scalars `R` of the bundles, so the identity is a continuous linear
equivalence, here over a field `𝕜` acting through `R`. -/
def diagonalEquiv (x : M) :
    ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor R V W)) x ≃L[𝕜]
      V x ⊗[R] W x :=
  let l : ExternalTensor R V W (x, x) ≃ₗ[R] V x ⊗[R] W x := LinearEquiv.refl R (V x ⊗[R] W x)
  let e := l.toContinuousLinearEquivOfIsModuleTopology
  { toLinearEquiv := e.toLinearEquiv.restrictScalars 𝕜
    continuous_toFun := e.continuous
    continuous_invFun := e.symm.continuous }

variable (I R V W) in
/-- The identification of the fibres of `Δ*(V ⊠ W)` and of `V ⊗ W` keeps every vector. -/
theorem diagonalEquiv_apply (x : M)
    (z : ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor R V W)) x) :
    diagonalEquiv I R V W x z = z :=
  let l : ExternalTensor R V W (x, x) ≃ₗ[R] V x ⊗[R] W x := LinearEquiv.refl R (V x ⊗[R] W x)
  congrFun l.coe_toContinuousLinearEquivOfIsModuleTopology z

variable (I R V W) in
/-- The inverse identification of the fibres of `V ⊗ W` and of `Δ*(V ⊠ W)` keeps every vector. -/
theorem diagonalEquiv_symm_apply (x : M) (z : V x ⊗[R] W x) :
    (diagonalEquiv I R V W x).symm z = z :=
  (diagonalEquiv I R V W x).symm_apply_eq.2 (diagonalEquiv_apply I R V W x z).symm

variable [CompleteSpace R]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace R F] [FiniteDimensional R F]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle R F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace R F'] [FiniteDimensional R F']
  [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle R F' W]

/-- Over the base sets of the preferred trivializations of `V` and `W` at `a`, the preferred
trivializations at `a` of `V ⊗ W` and of `Δ*(V ⊠ W)` give a vector the same coordinates: both
read a pure tensor `v ⊗ w` as `t v ⊗ t' w`. -/
private theorem snd_trivializationAt_tensorProduct_eq (a : M) {x : M}
    (hx : x ∈ (trivializationAt F V a).baseSet ∩ (trivializationAt F' W a).baseSet)
    (z : ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor R V W)) x) :
    (trivializationAt (ProjectiveTensor R F F') (fun x ↦ V x ⊗[R] W x) a
        ⟨x, diagonalEquiv I R V W x z⟩).2 =
      (trivializationAt (ProjectiveTensor R F F')
        ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor R V W)) a ⟨x, z⟩).2 := by
  -- The preferred trivialization of a pullback is the pullback of the preferred one, which reads
  -- a vector over `x` as the preferred trivialization of `V ⊠ W` at `(a, a)` reads it over
  -- `(x, x)`.
  have h : trivializationAt (ProjectiveTensor R F F')
      ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor R V W)) a =
        (trivializationAt (ProjectiveTensor R F F') (ExternalTensor R V W) (a, a)).pullback
          (ContinuousMap.ofClass (diagonalWithLp I M)) :=
    FiberBundle.pullback_trivializationAt' _ a
  rw [h]
  have hxx : (x, x) ∈ (trivializationAt (ProjectiveTensor R F F') (ExternalTensor R V W)
      (a, a)).baseSet := by
    rw [trivializationAt_eq, Trivialization.baseSet_externalTensor]
    exact ⟨hx.1, hx.2⟩
  -- Both sides are linear in `z`, so it suffices to compare them on pure tensors, which both
  -- read as `t v ⊗ t' w`.
  have hT := Trivialization.coe_linearMapAt_of_mem (R := R)
    ((trivializationAt F V a).tensorProduct R (trivializationAt F' W a)) (b := x)
    (by rwa [Trivialization.baseSet_tensorProduct])
  have hS := Trivialization.coe_linearMapAt_of_mem (R := R)
    (trivializationAt (ProjectiveTensor R F F') (ExternalTensor R V W) (a, a)) (b := (x, x)) hxx
  have hL (v : V x) (w : W x) :
      ((trivializationAt F V a).tensorProduct R (trivializationAt F' W a) ⟨x, v ⊗ₜ[R] w⟩).2 =
        ProjectiveTensor.mk ((trivializationAt F V a ⟨x, v⟩).2 ⊗ₜ[R]
          (trivializationAt F' W a ⟨x, w⟩).2) :=
    congrArg Prod.snd (Trivialization.tensorProduct_apply_mk_tmul hx v w)
  have hR (v : V x) (w : W x) :
      (trivializationAt (ProjectiveTensor R F F') (ExternalTensor R V W) (a, a)
          ⟨(x, x), (v ⊗ₜ[R] w : ExternalTensor R V W (x, x))⟩).2 =
        ProjectiveTensor.mk ((trivializationAt F V a ⟨x, v⟩).2 ⊗ₜ[R]
          (trivializationAt F' W a ⟨x, w⟩).2) :=
    trivializationAt_apply_mk_tmul hxx v w
  -- The pulled-back trivialization reads `z` over `x` as the trivialization of `V ⊠ W` reads it
  -- over `Δ x`.
  rw [tensorProduct_trivializationAt, Trivialization.pullback_apply]
  -- `Pullback.lift` keeps every vector and `Δ x = (x, x)`. The fibres `Δ*(V ⊠ W) x` and
  -- `(V ⊠ W) (Δ x)` agree only by definition, so `Pullback.lift_mk` and `diagonalWithLp_apply`
  -- cannot be rewritten here (the rewritten vector `z` is ill-typed in its new fibre, or the
  -- pattern is not found up to reducible unfolding). Restate the goal instead.
  change ((trivializationAt F V a).tensorProduct R (trivializationAt F' W a)
      ⟨x, diagonalEquiv I R V W x z⟩).2 =
    (trivializationAt (ProjectiveTensor R F F') (ExternalTensor R V W) (a, a) ⟨(x, x), z⟩).2
  rw [← congrFun hT, ← congrFun hS z]
  -- `diagonalEquiv` keeps every vector; then compare the two linear maps on pure tensors.
  refine (congrArg _ (diagonalEquiv_apply I R V W x z)).trans ?_
  exact LinearMap.congr_fun (TensorProduct.ext' fun v w ↦ ((congrFun hT _).trans
    ((hL v w).trans ((hR v w).symm.trans (congrFun hS _).symm)))) z

variable [NormedSpace 𝕜 (ProjectiveTensor R F F')]
  [VectorBundle 𝕜 (ProjectiveTensor R F F') (fun x ↦ V x ⊗[R] W x)]
  [VectorBundle 𝕜 (ProjectiveTensor R F F') (ExternalTensor R V W)]

/-- **The identification of `Δ*(V ⊠ W)` with `V ⊗ W` is `C^n`**: the identities
`(Δ*(V ⊠ W))_x = V x ⊗ W x` form a `C^n` section of the Hom bundle from `Δ*(V ⊠ W)` to `V ⊗ W`,
for every `n` and with no smoothness assumption on `V` and `W`. The tensor products are taken over
the scalars `R` of `V` and `W`, and the Hom bundle over the field `𝕜` of the manifold. In the
trivializations induced by trivializations `t` of `V` and `t'` of `W`, both bundles read a pure
tensor `v ⊗ w` as `t v ⊗ t' w`, so the identification has identity coordinates. -/
theorem contMDiff_diagonalEquiv [∀ x, ContinuousSMul 𝕜 (V x ⊗[R] W x)] :
    ContMDiff I (I.prod 𝓘(𝕜, ProjectiveTensor R F F' →L[𝕜] ProjectiveTensor R F F')) n
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor R F F' →L[𝕜] ProjectiveTensor R F F')
        (E := fun x ↦ ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ
          (ExternalTensor R V W)) x →L[𝕜] V x ⊗[R] W x) x
        (diagonalEquiv I R V W x).toContinuousLinearMap) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ContinuousLinearMap.id 𝕜 (ProjectiveTensor R F F')) fun a x hx₁ hx₂ ↦ ?_
  have hx : x ∈ (trivializationAt F V a).baseSet ∩ (trivializationAt F' W a).baseSet := by
    rwa [tensorProduct_trivializationAt_baseSet] at hx₂
  ext u
  rw [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply_of_mem _ _ hx₂,
    ContinuousLinearEquiv.coe_coe, snd_trivializationAt_tensorProduct_eq a hx,
    Trivialization.symmL_apply _ hx₁, Trivialization.apply_mk_symm _ hx₁,
    ContinuousLinearMap.id_apply]

/-- The inverse identification of `V ⊗ W` with `Δ*(V ⊠ W)`
(`TauCeti.ExternalTensor.contMDiff_diagonalEquiv`) is a `C^n` section of the Hom bundle as well. -/
theorem contMDiff_diagonalEquiv_symm [∀ p, ContinuousSMul 𝕜 (ExternalTensor R V W p)] :
    ContMDiff I (I.prod 𝓘(𝕜, ProjectiveTensor R F F' →L[𝕜] ProjectiveTensor R F F')) n
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor R F F' →L[𝕜] ProjectiveTensor R F F')
        (E := fun x ↦ V x ⊗[R] W x →L[𝕜]
          ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor R V W)) x) x
        (diagonalEquiv I R V W x).symm.toContinuousLinearMap) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ContinuousLinearMap.id 𝕜 (ProjectiveTensor R F F')) fun a x hx₁ hx₂ ↦ ?_
  have hx : x ∈ (trivializationAt F V a).baseSet ∩ (trivializationAt F' W a).baseSet := by
    rwa [tensorProduct_trivializationAt_baseSet] at hx₁
  ext u
  rw [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply_of_mem _ _ hx₂,
    ContinuousLinearEquiv.coe_coe, ← snd_trivializationAt_tensorProduct_eq a hx,
    ContinuousLinearEquiv.apply_symm_apply, Trivialization.symmL_apply _ hx₁,
    Trivialization.apply_mk_symm _ hx₁, ContinuousLinearMap.id_apply]

end TauCeti.ExternalTensor
