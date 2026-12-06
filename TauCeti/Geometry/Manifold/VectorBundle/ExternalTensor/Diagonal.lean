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

/-!
# The external tensor product along the diagonal

Let `V` and `W` be finite-rank real vector bundles over a manifold `M`, and let
`Δ : M → M × M`, `x ↦ (x, x)`, be the diagonal, smooth for the Euclidean product model
`I.prodWithLp I` (`TauCeti.diagonalWithLp`). The pullback `Δ*(V ⊠ W)` of the external tensor
product and the tensor product bundle `V ⊗ W` are bundles over `M` with the same fibre
`V x ⊗ W x` over `x`. This file shows that the identity of these fibres
(`TauCeti.ExternalTensor.diagonalEquiv`) is a smooth section of the Hom bundle from `Δ*(V ⊠ W)`
to `V ⊗ W` (`TauCeti.ExternalTensor.contMDiff_diagonalEquiv`), and so is its inverse. In the
trivializations induced by trivializations `t` of `V` and `t'` of `W`, both bundles read a pure
tensor `v ⊗ w` as `t v ⊗ t' w`, so the identification has identity coordinates.

A smooth section of a Hom bundle acts on distributional sections
(`TauCeti.BundleDistribution.mapCLM`). Through this identification, the pullback along the
diagonal of the external tensor product `S ⊠ T` of distributional sections of `V` and `W`, a
distributional section of `Δ*(V ⊠ W)`, is compared with their product, a distributional section of
`V ⊗ W` (`TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product.BundleDiagonal`).

## Main declarations

* `TauCeti.ExternalTensor.diagonalEquiv`: the identification `(Δ*(V ⊠ W))_x ≃ V x ⊗ W x`.
* `TauCeti.ExternalTensor.contMDiff_diagonalEquiv`,
  `TauCeti.ExternalTensor.contMDiff_diagonalEquiv_symm`: it and its inverse are smooth sections of
  the Hom bundles.

## References

* J. M. Lee, *Introduction to Smooth Manifolds* (2nd ed.), Chapter 10 (pullbacks and tensor
  products of vector bundles).
-/

public noncomputable section

open Bundle Set Filter
open scoped Manifold TensorProduct ContDiff Topology

namespace TauCeti.ExternalTensor

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)] [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)]

variable (I V W) in
/-- **The external tensor product restricted to the diagonal.** The fibre at `x` of the pullback
`Δ*(V ⊠ W)` of the external tensor product along the diagonal `Δ : x ↦ (x, x)` is
`(V ⊠ W)_{(x, x)} = V x ⊗ W x`, the fibre at `x` of the tensor product bundle `V ⊗ W`. Both carry
their module topology, so the identity is a continuous linear equivalence. -/
def diagonalEquiv (x : M) :
    ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor ℝ V W)) x ≃L[ℝ]
      V x ⊗[ℝ] W x where
  toLinearEquiv := LinearEquiv.refl ℝ (V x ⊗[ℝ] W x)
  -- The fibre of `Δ*(V ⊠ W)` carries the module topology by definition, and the topology of
  -- `V x ⊗ W x` is the module topology by `IsModuleTopology`.
  continuous_toFun := continuous_id_of_le (eq_moduleTopology ℝ (V x ⊗[ℝ] W x)).ge
  continuous_invFun := continuous_id_of_le (eq_moduleTopology ℝ (V x ⊗[ℝ] W x)).le

omit [∀ x, TopologicalSpace (V x)] [∀ x, TopologicalSpace (W x)] in
variable (I V W) in
/-- The identification of the fibres of `Δ*(V ⊠ W)` and of `V ⊗ W` keeps every vector. -/
theorem diagonalEquiv_apply (x : M)
    (z : ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor ℝ V W)) x) :
    diagonalEquiv I V W x z = z :=
  (rfl)

omit [∀ x, TopologicalSpace (V x)] [∀ x, TopologicalSpace (W x)] in
variable (I V W) in
/-- The inverse identification of the fibres of `V ⊗ W` and of `Δ*(V ⊠ W)` keeps every vector. -/
theorem diagonalEquiv_symm_apply (x : M) (z : V x ⊗[ℝ] W x) :
    (diagonalEquiv I V W x).symm z = z :=
  (rfl)

/-- Near `x₀`, the preferred trivializations of `V ⊗ W` at `x₀` and of `V ⊠ W` at `(x₀, x₀)` give
a vector of `V x ⊗ W x` the same coordinates: both read a pure tensor `v ⊗ w` as `t v ⊗ t' w`. -/
private theorem eventually_snd_trivializationAt_eq (x₀ : M) :
    ∀ᶠ x in 𝓝 x₀, ∀ z : V x ⊗[ℝ] W x,
      (trivializationAt (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x) x₀ ⟨x, z⟩).2 =
        (trivializationAt (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) (x₀, x₀)
          ⟨(x, x), (z : ExternalTensor ℝ V W (x, x))⟩).2 := by
  have hU : (trivializationAt F V x₀).baseSet ∩ (trivializationAt F' W x₀).baseSet ∈ 𝓝 x₀ :=
    inter_mem
      ((trivializationAt F V x₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀))
      ((trivializationAt F' W x₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F' W x₀))
  filter_upwards [hU] with x hx z
  have hxp : (x, x) ∈ (trivializationAt (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W)
      (x₀, x₀)).baseSet := by
    rw [ExternalTensor.trivializationAt_eq, Trivialization.baseSet_externalTensor]
    exact ⟨hx.1, hx.2⟩
  -- Both sides are linear in `z`, so it suffices to compare them on pure tensors.
  have hT := Trivialization.coe_linearMapAt_of_mem (R := ℝ)
    (trivializationAt (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x) x₀) (b := x)
    (by rw [tensorProduct_trivializationAt, Trivialization.baseSet_tensorProduct]; exact hx)
  have hS := Trivialization.coe_linearMapAt_of_mem (R := ℝ)
    (trivializationAt (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) (x₀, x₀)) hxp
  have hL (v : V x) (w : W x) :
      (trivializationAt (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x) x₀ ⟨x, v ⊗ₜ w⟩).2 =
        ProjectiveTensor.mk ((trivializationAt F V x₀ ⟨x, v⟩).2 ⊗ₜ[ℝ]
          (trivializationAt F' W x₀ ⟨x, w⟩).2) := by
    rw [tensorProduct_trivializationAt_apply, TensorProduct.inCoordinates_tmul_of_mem hx.1 hx.2]
  have hR (v : V x) (w : W x) :
      (trivializationAt (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) (x₀, x₀)
          ⟨(x, x), (v ⊗ₜ[ℝ] w : ExternalTensor ℝ V W (x, x))⟩).2 =
        ProjectiveTensor.mk ((trivializationAt F V x₀ ⟨x, v⟩).2 ⊗ₜ[ℝ]
          (trivializationAt F' W x₀ ⟨x, w⟩).2) :=
    ExternalTensor.trivializationAt_apply_mk_tmul hxp v w
  have key := TensorProduct.ext' (R := ℝ)
    (g := (trivializationAt (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x) x₀).linearMapAt ℝ x)
    (h := (trivializationAt (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) (x₀, x₀)).linearMapAt
      ℝ (x, x)) fun v w ↦
    (congrFun hT _).trans ((hL v w).trans ((hR v w).symm.trans (congrFun hS _).symm))
  exact (congrFun hT z).symm.trans ((LinearMap.congr_fun key z).trans (congrFun hS z))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F V I]
  [ContMDiffVectorBundle ∞ F' W I]

/-- **The identification of `Δ*(V ⊠ W)` with `V ⊗ W` is smooth**: the identities
`(Δ*(V ⊠ W))_x = V x ⊗ W x` form a smooth section of the Hom bundle from `Δ*(V ⊠ W)` to `V ⊗ W`.
In the trivializations induced by trivializations `t` of `V` and `t'` of `W`, both bundles read a
pure tensor `v ⊗ w` as `t v ⊗ t' w`, so the identification has identity coordinates. -/
theorem contMDiff_diagonalEquiv :
    ContMDiff I (I.prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ProjectiveTensor ℝ F F')) ∞
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ProjectiveTensor ℝ F F')
        (E := fun x ↦ ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ
          (ExternalTensor ℝ V W)) x →L[ℝ] V x ⊗[ℝ] W x) x
        (diagonalEquiv I V W x).toContinuousLinearMap) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (V := (ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor ℝ V W))
    (W := fun x ↦ V x ⊗[ℝ] W x) _).2 fun σ hσ ↦ ?_
  -- Read in `V ⊠ W`, the section `σ` of `Δ*(V ⊠ W)` is a smooth map along the diagonal.
  have hσ' := ((Pullback.contMDiff_iff (ContinuousMap.ofClass (diagonalWithLp I M))
    (diagonalWithLp I M).contMDiff).1 hσ).2
  refine Bundle.contMDiff_totalSpace_of_eventuallyEq contMDiff_id hσ' fun x₀ ↦ ?_
  filter_upwards [eventually_snd_trivializationAt_eq (F := F) (F' := F') (V := V) (W := W) x₀]
    with x hx
  exact hx (σ x)

/-- The inverse identification of `V ⊗ W` with `Δ*(V ⊠ W)`
(`TauCeti.ExternalTensor.contMDiff_diagonalEquiv`) is a smooth section of the Hom bundle as well. -/
theorem contMDiff_diagonalEquiv_symm :
    ContMDiff I (I.prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ProjectiveTensor ℝ F F')) ∞
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ProjectiveTensor ℝ F F')
        (E := fun x ↦ V x ⊗[ℝ] W x →L[ℝ]
          ((ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor ℝ V W)) x) x
        (diagonalEquiv I V W x).symm.toContinuousLinearMap) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := fun x ↦ V x ⊗[ℝ] W x)
    (W := (ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor ℝ V W)) _).2
    fun σ hσ ↦ ?_
  refine (Pullback.contMDiff_iff (ContinuousMap.ofClass (diagonalWithLp I M))
    (diagonalWithLp I M).contMDiff).2 ⟨contMDiff_id, ?_⟩
  -- Read in `V ⊠ W` along the diagonal, the section `σ` of `V ⊗ W` has the same coordinates.
  refine Bundle.contMDiff_totalSpace_of_eventuallyEq (diagonalWithLp I M).contMDiff hσ
    fun x₀ ↦ ?_
  filter_upwards [eventually_snd_trivializationAt_eq (F := F) (F' := F') (V := V) (W := W) x₀]
    with x hx
  exact (hx (σ x)).symm

end TauCeti.ExternalTensor
