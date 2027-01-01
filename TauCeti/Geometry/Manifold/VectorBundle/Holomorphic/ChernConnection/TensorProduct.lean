/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.ChernConnection.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ChernConnection.Bilinear
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.Bilinear

/-!
# The Chern connection of a tensor product

Let `V` and `W` be holomorphic vector bundles with Hermitian metrics over a complex manifold. For
the metric `⟪v ⊗ w, v' ⊗ w'⟫ = ⟪v, v'⟫ ⟪w, w'⟫` on `V ⊗ W`, the Chern connection is the tensor
product of the Chern connections of `V` and `W`,

`∇ (s ⊗ t) = ∇ s ⊗ t + s ⊗ ∇ t`

(`MDifferentiableAt.chernConnection_tmul`), and its curvature is `R ⊗ 1 + 1 ⊗ R`
(`TauCeti.curvatureTensor_chernConnection_tmul`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, (12.1)–(12.4).
-/

public section

open Bundle Module Set
open scoped ContDiff InnerProductSpace Manifold TensorProduct TauCeti.ComplexManifold

namespace TauCeti

-- The real structure of the fibres of the tensor product is that of their real inner products, and
-- not the one induced by the real structures of the factors.
attribute [local instance high] InnerProductSpace.realModule InnerProductSpace.realSMul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, InnerProductSpace ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]
  [∀ x, IsModuleTopology ℂ (V x ⊗[ℂ] W x)] [∀ x, InnerProductSpace ℝ (V x ⊗[ℂ] W x)]
  [∀ x, IsScalarTower ℝ ℂ (V x ⊗[ℂ] W x)]
  [VectorBundle ℝ (ProjectiveTensor ℂ F G) (fun x ↦ V x ⊗[ℂ] W x)]

/-- **The Chern connection of a tensor product.** For sections `s` and `t` of Hermitian holomorphic
vector bundles, real differentiable at `x`, `∇ (s ⊗ t) = ∇ s ⊗ t + s ⊗ ∇ t` at `x`. -/
theorem _root_.MDifferentiableAt.chernConnection_tmul [ContMDiffVectorBundle 1 F V 𝓘(ℂ, E)]
    [ContMDiffVectorBundle 1 G W 𝓘(ℂ, E)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 F V]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 G W] {s : Π x : M, V x} {t : Π x : M, W x} {x : M}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x)
    (ht : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, G)) (T% t) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    chernConnection E (ProjectiveTensor ℂ F G) (fun x ↦ V x ⊗[ℂ] W x)
        (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I)
        (fun y ↦ s y ⊗ₜ[ℂ] t y) x v =
      chernConnection E F V
          (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I) s x v ⊗ₜ[ℂ] t x +
        s x ⊗ₜ[ℂ] chernConnection E G W
          (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I) t x v := by
  refine (isChernConnection_chernConnection _).apply_bilinear
    (isChernConnection_chernConnection _) (isChernConnection_chernConnection _)
    (fun a b ha hb ↦ ha.tmul_section_complex hb) (.of_forall fun y a a' b b' ↦ ?_) ?_
    (fun a b ha hb v ↦ ha.dbarSection_tmul hb v) hs ht v
  · exact TensorProduct.inner_tmul ..
  · rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top ℂ (V x) (W x)]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, b, rfl⟩
    exact ⟨(a, b), rfl⟩

/-- **The curvature of a tensor product.** The curvature of the Chern connection of a tensor product
of Hermitian holomorphic vector bundles with smooth metrics is `R ⊗ 1 + 1 ⊗ R`. -/
@[simp]
theorem curvatureTensor_chernConnection_tmul [FiniteDimensional ℂ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] [ContMDiffVectorBundle ∞ G W 𝓘(ℂ, E)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ G W] (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) (a : V x)
    (b : W x) :
    (chernConnection E (ProjectiveTensor ℂ F G) (fun x ↦ V x ⊗[ℂ] W x)
        (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I)).curvatureTensor
          x u v (a ⊗ₜ[ℂ] b) =
      (chernConnection E F V
          (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I)).curvatureTensor
            x u v a ⊗ₜ[ℂ] b +
        a ⊗ₜ[ℂ] (chernConnection E G W
          (fun _ ↦ real_inner_smul_smul_of_norm_eq_one (𝕜 := ℂ) Complex.norm_I)).curvatureTensor
            x u v b := by
  have h := CovariantDerivative.curvatureTensor_clm_apply₂_of_leibniz_of_contMDiff
    (chernConnection E F V _) (chernConnection E G W _)
    (chernConnection E (ProjectiveTensor ℂ F G) (fun x ↦ V x ⊗[ℂ] W x) _)
    (m := fun x ↦ (TensorProduct.mkL ℂ (V x) (W x)).bilinearRestrictScalars ℝ ℝ)
    (fun _ _ hs ht ↦ by
      simpa only [ContinuousLinearMap.bilinearRestrictScalars_apply,
        ContinuousLinearMap.coe_restrictScalars', TensorProduct.mkL_apply_apply] using
        ContMDiff.tmul_section_complex hs ht)
    (fun _ _ _ hs ht v ↦ by
      simpa only [ContinuousLinearMap.bilinearRestrictScalars_apply,
        ContinuousLinearMap.coe_restrictScalars', TensorProduct.mkL_apply_apply] using
        hs.chernConnection_tmul ht v) x u v a b
  simpa only [ContinuousLinearMap.bilinearRestrictScalars_apply,
    ContinuousLinearMap.coe_restrictScalars', TensorProduct.mkL_apply_apply] using h

end TauCeti
