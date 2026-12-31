/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Analysis.InnerProductSpace.RealModule
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.Normed.Module.TensorProduct.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# The Hermitian metric of a tensor product of bundles

Let `V` and `W` be complex vector bundles over a real manifold with Hermitian metrics. The fibres of
the tensor product `x ↦ V x ⊗[ℂ] W x` carry the inner product
`⟪v ⊗ w, v' ⊗ w'⟫ = ⟪v, v'⟫ ⟪w, w'⟫` of Mathlib (`TensorProduct.inner_tmul`). If the metrics of `V`
and `W` are `C^n`, then so is this one
(`TauCeti.isContMDiffRiemannianBundle_tensorProduct_complex`).

As for every Hermitian bundle here, the condition is on the real part of the metric. The real inner
products on the fibres of the tensor product are arbitrary ones with the norm of the complex inner
product, hence equal to its real part (`TauCeti.inner_real_eq_re_inner`).
-/

public section

open Bundle Module Set
open scoped ContDiff InnerProductSpace Manifold TensorProduct

namespace TauCeti

-- The real structure of the fibres of the tensor product is that of their real inner products, and
-- not the one induced by the real structures of the factors.
attribute [local instance high] InnerProductSpace.realModule InnerProductSpace.realSMul

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle n F V I] [IsContMDiffRiemannianBundle I n F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, InnerProductSpace ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]
  [ContMDiffVectorBundle n G W I] [IsContMDiffRiemannianBundle I n G W]
  [∀ x, IsModuleTopology ℂ (V x ⊗[ℂ] W x)] [∀ x, InnerProductSpace ℝ (V x ⊗[ℂ] W x)]
  [VectorBundle ℝ (ProjectiveTensor ℂ F G) (fun x ↦ V x ⊗[ℂ] W x)]

/-- **The Hermitian metric of a tensor product is `C^n`.** If the Hermitian metrics of the complex
bundles `V` and `W` over a real manifold are `C^n`, so is the metric
`⟪v ⊗ w, v' ⊗ w'⟫ = ⟪v, v'⟫ ⟪w, w'⟫` of `V ⊗ W`. -/
instance isContMDiffRiemannianBundle_tensorProduct_complex :
    IsContMDiffRiemannianBundle I n (ProjectiveTensor ℂ F G) (fun x ↦ V x ⊗[ℂ] W x) := by
  have : ContMDiffVectorBundle n (ProjectiveTensor ℂ F G) (fun x ↦ V x ⊗[ℂ] W x) I :=
    ContMDiffVectorBundle.tensorProduct_restrictScalars
  let b := finBasis ℂ F
  let c := finBasis ℂ G
  -- The real basis `(bₖ ⊗ cₗ, i • (bₖ ⊗ cₗ))` of the model fibre.
  refine isContMDiffRiemannianBundle_of_contMDiffOn_inner_localFrame
    (Complex.basisOneI.smulTower (ProjectiveTensor.basis b c)) fun p k l ↦ ?_
  set t := trivializationAt F V p
  set t' := trivializationAt G W p
  have hbase : (trivializationAt (ProjectiveTensor ℂ F G) (fun x ↦ V x ⊗[ℂ] W x) p).baseSet =
      t.baseSet ∩ t'.baseSet := tensorProduct_trivializationAt_baseSet p
  -- On the base set the frame vectors are `t⁻¹ (a • bₖ) ⊗ t'⁻¹ cₗ` with `a ∈ {1, i}`.
  have hframe (k : Fin 2 × (Fin (finrank ℂ F) × Fin (finrank ℂ G))) {q : M}
      (hq : q ∈ t.baseSet ∩ t'.baseSet) :
      (trivializationAt (ProjectiveTensor ℂ F G) (fun x ↦ V x ⊗[ℂ] W x) p).localFrame
          (Complex.basisOneI.smulTower (ProjectiveTensor.basis b c)) k q =
        t.symm q (Complex.basisOneI k.1 • b k.2.1) ⊗ₜ[ℂ] t'.symm q (c k.2.2) := by
    rw [← Manifold.symmL_basis_eq_localFrame, Trivialization.symmL_apply _ (hbase ▸ hq)]
    simp only [Basis.smulTower_apply, ProjectiveTensor.basis_apply, ← ProjectiveTensor.mk_smul,
      TensorProduct.smul_tmul']
    exact tensorProduct_trivializationAt_symm_apply_tmul hq.1 hq.2 _ _
  have h₁ := (Manifold.contMDiffOn_symm_baseSet (I := I) (e := t) (n := n)
    (Complex.basisOneI k.1 • b k.2.1)).extendRCLike_innerₗ_bundle
    (Manifold.contMDiffOn_symm_baseSet (e := t) (Complex.basisOneI l.1 • b l.2.1))
  have h₂ := (Manifold.contMDiffOn_symm_baseSet (I := I) (e := t') (n := n)
    (c k.2.2)).extendRCLike_innerₗ_bundle (Manifold.contMDiffOn_symm_baseSet (e := t') (c l.2.2))
  rw [hbase]
  refine (Complex.reCLM.contMDiff.comp_contMDiffOn
    ((contDiff_mul (𝕜 := ℝ)).contMDiff.comp_contMDiffOn ((h₁.mono inter_subset_left).prodMk_space
      (h₂.mono inter_subset_right)))).congr fun q hq ↦ ?_
  rw [hframe k hq, hframe l hq, inner_real_eq_re_inner ℂ, TensorProduct.inner_tmul]
  simp only [Function.comp_apply, extendRCLike_innerₗ_eq_inner, Complex.reCLM_apply,
    RCLike.re_eq_complex_re]

end TauCeti
