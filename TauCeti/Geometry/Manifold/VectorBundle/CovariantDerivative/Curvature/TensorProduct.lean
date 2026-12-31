/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.TensorProduct
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature of the induced tensor product connection

Connections `∇¹` on `E₁` and `∇²` on `E₂` induce the connection `∇` on `E₁ ⊗ E₂` with
`∇(s ⊗ t) = ∇¹s ⊗ t + s ⊗ ∇²t` (`CovariantDerivative.tensorProduct`). Its curvature is the
derivation extension of the two curvatures,

`R(X, Y) (s ⊗ t) = R¹(X, Y) s ⊗ t + s ⊗ R²(X, Y) t`,

that is, `R(u, v) = R¹(u, v) ⊗ 1 + 1 ⊗ R²(u, v)` on each fibre. In the computation of
`∇_X ∇_Y (s ⊗ t) - ∇_Y ∇_X (s ⊗ t)` the mixed terms `∇¹_X s ⊗ ∇²_Y t` and `∇¹_Y s ⊗ ∇²_X t`
cancel, and what is left is the curvature of each factor tensored with the other section.

In particular the tensor product of two flat connections is flat, and tensoring with a flat
bundle, such as a trivial bundle with its trivial connection, does not change the curvature
action. The curvature of the dual bundle `Hom(V, ℝ)` is the case of the trivial target bundle in
`CovariantDerivative.curvatureTensor_hom_apply`, `(R*(u, v) B) w = -B (R(u, v) w)`, since the
trivial connection is flat (`CovariantDerivative.curvatureTensor_trivial`).

## Main results

* `CovariantDerivative.curvatureOperator_tensorProduct_tmul`: the identity on smooth sections and
  vector fields.
* `CovariantDerivative.curvatureTensor_tensorProduct_tmul`: the same identity for the pointwise
  curvature tensor, on arbitrary fibre vectors.
* `CovariantDerivative.curvatureTensor_tensorProduct`: the pointwise curvature of `E₁ ⊗ E₂` is
  `R¹(u, v) ⊗ 1 + 1 ⊗ R²(u, v)`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, GTM 176, Springer, 2018,
  Chapters 4 and 7 (induced connections on tensor bundles and their curvature).
* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*,
  Springer, 1993, §11 (curvature of induced connections).
-/

public noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold TensorProduct

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {E₁ : M → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle ℝ F₁ E₁] [ContMDiffVectorBundle ∞ F₁ E₁ I]
  [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul ℝ (E₁ x)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {E₂ : M → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℝ (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle ℝ F₂ E₂] [ContMDiffVectorBundle ∞ F₂ E₂ I]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul ℝ (E₂ x)]
  [∀ x, TopologicalSpace (E₁ x ⊗[ℝ] E₂ x)] [∀ x, IsModuleTopology ℝ (E₁ x ⊗[ℝ] E₂ x)]
  (cov₁ : CovariantDerivative I F₁ E₁) (cov₂ : CovariantDerivative I F₂ E₂)
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
  {s : Π x : M, E₁ x} {t : Π x : M, E₂ x} {X Y : Π x : M, TangentSpace I x}

attribute [local instance] isTopologicalAddGroup_tensorProduct

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Two successive induced derivatives of a pure tensor of smooth sections, along smooth vector
fields: `∇_X ∇_Y (s ⊗ t)` expands by the Leibniz rule into four terms. -/
private theorem tensorProduct_tensorProduct_tmul_apply (hs : CMDiff ∞ (T% s))
    (ht : CMDiff ∞ (T% t)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    cov₁.tensorProduct cov₂
        (fun y ↦ cov₁.tensorProduct cov₂ (fun z ↦ s z ⊗ₜ[ℝ] t z) y (Y y)) x (X x) =
      cov₁ (fun y ↦ cov₁ s y (Y y)) x (X x) ⊗ₜ[ℝ] t x +
        cov₁ s x (Y x) ⊗ₜ[ℝ] cov₂ t x (X x) +
        (cov₁ s x (X x) ⊗ₜ[ℝ] cov₂ t x (Y x) +
          s x ⊗ₜ[ℝ] cov₂ (fun y ↦ cov₂ t y (Y y)) x (X x)) := by
  have hYs := cov₁.contMDiff_apply hY hs
  have hYt := cov₂.contMDiff_apply hY ht
  -- The inner derivative, as a section, is the sum of two pure tensors.
  have hinner : (fun y ↦ cov₁.tensorProduct cov₂ (fun z ↦ s z ⊗ₜ[ℝ] t z) y (Y y)) =
      (fun y ↦ cov₁ s y (Y y) ⊗ₜ[ℝ] t y) + fun y ↦ s y ⊗ₜ[ℝ] cov₂ t y (Y y) := by
    funext y
    exact tensorProduct_tmul_apply cov₁ cov₂ (hs.mdifferentiableAt (by simp))
      (ht.mdifferentiableAt (by simp)) (Y y)
  rw [hinner, (cov₁.tensorProduct cov₂).isCovariantDerivativeOnUniv.add
      ((hYs.tmul_section ht).mdifferentiableAt (by simp))
      ((hs.tmul_section hYt).mdifferentiableAt (by simp)), add_apply,
    tensorProduct_tmul_apply cov₁ cov₂ (hYs.mdifferentiableAt (by simp))
      (ht.mdifferentiableAt (by simp)),
    tensorProduct_tmul_apply cov₁ cov₂ (hs.mdifferentiableAt (by simp))
      (hYt.mdifferentiableAt (by simp))]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Curvature of the induced tensor product connection**, on smooth sections and vector fields:
`R(X, Y) (s ⊗ t) = R¹(X, Y) s ⊗ t + s ⊗ R²(X, Y) t`. -/
theorem curvatureOperator_tensorProduct_tmul (hs : CMDiff ∞ (T% s)) (ht : CMDiff ∞ (T% t))
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    (cov₁.tensorProduct cov₂).curvatureOperator X Y (fun y ↦ s y ⊗ₜ[ℝ] t y) x =
      cov₁.curvatureOperator X Y s x ⊗ₜ[ℝ] t x + s x ⊗ₜ[ℝ] cov₂.curvatureOperator X Y t x := by
  rw [curvatureOperator_apply, tensorProduct_tensorProduct_tmul_apply cov₁ cov₂ hs ht hY,
    tensorProduct_tensorProduct_tmul_apply cov₁ cov₂ hs ht hX,
    tensorProduct_tmul_apply cov₁ cov₂ (hs.mdifferentiableAt (by simp))
      (ht.mdifferentiableAt (by simp)),
    curvatureOperator_apply, curvatureOperator_apply, TensorProduct.sub_tmul,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sub]
  abel

/-- **Curvature of the induced tensor product connection**, pointwise:
`R(u, v) (a ⊗ b) = R¹(u, v) a ⊗ b + a ⊗ R²(u, v) b` for arbitrary tangent and fibre vectors. -/
@[simp]
theorem curvatureTensor_tensorProduct_tmul (x : M) (u v : TangentSpace I x) (a : E₁ x)
    (b : E₂ x) :
    (cov₁.tensorProduct cov₂).curvatureTensor x u v (a ⊗ₜ[ℝ] b) =
      cov₁.curvatureTensor x u v a ⊗ₜ[ℝ] b + a ⊗ₜ[ℝ] cov₂.curvatureTensor x u v b := by
  -- Instance search does not find the norm of the iterated Hom space without this shortcut.
  let _ : NormedAddCommGroup (F₂ →L[ℝ] TauCeti.ProjectiveTensor ℝ F₁ F₂) := inferInstance
  -- The tensor product is a smooth bilinear map for which the connections have the product rule.
  simpa only [TauCeti.bundleTmul_apply] using
    cov₁.curvatureTensor_clm_apply₂_of_leibniz cov₂ (cov₁.tensorProduct cov₂)
      (m := TauCeti.bundleTmul F₁ F₂) isOpen_univ (Set.mem_univ x)
      (TauCeti.contMDiff_bundleTmul (F₁ := F₁) (F₂ := F₂)).contMDiffOn (fun y _ s t hs ht v ↦ by
        simpa only [TauCeti.bundleTmul_apply] using tensorProduct_tmul_apply cov₁ cov₂ hs ht v)
      u v a b

/-- The pointwise curvature of the induced connection on `E₁ ⊗ E₂` is the derivation extension of
the two curvatures: `R(u, v) = R¹(u, v) ⊗ 1 + 1 ⊗ R²(u, v)`. -/
theorem curvatureTensor_tensorProduct (x : M) (u v : TangentSpace I x) :
    (cov₁.tensorProduct cov₂).curvatureTensor x u v =
      (cov₁.curvatureTensor x u v).rTensor (E₂ x) + (cov₂.curvatureTensor x u v).lTensor (E₁ x) :=
  TensorProduct.ext' fun a b ↦ by simp

end CovariantDerivative
