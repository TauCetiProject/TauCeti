/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative.Prod

/-!
# The rough Laplacian of a direct sum of connections

Let `V₁` and `V₂` be vector bundles over a Riemannian manifold `M` with smooth connections `∇¹` and
`∇²`, and let `∇¹ ⊕ ∇²` be the direct-sum connection on `V₁ ⊕ V₂ = V₁ ×ᵇ V₂`
(`CovariantDerivative.prod`). The second covariant derivative of a smooth section of `V₁ ⊕ V₂` is
taken componentwise (`CovariantDerivative.secondCovariantDerivative_prod_apply`), hence so is the
rough Laplacian, `∇*∇ σ = (∇*∇ σ₁, ∇*∇ σ₂)` (`CovariantDerivative.roughLaplacian_prod_apply`).

For the spinor bundle `W = W⁺ ⊕ W⁻` of a four-manifold this reads a Weitzenböck formula for the
Dirac operator on `W` as a formula on each half-spinor bundle.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §5 and §8 (graded Dirac bundles and the connection Laplacian).
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [IsManifold I ∞ M]
  (cov₁ : _root_.CovariantDerivative I F₁ V₁) (cov₂ : _root_.CovariantDerivative I F₂ V₂)
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]

variable [FiniteDimensional ℝ E] [T2Space M]
  [ContMDiffVectorBundle ∞ F₁ V₁ I] [ContMDiffVectorBundle ∞ F₂ V₂ I]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  {σ : Π y : M, V₁ y × V₂ y}

/-- **The rough Laplacian of a direct sum** is the direct sum of the rough Laplacians: for a
smooth section `σ` of `V₁ ⊕ V₂`, `∇*∇ σ = (∇*∇ σ₁, ∇*∇ σ₂)`. -/
theorem roughLaplacian_prod_apply [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, F₁ × F₂)) ∞
      (fun y ↦ TotalSpace.mk' (F₁ × F₂) (E := V₁ ×ᵇ V₂) y (σ y)))
    (x : M) :
    (cov₁.prod cov₂).roughLaplacian covT σ x =
      (cov₁.roughLaplacian covT (fun y ↦ (σ y).1) x,
        cov₂.roughLaplacian covT (fun y ↦ (σ y).2) x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [roughLaplacian_eq_sum _ covT σ x b, roughLaplacian_eq_sum cov₁ covT _ x b,
    roughLaplacian_eq_sum cov₂ covT _ x b]
  simp only [secondCovariantDerivative_prod_apply cov₁ cov₂ covT hσ]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

end CovariantDerivative
