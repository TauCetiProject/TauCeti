/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The second covariant derivative of a direct sum of connections

Let `V₁` and `V₂` be vector bundles over a manifold `M` with smooth connections `∇¹` and `∇²`, and
let `∇¹ ⊕ ∇²` be the direct-sum connection on `V₁ ⊕ V₂ = V₁ ×ᵇ V₂` (`CovariantDerivative.prod`).
For any connection on the tangent bundle, the second covariant derivative of a smooth section
`σ = (σ₁, σ₂)` of `V₁ ⊕ V₂` is taken componentwise, `∇²σ(u, v) = (∇²σ₁(u, v), ∇²σ₂(u, v))`
(`CovariantDerivative.secondCovariantDerivative_prod_apply`).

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

/-- **The second covariant derivative of a direct sum** is taken componentwise: for a smooth
section `σ` of `V₁ ⊕ V₂`, `∇²σ(u, v) = (∇²σ₁(u, v), ∇²σ₂(u, v))`. -/
theorem secondCovariantDerivative_prod_apply
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, F₁ × F₂)) ∞
      (fun y ↦ TotalSpace.mk' (F₁ × F₂) (E := V₁ ×ᵇ V₂) y (σ y)))
    (x : M) (u v : TangentSpace I x) :
    (cov₁.prod cov₂).secondCovariantDerivative covT σ x u v =
      (cov₁.secondCovariantDerivative covT (fun y ↦ (σ y).1) x u v,
        cov₂.secondCovariantDerivative covT (fun y ↦ (σ y).2) x u v) := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hσ' := fun y ↦ Bundle.contMDiffAt_section_prod_iff.1 (hσ y)
  rw [secondCovariantDerivative_apply _ covT hσ x hY,
    secondCovariantDerivative_apply cov₁ covT (fun y ↦ (hσ' y).1) x hY,
    secondCovariantDerivative_apply cov₂ covT (fun y ↦ (hσ' y).2) x hY]
  simp only [prod_apply, Prod.mk_sub_mk]

end CovariantDerivative
