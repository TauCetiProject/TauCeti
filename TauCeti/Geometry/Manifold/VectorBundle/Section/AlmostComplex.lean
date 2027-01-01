/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.DirectSum
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.Transport

/-!
# Almost complex structures on the sections of a direct sum

Let `E₁` and `E₂` be real vector bundles over a manifold. Almost complex structures `J₁` and `J₂` of
the real vector spaces `Γ(E₁)` and `Γ(E₂)` of `C^n` sections, for any `n`, give the almost complex
structure `(s₁, s₂) ↦ (J₁ s₁, J₂ s₂)` of `Γ(E₁ ⊕ E₂)`
(`ContMDiffSection.prodAlmostComplexStructure`). If `J₁` and `J₂` are bundle maps, that is,
differential operators of order zero, then so is their direct sum. For a complex vector bundle,
multiplication by `i` on sections (`TauCeti.AlmostComplexStructure.ofComplexModule`) is an almost
complex structure of order zero.

## Main definitions

* `ContMDiffSection.prodAlmostComplexStructure`: the direct sum of almost complex structures on
  sections.

## Main results

* `ContMDiffSection.prodAlmostComplexStructure_mem_differentialOperators_zero`: it has order zero
  if its summands do.
* `ContMDiffSection.ofComplexModule_mem_differentialOperators_zero`: multiplication by `i` has order
  zero.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {n : ℕ∞ω}
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₁ E₂ : B → Type*} [∀ x, TopologicalSpace (E₁ x)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle ℝ F₁ E₁] [VectorBundle ℝ F₂ E₂]

section Prod

variable (J₁ : AlmostComplexStructure Cₛ^n⟮I; F₁, E₁⟯) (J₂ : AlmostComplexStructure Cₛ^n⟮I; F₂, E₂⟯)

/-- **The direct sum of almost complex structures on sections**: the almost complex structure
`(s₁, s₂) ↦ (J₁ s₁, J₂ s₂)` of the `C^n` sections of `E₁ ⊕ E₂`. -/
def prodAlmostComplexStructure : AlmostComplexStructure Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯ :=
  (J₁.prod J₂).transport (prodLinearEquiv ℝ I F₁ F₂ n E₁ E₂).symm

/-- The underlying linear map of the direct sum is the diagonal block operator. -/
theorem prodAlmostComplexStructure_toLinearMap :
    (prodAlmostComplexStructure J₁ J₂).toLinearMap =
      blockLinearMap J₁.toLinearMap 0 0 J₂.toLinearMap := by
  refine LinearMap.ext fun s ↦ prod_ext (𝕜' := ℝ) ?_ ?_ <;> simp [prodAlmostComplexStructure]

/-- The value of the direct sum of two almost complex structures at a point. -/
@[simp]
theorem prodAlmostComplexStructure_apply_apply (s : Cₛ^n⟮I; F₁ × F₂, E₁ ×ᵇ E₂⟯) (x : B) :
    prodAlmostComplexStructure J₁ J₂ s x =
      (J₁ (fstLinearMap ℝ I F₁ F₂ n E₁ E₂ s) x, J₂ (sndLinearMap ℝ I F₁ F₂ n E₁ E₂ s) x) := by
  refine (congrArg (fun f ↦ f s x) (prodAlmostComplexStructure_toLinearMap J₁ J₂)).trans ?_
  refine (blockLinearMap_apply ..).trans ?_
  simp

/-- The direct sum of almost complex structures of order zero has order zero. -/
theorem prodAlmostComplexStructure_mem_differentialOperators_zero
    (h₁ : J₁.toLinearMap ∈ differentialOperators ℝ C^n⟮I, B; ℝ⟯ _ _ 0)
    (h₂ : J₂.toLinearMap ∈ differentialOperators ℝ C^n⟮I, B; ℝ⟯ _ _ 0) :
    (prodAlmostComplexStructure J₁ J₂).toLinearMap ∈
      differentialOperators ℝ C^n⟮I, B; ℝ⟯ _ _ 0 :=
  prodAlmostComplexStructure_toLinearMap J₁ J₂ ▸
    blockLinearMap_mem_differentialOperators_iff.2 ⟨h₁, zero_mem _, zero_mem _, h₂⟩

end Prod

/-- **Multiplication by `i` on the `C^n` sections of a complex vector bundle has order zero.** -/
theorem ofComplexModule_mem_differentialOperators_zero [NormedSpace ℂ F₁] [IsScalarTower ℝ ℂ F₁]
    [∀ x, Module ℂ (E₁ x)] [∀ x, IsScalarTower ℝ ℂ (E₁ x)] [VectorBundle ℂ F₁ E₁] :
    (AlmostComplexStructure.ofComplexModule Cₛ^n⟮I; F₁, E₁⟯).toLinearMap ∈
      differentialOperators ℝ C^n⟮I, B; ℝ⟯ _ _ 0 :=
  mem_differentialOperators_zero_iff.2 fun f s ↦ by
    ext x
    simp [smul_comm Complex.I (f x)]

end ContMDiffSection
