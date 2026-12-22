/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

/-!
# Kernel pairs and the diagonal

A kernel pair `p₁, p₂ : R ⇉ X` of `f : X ⟶ Y` is the base change of the absolute diagonal
`Y ⟶ Y × Y` along `f × f : X × X ⟶ Y × Y`
(`CategoryTheory.IsKernelPair.isPullback_diag`). The product `X × X` is any product cone, so that
the statement applies to the image of a product under a functor preserving it.
-/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C]

/-- **A kernel pair is a base change of the diagonal.** Let `p₁, p₂ : R ⇉ X` be a kernel pair of
`f : X ⟶ Y`, and let `P` be a product `X × X` with projections `q₁` and `q₂`. Then
`(p₁, p₂) : R ⟶ P` is the base change of the diagonal of `Y` along `f × f : P ⟶ Y × Y`. -/
theorem IsKernelPair.isPullback_diag {R X Y P : C} [HasBinaryProduct Y Y] {f : X ⟶ Y}
    {p₁ p₂ : R ⟶ X} (hk : IsKernelPair f p₁ p₂) {q₁ q₂ : P ⟶ X}
    (hP : IsLimit (BinaryFan.mk q₁ q₂)) {j : R ⟶ P} (h₁ : j ≫ q₁ = p₁) (h₂ : j ≫ q₂ = p₂) :
    IsPullback (p₁ ≫ f) j (diag Y) (prod.lift (q₁ ≫ f) (q₂ ≫ f)) := by
  refine .of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
    (fun c ↦ hk.lift (c.snd ≫ q₁) (c.snd ≫ q₂) ?_) (fun c ↦ ?_) (fun c ↦ ?_) fun c m _ hm ↦ ?_)
  · ext
    · simp [reassoc_of% h₁]
    · simp [reassoc_of% h₂, hk.w]
  · have h := c.condition
    exact ((by simpa using (congrArg (· ≫ prod.fst) h).symm : (c.snd ≫ q₁) ≫ f = c.fst)).trans
      (by simpa using congrArg (· ≫ prod.snd) h)
  · simpa using (congrArg (· ≫ prod.fst) c.condition).symm
  · refine BinaryFan.IsLimit.hom_ext hP ?_ ?_
    · simp [h₁]
    · simp [h₂]
  · refine hk.hom_ext ?_ ?_
    · simp [← hm, h₁]
    · simp [← hm, h₂]

end CategoryTheory
