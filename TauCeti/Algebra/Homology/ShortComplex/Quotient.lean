/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.CokernelComp

/-!
# The third isomorphism theorem for short exact sequences

Let `A ⊆ B ⊆ C` be a two-step filtration in an abelian category, given by short exact sequences
`0 ⟶ A ⟶ B ⟶ P ⟶ 0`, `0 ⟶ B ⟶ C ⟶ Q ⟶ 0` and `0 ⟶ A ⟶ C ⟶ G ⟶ 0`. Then the quotients are related by
a short exact sequence `0 ⟶ P ⟶ G ⟶ Q ⟶ 0`, compatible with the projections. The exactness is
`TauCeti.shortExact_of_isColimit_cokernelCofork`, for given maps between colimit cokernel coforks;
here the maps are constructed.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.exists_shortExact_quotients`: the short exact sequence of
  the quotients of a two-step filtration.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex.ShortExact

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {A B C P Q G : 𝒜} {a₁ : A ⟶ B} {b₁ : B ⟶ P}
  {h₁ : a₁ ≫ b₁ = 0} {a₂ : B ⟶ C} {b₂ : C ⟶ Q} {h₂ : a₂ ≫ b₂ = 0} {a₃ : A ⟶ C} {b₃ : C ⟶ G}
  {h₃ : a₃ ≫ b₃ = 0}

/-- For a filtration `A ⊆ B ⊆ C` in an abelian category with quotients `P = B / A`, `Q = C / B` and
`G = C / A`, there is a short exact sequence `0 ⟶ P ⟶ G ⟶ Q ⟶ 0` compatible with the projections. -/
theorem exists_shortExact_quotients (hP : (ShortComplex.mk a₁ b₁ h₁).ShortExact)
    (hQ : (ShortComplex.mk a₂ b₂ h₂).ShortExact) (hG : (ShortComplex.mk a₃ b₃ h₃).ShortExact)
    (h : a₁ ≫ a₂ = a₃) :
    ∃ (π₁ : P ⟶ G) (π₂ : G ⟶ Q) (hπ : π₁ ≫ π₂ = 0), (ShortComplex.mk π₁ π₂ hπ).ShortExact ∧
      a₂ ≫ b₃ = b₁ ≫ π₁ ∧ b₃ ≫ π₂ = b₂ := by
  have := hP.epi_g
  have := hG.epi_g
  obtain ⟨π₁, hπ₁⟩ := hP.exact.desc' (a₂ ≫ b₃) (by simp [reassoc_of% h, h₃])
  obtain ⟨π₂, hπ₂⟩ := hG.exact.desc' b₂ (by simp [← h, h₂])
  exact ⟨π₁, π₂, _, TauCeti.shortExact_of_isColimit_cokernelCofork h hQ.mono_f hP.gIsCokernel
    hG.gIsCokernel hQ.gIsCokernel hπ₁ hπ₂, hπ₁.symm, hπ₂⟩

end CategoryTheory.ShortComplex.ShortExact
