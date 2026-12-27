/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# The third isomorphism theorem for short exact sequences

Let `A ⊆ B ⊆ C` be a two-step filtration in an abelian category, given by short exact sequences
`0 ⟶ A ⟶ B ⟶ P ⟶ 0`, `0 ⟶ B ⟶ C ⟶ Q ⟶ 0` and `0 ⟶ A ⟶ C ⟶ G ⟶ 0`. Then the quotients are related by
a short exact sequence `0 ⟶ P ⟶ G ⟶ Q ⟶ 0`, compatible with the projections. For
the chosen cokernels this is `TauCeti.cokernelCompSequence_shortExact`.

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
  subst h
  have := hQ.mono_f
  -- The three quotients are the cokernels in `TauCeti.cokernelCompSequence a₁ a₂`.
  let eP := (cokernelIsCokernel a₁).coconePointUniqueUpToIso hP.gIsCokernel
  let eQ := (cokernelIsCokernel a₂).coconePointUniqueUpToIso hQ.gIsCokernel
  let eG := (cokernelIsCokernel (a₁ ≫ a₂)).coconePointUniqueUpToIso hG.gIsCokernel
  have heP : cokernel.π a₁ ≫ eP.hom = b₁ :=
    (cokernelIsCokernel a₁).comp_coconePointUniqueUpToIso_hom hP.gIsCokernel .one
  have heQ : cokernel.π a₂ ≫ eQ.hom = b₂ :=
    (cokernelIsCokernel a₂).comp_coconePointUniqueUpToIso_hom hQ.gIsCokernel .one
  have heG : cokernel.π (a₁ ≫ a₂) ≫ eG.hom = b₃ :=
    (cokernelIsCokernel (a₁ ≫ a₂)).comp_coconePointUniqueUpToIso_hom hG.gIsCokernel .one
  let S := TauCeti.cokernelCompSequence a₁ a₂
  have hπ : (eP.inv ≫ S.f ≫ eG.hom) ≫ eG.inv ≫ S.g ≫ eQ.hom = 0 := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, S.zero_assoc, zero_comp, comp_zero]
  refine ⟨eP.inv ≫ S.f ≫ eG.hom, eG.inv ≫ S.g ≫ eQ.hom, hπ,
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk eP eG eQ (by simp [S]) (by simp [S]))
      (TauCeti.cokernelCompSequence_shortExact a₁ a₂), ?_, ?_⟩
  · simp [S, ← heP, ← heG]
  · simp [S, ← heQ, ← heG]

end CategoryTheory.ShortComplex.ShortExact
