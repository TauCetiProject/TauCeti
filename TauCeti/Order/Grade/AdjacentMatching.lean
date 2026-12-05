/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.InvariantBasisNumber

import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Combinatorics.Hall.SupportMatching

/-!
# Adjacent grade matchings

`LinearMap.exists_embedding_grade_add_one_of_injective` extracts a matching from an injective
order-raising linear map on the free module on one grade, by applying Hall's theorem to the
supports of the images of its basis vectors.
-/

public section

/-- If the restriction of an order-raising operator to grade `i` is injective, then
the elements of grade `i` can be matched to distinct covers of grade `i + 1` with
nonzero coefficients in their respective basis images. This is the injective adjacent-level
case of Stanley, *Algebraic Combinatorics*, Lemma 4.5. -/
theorem LinearMap.exists_embedding_grade_add_one_of_injective
    {R α : Type*} [Semiring R] [StrongRankCondition R] [Preorder α] [GradeOrder ℕ α] {i : ℕ}
    (U : ({x : α // grade ℕ x = i} →₀ R) →ₗ[R] (α →₀ R))
    (hU : Function.Injective U)
    (hcover : ∀ x y, y ∈ (U (Finsupp.single x 1)).support → x.val ⋖ y) :
    ∃ e : {x : α // grade ℕ x = i} ↪ {y : α // grade ℕ y = i + 1},
      ∀ x, x.val ⋖ (e x).val ∧ (e x).val ∈ (U (Finsupp.single x 1)).support := by
  have hli : LinearIndependent R (fun x ↦ U (Finsupp.single x 1)) :=
    (Finsupp.linearIndependent_single_one R _).map_injOn U hU.injOn
  obtain ⟨f, hf, hs⟩ := hli.exists_injective_mem_support
  obtain ⟨e, he⟩ := hf.exists_embedding_grade_add_one_of_covBy (fun x ↦ hcover x _ (hs x))
  exact ⟨e, fun x ↦ by rw [he x]; exact ⟨hcover x _ (hs x), hs x⟩⟩
