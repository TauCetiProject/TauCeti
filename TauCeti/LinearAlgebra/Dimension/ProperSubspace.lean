/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Proper nonzero subspaces

A vector space of dimension at least two has a proper nonzero subspace
(`Submodule.exists_ne_bot_and_ne_top_of_two_le_finrank`), and in a vector space of dimension two
the proper nonzero subspaces are exactly the lines
(`Submodule.ne_bot_and_ne_top_iff_finrank_eq_one_of_finrank_eq_two`). A finite set with fewer
elements than the rank of a module spans a proper submodule
(`Submodule.exists_notMem_span_finset_of_card_lt_rank`); in particular, in rank greater than one
some vector lies outside any singleton span
(`Submodule.exists_notMem_span_singleton_of_one_lt_rank`); the rank may be an infinite cardinal.
-/

public section

open Module (finrank)

namespace Submodule

/-- A finite set with fewer elements than the rank of a module does not span it: some vector lies
outside its span. The rank may be an infinite cardinal. -/
theorem exists_notMem_span_finset_of_card_lt_rank {R M : Type*} [Semiring R]
    [StrongRankCondition R] [AddCommMonoid M] [Module R M] {s : Finset M}
    (h : (s.card : Cardinal) < Module.rank R M) : ∃ y, y ∉ span R (s : Set M) := by
  by_contra! hs
  rw [← rank_top R M, ← eq_top_iff'.mpr hs] at h
  exact (rank_span_finset_le s).not_gt h

/-- In a module of rank greater than one, no single vector spans the whole module: some vector
lies outside the span of `x`. The rank may be an infinite cardinal. -/
theorem exists_notMem_span_singleton_of_one_lt_rank {R M : Type*} [Semiring R]
    [StrongRankCondition R] [AddCommMonoid M] [Module R M]
    (h : 1 < Module.rank R M) (x : M) : ∃ y, y ∉ R ∙ x := by
  simpa using exists_notMem_span_finset_of_card_lt_rank (s := {x}) (by simpa using h)

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A vector space of dimension at least two has a proper nonzero subspace, for instance a
line. -/
theorem exists_ne_bot_and_ne_top_of_two_le_finrank (hV : 2 ≤ finrank K V) :
    ∃ W : Submodule K V, W ≠ ⊥ ∧ W ≠ ⊤ := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨K ∙ v, by simpa using hv, fun h ↦ ?_⟩
  have h₁ := finrank_span_singleton (K := K) hv
  rw [h, finrank_top] at h₁
  omega

/-- In a vector space of dimension two, the proper nonzero subspaces are the lines. -/
theorem ne_bot_and_ne_top_iff_finrank_eq_one_of_finrank_eq_two (W : Submodule K V)
    (hV : finrank K V = 2) : W ≠ ⊥ ∧ W ≠ ⊤ ↔ finrank K W = 1 := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have hle := Submodule.finrank_le W
  refine ⟨fun ⟨h₀, h₂⟩ ↦ ?_, fun h ↦ ⟨fun h₀ ↦ ?_, fun h₂ ↦ ?_⟩⟩
  · have h₀' : finrank K W ≠ 0 := Submodule.finrank_eq_zero.not.2 h₀
    have h₂' : finrank K W ≠ 2 := fun h ↦ h₂ (Submodule.eq_top_of_finrank_eq (h.trans hV.symm))
    omega
  · rw [h₀, finrank_bot] at h
    omega
  · rw [h₂, finrank_top] at h
    omega

end Submodule
