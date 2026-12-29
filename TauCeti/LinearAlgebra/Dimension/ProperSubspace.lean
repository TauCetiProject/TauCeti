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
(`Submodule.ne_bot_and_ne_top_iff_finrank_eq_one_of_finrank_eq_two`). Over a semiring with the
strong rank condition, a finite set with fewer elements than the rank of a module spans a proper
submodule (`Submodule.exists_notMem_span_finset_of_card_lt_rank`); the rank may be an infinite
cardinal. In particular, in a module of rank at least three over a semiring with the strong rank
condition, no two vectors span the whole module
(`Submodule.exists_notMem_span_pair_of_three_le_rank`), and over a ring with the strong rank
condition, no three translates of a cyclic submodule cover the module
(`Submodule.exists_notMem_span_singleton_and_add_of_three_le_rank`).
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

/-- In a module of rank at least three over a semiring with the strong rank condition, no two
vectors span the whole module. The rank may be an infinite cardinal. -/
theorem exists_notMem_span_pair_of_three_le_rank {R M : Type*} [Semiring R]
    [StrongRankCondition R] [AddCommMonoid M] [Module R M]
    (hM : 3 ≤ Module.rank R M) (x y : M) : ∃ z, z ∉ span R {x, y} := by
  classical
  have hlt : (({x, y} : Finset M).card : Cardinal) < Module.rank R M :=
    (Nat.cast_lt.mpr (Nat.lt_succ_of_le (Finset.card_le_two (a := x) (b := y)))).trans_le
      (by simpa using hM)
  simpa using exists_notMem_span_finset_of_card_lt_rank (R := R) hlt

/-- In a module of rank at least three over a ring with the strong rank condition, three translates
of a cyclic submodule `R ∙ v` do not cover the module: for any `a` and `b`, some `z` satisfies
`z ∉ R ∙ v`, `a + z ∉ R ∙ v`, and `b + z ∉ R ∙ v`. The rank may be an infinite cardinal. -/
theorem exists_notMem_span_singleton_and_add_of_three_le_rank {R M : Type*} [Ring R]
    [StrongRankCondition R] [AddCommGroup M] [Module R M]
    (hM : 3 ≤ Module.rank R M) (v a b : M) :
    ∃ z, z ∉ R ∙ v ∧ a + z ∉ R ∙ v ∧ b + z ∉ R ∙ v := by
  -- a vector `u` outside the plane of `v` and `a` avoids the first two translates
  obtain ⟨u, hu⟩ := exists_notMem_span_pair_of_three_le_rank hM v a
  have hu₁ : u ∉ R ∙ v := fun h ↦ hu (span_mono (by simp) h)
  have hu₂ : a + u ∉ R ∙ v := fun h ↦ hu (by
    simpa using sub_mem (span_mono (by simp) h) (subset_span (by simp) : a ∈ span R {v, a}))
  by_cases hub : b + u ∈ R ∙ v
  swap
  · exact ⟨u, hu₁, hu₂, hub⟩
  -- a vector `u'` outside the plane of `v` and `u` avoids the first and third translates
  obtain ⟨u', hu'⟩ := exists_notMem_span_pair_of_three_le_rank hM v u
  have hu'₁ : u' ∉ R ∙ v := fun h ↦ hu' (span_mono (by simp) h)
  have hu'₃ : b + u' ∉ R ∙ v := fun h ↦ hu' (by
    simpa [add_sub_add_left_eq_sub] using add_mem (span_mono (by simp) (sub_mem h hub))
      (subset_span (by simp) : u ∈ span R {v, u}))
  by_cases hu'a : a + u' ∈ R ∙ v
  swap
  · exact ⟨u', hu'₁, hu'a, hu'₃⟩
  -- otherwise `u + u'` avoids all three
  refine ⟨u + u', fun h ↦ hu' ?_, fun h ↦ hu₁ ?_, fun h ↦ hu'₁ ?_⟩
  · simpa using sub_mem (span_mono (by simp) h) (subset_span (by simp) : u ∈ span R {v, u})
  · simpa [add_assoc] using sub_mem h hu'a
  · simpa [add_left_comm] using sub_mem h hub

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
