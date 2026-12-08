/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Axioms
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Joint lower truncation of state-product families

Nested and iterated state-product families have a common cutoff in their two
nonnegative indices. Truncating the inner family leaves finitely many outer cutoffs.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section
noncomputable section

open scoped VertexOperator

private theorem exists_joint_cutoff {X : Type*} [Zero X] (f : ℕ → ℕ → X) {K : ℕ}
    (hK : ∀ j, K ≤ j → ∀ i, f j i = 0)
    (hrow : ∀ j, ∃ P : ℕ, ∀ i, P ≤ i → f j i = 0) :
    ∃ N : ℕ, ∀ j i : ℕ, N ≤ j ∨ N ≤ i → f j i = 0 := by
  classical
  choose P hP using hrow
  refine ⟨max K ((Finset.range K).sup P), ?_⟩
  intro j i hji
  by_cases hj : j < K
  · have hjP : P j ≤ (Finset.range K).sup P :=
      Finset.le_sup (f := P) (Finset.mem_range.mpr hj)
    have hi : P j ≤ i := by
      rcases hji with hj' | hi
      · have := le_max_left K ((Finset.range K).sup P); omega
      · exact le_trans hjP (le_trans (le_max_right _ _) hi)
    exact hP j i hi
  · exact hK j (le_of_not_gt hj) i

namespace TauCeti.FormalVertexAxioms

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (A : FormalVertexAxioms R V)

/-- A finite family of state products has one cutoff for all its normalized coefficients. -/
theorem exists_product_cutoff_finset {ι : Type*} (s : Finset ι) (a b : ι → V) :
    ∃ N : ℕ, ∀ i ∈ s, ∀ n : ℤ, (N : ℤ) ≤ n → ((A.field (a i))[[n]]) (b i) = 0 := by
  classical
  choose N hN using fun i : ι ↦ (A.field (a i)).exists_forall_ncoeff_apply_eq_zero (b i)
  refine ⟨s.sup N, fun i hi n hn ↦ hN i n ?_⟩
  exact le_trans (by exact_mod_cast Finset.le_sup (f := N) hi) hn

/-- A finite state-product family has one cutoff on its nonnegative coefficient indices. -/
theorem exists_product_cutoff_finset_nat {ι : Type*} (s : Finset ι) (a b : ι → V) :
    ∃ N : ℕ, ∀ i ∈ s, ∀ n : ℕ, N ≤ n → ((A.field (a i))[[(n : ℤ)]]) (b i) = 0 := by
  obtain ⟨N, hN⟩ := A.exists_product_cutoff_finset s a b
  exact ⟨N, fun i hi n hn ↦ hN i hi n (by exact_mod_cast hn)⟩

/-- A nested product has a joint cutoff in its two nonnegative state-mode indices. -/
theorem exists_nested_product_cutoff (a b c : V) :
    ∃ N : ℕ, ∀ i j : ℕ, N ≤ i ∨ N ≤ j →
      ((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c) = 0 := by
  classical
  obtain ⟨K, hK⟩ := (A.field b).exists_forall_ncoeff_apply_eq_zero c
  have htail : ∀ j : ℕ, K ≤ j → ∀ i : ℕ,
      ((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c) = 0 := by
    intro j hj i
    simp [hK j (by exact_mod_cast hj)]
  have hrow : ∀ j : ℕ, ∃ P : ℕ, ∀ i : ℕ, P ≤ i →
      ((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c) = 0 := by
    intro j
    obtain ⟨P, hP⟩ :=
      (A.field a).exists_forall_ncoeff_apply_eq_zero (((A.field b)[[(j : ℤ)]]) c)
    exact ⟨P, fun i hi ↦ hP i (by exact_mod_cast hi)⟩
  obtain ⟨N, hN⟩ := exists_joint_cutoff _ htail hrow
  exact ⟨N, fun i j hij ↦ hN j i hij.symm⟩

/-- An iterated product has a joint cutoff in its inner and outer nonnegative indices. -/
theorem exists_iterated_product_cutoff (a b c : V) :
    ∃ N : ℕ, ∀ t p : ℕ, N ≤ t ∨ N ≤ p →
      ((A.field (((A.field a)[[(t : ℤ)]]) b))[[(p : ℤ)]]) c = 0 := by
  classical
  obtain ⟨K, hK⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  apply exists_joint_cutoff (K := K)
  · intro t ht p
    simp [hK t (by exact_mod_cast ht)]
  · intro t
    obtain ⟨P, hP⟩ :=
      (A.field (((A.field a)[[(t : ℤ)]]) b)).exists_forall_ncoeff_apply_eq_zero c
    exact ⟨P, fun p hp ↦ hP p (by exact_mod_cast hp)⟩

end TauCeti.FormalVertexAxioms
