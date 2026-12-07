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

/-- A nested product has a joint cutoff in its two nonnegative state-mode indices. -/
theorem exists_nested_product_cutoff (a b c : V) :
    ∃ N : ℕ, ∀ i j : ℕ, N ≤ i ∨ N ≤ j →
      ((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c) = 0 := by
  classical
  obtain ⟨K, hK⟩ := (A.field b).exists_forall_ncoeff_apply_eq_zero c
  choose P hP using fun j : ℕ ↦
    (A.field a).exists_forall_ncoeff_apply_eq_zero (((A.field b)[[(j : ℤ)]]) c)
  refine ⟨max K ((Finset.range K).sup P), ?_⟩
  intro i j hij
  by_cases hj : j < K
  · have hjP : P j ≤ (Finset.range K).sup P :=
      Finset.le_sup (f := P) (Finset.mem_range.mpr hj)
    have hi : P j ≤ i := by
      rcases hij with hi | hj'
      · exact le_trans hjP (le_trans (le_max_right _ _) hi)
      · have := le_max_left K ((Finset.range K).sup P); omega
    exact hP j i (by exact_mod_cast hi)
  · simp [hK j (by exact_mod_cast le_of_not_gt hj)]

/-- An iterated product has a joint cutoff in its inner and outer nonnegative indices. -/
theorem exists_iterated_product_cutoff (a b c : V) :
    ∃ N : ℕ, ∀ t p : ℕ, N ≤ t ∨ N ≤ p →
      ((A.field (((A.field a)[[(t : ℤ)]]) b))[[(p : ℤ)]]) c = 0 := by
  classical
  obtain ⟨K, hK⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  choose P hP using fun t : ℕ ↦
    (A.field (((A.field a)[[(t : ℤ)]]) b)).exists_forall_ncoeff_apply_eq_zero c
  refine ⟨max K ((Finset.range K).sup P), ?_⟩
  intro t p htp
  by_cases ht : t < K
  · have htP : P t ≤ (Finset.range K).sup P :=
      Finset.le_sup (f := P) (Finset.mem_range.mpr ht)
    have hp : P t ≤ p := by
      rcases htp with ht' | hp
      · have := le_max_left K ((Finset.range K).sup P); omega
      · exact le_trans htP (le_trans (le_max_right _ _) hp)
    exact hP t p (by exact_mod_cast hp)
  · simp [hK t (by exact_mod_cast le_of_not_gt ht)]

end TauCeti.FormalVertexAxioms
