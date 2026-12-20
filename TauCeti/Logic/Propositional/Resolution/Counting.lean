/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Logic.Propositional.Resolution.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.Logic.Propositional.Resolution.Completeness

/-!
# Counting clauses in resolution derivations

There are two literals for each variable. A clause of width at most `w` on `n` variables is
a subset of these `2 * n` literals of size at most `w`. This counts the empty clause and
tautologies as well, since either can occur in a derivation.

For width two, resolution preserves the width bound. Thus the count bounds the entire
resolution closure (`encard_derivable_le`), and the formula containing all such clauses
attains it (`exists_cnf_encard_derivable_eq`). In particular, an unsatisfiable formula of
width at most two has a refutation of quadratic length without repeated clauses.
-/

public section

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V]

/-- The number of clauses using only variables from `s` and at most `w` literals. -/
theorem Clause.encard_setOf_vars_subset_card_le (s : Finset V) (w : ℕ) :
    {C : Clause V | C.vars ⊆ s ∧ C.card ≤ w}.encard =
      ((∑ i ∈ Finset.range (w + 1), (2 * s.card).choose i : ℕ) : ℕ∞) := by
  let literals := s ×ˢ (Finset.univ : Finset Bool)
  have h : {C : Clause V | C.vars ⊆ s ∧ C.card ≤ w} =
      ↑((Finset.range (w + 1)).biUnion fun i ↦ literals.powersetCard i) := by
    ext C
    have hs : C.vars ⊆ s ↔ C ⊆ literals := by
      simp [Finset.subset_iff, literals, or_imp]
    simp [hs, and_comm]
  rw [h, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_biUnion (literals.pairwise_disjoint_powersetCard.set_pairwise _)]
  simp [Finset.card_powersetCard, literals, mul_comm]

/-- On `n` variables there are exactly `2 * n ^ 2 + n + 1` clauses of width at most two. -/
theorem Clause.encard_setOf_vars_subset_card_le_two (s : Finset V) :
    {C : Clause V | C.vars ⊆ s ∧ C.card ≤ 2}.encard =
      ((2 * s.card ^ 2 + s.card + 1 : ℕ) : ℕ∞) := by
  rw [encard_setOf_vars_subset_card_le]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right]
  have h := Nat.sq_eq_add_two_mul_choose_two (2 * s.card)
  rw [mul_pow] at h
  omega

/-- The resolution closure of a formula of width at most two has at most
`2 * n ^ 2 + n + 1` clauses, where `n` counts the variables occurring in the formula. -/
theorem encard_derivable_le (F : CNF V) (hF : ∀ C ∈ F, C.card ≤ 2) :
    {C | Derivable (F : Set (Clause V)) C}.encard ≤
      ((2 * F.vars.card ^ 2 + F.vars.card + 1 : ℕ) : ℕ∞) := by
  rw [← Clause.encard_setOf_vars_subset_card_le_two]
  exact Set.encard_mono fun _ h ↦ ⟨h.vars_subset, h.card_le_two_of_forall_mem hF⟩

/-- The upper bound on the resolution closure is sharp for every finite variable set,
including the empty set. -/
theorem exists_cnf_encard_derivable_eq (s : Finset V) :
    ∃ F : CNF V, F.vars = s ∧ (∀ C ∈ F, C.card ≤ 2) ∧
      {C | Derivable (F : Set (Clause V)) C}.encard =
        ((2 * s.card ^ 2 + s.card + 1 : ℕ) : ℕ∞) := by
  have h := Clause.encard_setOf_vars_subset_card_le_two s
  let F : CNF V := (Set.finite_of_encard_eq_coe h).toFinset
  have hmem (C : Clause V) : C ∈ F ↔ C.vars ⊆ s ∧ C.card ≤ 2 :=
    Set.Finite.mem_toFinset _
  have hvars : F.vars = s := by
    ext v
    rw [CNF.mem_vars]
    refine ⟨fun ⟨C, hC, hv⟩ ↦ ((hmem C).1 hC).1 hv, fun hv ↦ ?_⟩
    exact ⟨{(v, true)}, by simp [hmem, hv], by simp⟩
  have hF : ∀ C ∈ F, C.card ≤ 2 := fun C hC ↦ ((hmem C).1 hC).2
  refine ⟨F, hvars, hF, le_antisymm (by simpa only [hvars] using encard_derivable_le F hF) ?_⟩
  rw [← h]
  exact Set.encard_mono fun C hC ↦ Derivable.of_mem ((hmem C).2 hC)

/-- An unsatisfiable formula of width at most two has a resolution refutation without
repeated clauses, still of width at most two and of length at most `2 * n ^ 2 + n + 1`. -/
theorem exists_isDerivation_length_le_of_card_le_two_of_not_satisfiable {F : CNF V}
    (hF : ∀ C ∈ F, C.card ≤ 2) (h : ¬ Satisfiable (F : Set (Clause V))) :
    ∃ L, IsDerivation (F : Set (Clause V)) L ∧ ∅ ∈ L ∧ L.Nodup ∧
      (∀ C ∈ L, C.card ≤ 2) ∧ L.length ≤ 2 * F.vars.card ^ 2 + F.vars.card + 1 := by
  obtain ⟨L, hL, h₀⟩ := derivable_iff_exists_isDerivation.1
    (not_satisfiable_iff_derivable_empty.1 h)
  refine ⟨L.dedup, hL.dedup, List.mem_dedup.2 h₀, L.nodup_dedup, ?_, ?_⟩
  · exact fun _ hC ↦ (hL.dedup.derivable hC).card_le_two_of_forall_mem hF
  · apply ENat.natCast_le_natCast.1
    exact le_trans (L.nodup_dedup.length_le_encard fun _ hC ↦ hL.dedup.derivable hC)
      (encard_derivable_le F hF)

end TauCeti.Propositional
