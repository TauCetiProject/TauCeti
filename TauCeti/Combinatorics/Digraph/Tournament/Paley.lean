/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Tournament.Basic
public import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Patterns
import Mathlib.RingTheory.LittleWedderburn
import TauCeti.FieldTheory.Finite.Nonsquare
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Paley tournaments

By Wedderburn’s little theorem, every finite domain is a field. For a domain of order `q`,
its Paley digraph has an arc `x → y` exactly when the quadratic character of `y - x` is `1`.
It is a tournament exactly when `q ≡ 3 (mod 4)`.

If `quadraticPatternError q n < q`, a new vertex can be assigned outgoing and incoming
arcs to two disjoint sets of total size at most `n`. This means `q > 5` for `n = 2` and `q > 25`
for `n = 3`, and `n ^ 2 * 4 ^ (n - 1) < q` suffices for every `n`. Outside the tournament case the
reverse arcs may also occur.

## References

* A. Bonato, *The search for n-e.c. graphs*, Contributions to Discrete Mathematics 4 (2009),
  §3, p. 6 (Paley tournaments and the large-order extension result of Graham and Spencer).
* R. L. Graham and J. H. Spencer, *A constructive solution to a tournament problem*, Canad.
  Math. Bull. 14 (1971), 45–48.
-/

public section

open Finset

namespace TauCeti

/-- The Paley digraph has an arc from `x` to `y` when the vertices are distinct and
`y - x` is a square. Only subtraction and multiplication are needed to define the arcs.
The distinctness condition excludes loops even though zero is a square in a field. -/
def paleyTournament (F : Type*) [Sub F] [Mul F] : Digraph F where
  Adj x y := x ≠ y ∧ IsSquare (y - x)

/-- Arcs use the difference of the target and the source, in that order. -/
@[simp]
theorem paleyTournament_adj {F : Type*} [Sub F] [Mul F] {x y : F} :
    (paleyTournament F).Adj x y ↔ x ≠ y ∧ IsSquare (y - x) :=
  Iff.rfl

/-- Adjacency in the Paley digraph is decidable when equality and squares are, for instance
over a finite field. -/
instance instDecidableRelPaleyTournamentAdj {F : Type*} [Sub F] [Mul F] [DecidableEq F]
    [DecidablePred (IsSquare : F → Prop)] : DecidableRel (paleyTournament F).Adj :=
  fun _ _ ↦ decidable_of_iff _ paleyTournament_adj.symm

variable {F : Type*}

/-- Over a finite field, the quadratic character detects arcs in the Paley digraph.
Its value at zero excludes loops. -/
theorem paleyTournament_adj_iff_quadraticChar_eq_one [Field F] [Fintype F] [DecidableEq F]
    {x y : F} :
    (paleyTournament F).Adj x y ↔ quadraticChar F (y - x) = 1 := by
  by_cases h : x = y
  · simp [h]
  · rw [paleyTournament_adj, and_iff_right h,
      quadraticChar_one_iff_isSquare (sub_ne_zero.mpr (Ne.symm h))]

/-- The Paley digraph of a finite domain is a tournament exactly for orders
congruent to `3` modulo `4`. -/
@[simp]
theorem isTournament_paleyTournament_iff [Ring F] [IsDomain F] [Finite F] :
    (paleyTournament F).IsTournament ↔ Nat.card F % 4 = 3 := by
  let := (Finite.isDomain_to_isField F).toField
  rw [← Iff.not_left (FiniteField.isSquare_neg_one_iff_natCard (K := F))]
  constructor
  · intro h hs
    exact h.asymm 0 1 (by simp) (by simp [hs])
  · intro hs
    rw [Digraph.isTournament_iff_forall]
    constructor
    · intro x y hxy hyx
      obtain ⟨h, h₁⟩ := paleyTournament_adj.mp hxy
      have h₂ := (paleyTournament_adj.mp hyx).2
      apply hs
      rw [← neg_div_self (sub_ne_zero.mpr h), neg_sub]
      exact h₁.div h₂
    · intro x y h
      rw [paleyTournament_adj, paleyTournament_adj, and_iff_right h, and_iff_right h.symm]
      apply or_iff_not_imp_left.mpr
      intro hns
      simpa only [neg_one_mul, neg_sub] using FiniteField.isSquare_mul_of_not_isSquare hs hns

/-- In a finite domain, if the error for `n` signs is less than the order, a vertex
outside two disjoint sets of total size at most `n` sends arcs to the first and receives
arcs from the second. This holds even when the Paley digraph is not a tournament. -/
theorem paleyTournament_exists_adj_forall [Ring F] [IsDomain F] {n : ℕ}
    (hn : quadraticPatternError (Nat.card F) n < Nat.card F)
    {A B : Finset F} (hAB : Disjoint A B) (hcard : #A + #B ≤ n) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyTournament F).Adj z a) ∧
      ∀ b ∈ B, (paleyTournament F).Adj b z := by
  classical
  have hnq : n < Nat.card F := by
    exact_mod_cast (le_quadraticPatternError _ _).trans_lt hn
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let := (Finite.isDomain_to_isField F).toField
  have := Fintype.ofFinite F
  by_cases hF : ringChar F = 2
  · have hlt : #(A ∪ B) < #(univ : Finset F) := by
      rw [card_univ, ← Nat.card_eq_fintype_card]
      exact (card_union_le A B).trans_lt (hcard.trans_lt hnq)
    obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card hlt
    rw [mem_union, not_or] at hz
    refine ⟨z, hz.1, hz.2, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · exact paleyTournament_adj.mpr ⟨(ne_of_mem_of_not_mem ha hz.1).symm,
        FiniteField.isSquare_of_char_two hF _⟩
    · exact paleyTournament_adj.mpr ⟨ne_of_mem_of_not_mem hb hz.2,
        FiniteField.isSquare_of_char_two hF _⟩
  · have hne : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    obtain ⟨z, hA, hB, ha, hb⟩ := exists_notMem_forall_quadraticChar_eq_of_disjoint
      hF hn hAB hcard (quadraticChar_dichotomy hne) (.inl rfl)
    simp only [paleyTournament_adj_iff_quadraticChar_eq_one]
    refine ⟨z, hA, hB, fun a h ↦ ?_, hb⟩
    rw [MulChar.apply_sub_eq_apply_neg_one_mul_apply_sub, ha a h, MulChar.apply_neg_one_mul_self]

/-- In the Paley digraph of any domain of order `q > n ^ 2 * 4 ^ (n - 1)`, every pair
of disjoint sets of total size at most `n` admits a new vertex with arcs to the first set
and from the second. -/
theorem paleyTournament_exists_adj_forall_of_card_le [Ring F] [IsDomain F] {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F)
    {A B : Finset F} (hAB : Disjoint A B) (hcard : #A + #B ≤ n) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyTournament F).Adj z a) ∧
      ∀ b ∈ B, (paleyTournament F).Adj b z :=
  paleyTournament_exists_adj_forall (quadraticPatternError_lt hn) hAB hcard

end TauCeti
