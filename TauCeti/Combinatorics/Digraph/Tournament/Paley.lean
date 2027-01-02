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

For three vertices `paleyTournament_exists_adj_forall_three` reduces the choice of arc directions
to the vertices `0, 1, c`, which can be checked by evaluation in a given field. This also applies to
orders that the error bound does not reach.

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

/-- Let `F` be a finite domain of order `q ≡ 3 (mod 4)` and `Q` a set of nonzero squares of `F`.
Suppose that for every `c ≠ 0, 1` and every choice of directions at the vertices `0`, `1`, `c` some
`z` realizes it with differences in `Q`: `x - z ∈ Q` for an arc `z → x`, and `z - x ∈ Q` for an arc
`x → z`. Then for any disjoint `A`, `B` with `#A + #B ≤ 3` the Paley tournament of `F` has a vertex
outside both sets with arcs to all of `A` and from all of `B`. -/
theorem paleyTournament_exists_adj_forall_three [Ring F] [IsDomain F]
    (hF : Nat.card F % 4 = 3) (Q : Finset F) (hQ : ∀ x ∈ Q, x ≠ 0 ∧ IsSquare x)
    (h : ∀ c : F, c ≠ 0 ∧ c ≠ 1 → ∀ r s t : Bool, ∃ z : F,
      (bif r then -z else z) ∈ Q ∧ (bif s then 1 - z else z - 1) ∈ Q ∧
        (bif t then c - z else z - c) ∈ Q)
    {A B : Finset F} (hAB : Disjoint A B) (hcard : #A + #B ≤ 3) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyTournament F).Adj z a) ∧
      ∀ b ∈ B, (paleyTournament F).Adj b z := by
  classical
  -- For two vertices `a`, `b` one of `b - a`, `a - b` is a square, so translations and
  -- multiplications by nonzero squares move one of the pairs `(a, b)`, `(b, a)` to `(0, 1)`.
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let := (Finite.isDomain_to_isField F).toField
  have := Fintype.ofFinite F
  obtain ⟨S, hS, hS3⟩ := exists_superset_card_eq ((card_union_le A B).trans hcard)
    (show 3 ≤ Fintype.card F by rw [← Nat.card_eq_fintype_card]; omega)
  -- Order the first two of the three vertices so that `b - a` is a square.
  obtain ⟨a, b, c, hab, hac, hbc, hsq, rfl⟩ : ∃ a b c : F, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      IsSquare (b - a) ∧ S = {a, b, c} := by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hS3
    rcases (isTournament_paleyTournament_iff.2 hF).adj_or_adj hab with hs | hs
    · exact ⟨a, b, c, hab, hac, hbc, (paleyTournament_adj.1 hs).2, rfl⟩
    · exact ⟨b, a, c, hab.symm, hbc, hac, (paleyTournament_adj.1 hs).2, insert_comm _ _ _⟩
  have hd : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  obtain ⟨z, hza, hzb, hzc⟩ := h ((c - a) / (b - a))
    ⟨div_ne_zero (sub_ne_zero.2 hac.symm) hd, by rw [ne_eq, div_eq_one_iff_eq hd]; grind⟩
    (a ∈ A) (b ∈ A) (c ∈ A)
  have key : ∀ x ∈ ({a, b, c} : Finset F),
      (bif decide (x ∈ A) then (x - a) / (b - a) - z else z - (x - a) / (b - a)) ∈ Q := by
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨by simpa using hza, by simpa [hd] using hzb, hzc⟩
  -- Undo the normalization: the witness is `(b - a) z + a`.
  have hscale (x : F) : x - ((b - a) * z + a) = (b - a) * ((x - a) / (b - a) - z) := by
    field_simp
    ring
  have hA (x : F) (hx : x ∈ A) : (paleyTournament F).Adj ((b - a) * z + a) x := by
    obtain ⟨h0, hs⟩ := hQ _ (by simpa [hx] using key x (hS (mem_union_left _ hx)))
    refine paleyTournament_adj.2 ⟨(sub_ne_zero.1 ?_).symm, ?_⟩ <;> rw [hscale]
    exacts [mul_ne_zero hd h0, hsq.mul hs]
  have hB (x : F) (hx : x ∈ B) : (paleyTournament F).Adj x ((b - a) * z + a) := by
    obtain ⟨h0, hs⟩ := hQ _
      (by simpa [disjoint_right.1 hAB hx] using key x (hS (mem_union_right _ hx)))
    refine paleyTournament_adj.2 ⟨(sub_ne_zero.1 ?_).symm, ?_⟩ <;>
      rw [← neg_sub x, hscale, ← mul_neg, neg_sub]
    exacts [mul_ne_zero hd h0, hsq.mul hs]
  exact ⟨_, fun hz ↦ (paleyTournament_adj.1 (hA _ hz)).1 rfl,
    fun hz ↦ (paleyTournament_adj.1 (hB _ hz)).1 rfl, hA, hB⟩

end TauCeti
