/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Tournament.Paley
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty.Witness
import TauCeti.Combinatorics.SimpleGraph.Paley.Extension
import TauCeti.Examples.Combinatorics.SimpleGraph.Paley.Basic

/-!
# Extension in small Paley graphs and tournaments

The general threshold `n ^ 2 * 4 ^ (n - 1)` asks for order above `16` for extension on two vertices,
and above `144` on three. The error bounds for two and three signs do much better.

* Extension on two vertices holds for every order above five. The graph of order five and the
  tournament of order three show that some size restriction is necessary.
* Extension on three vertices holds for every order above `25`, so for the Paley graphs of order
  `29, 37, 41, 49, …, 113` and for the tournaments of order `27` and `31`. In the graph of order
  `25` some triangle has no common neighbour, so for graphs the restriction is sharp.
* The tournaments of order `19` and `23` also have extension on three vertices, by evaluation.

Overlapping requests can fail even when the order is large enough.
-/

public section

open Finset SimpleGraph

namespace TauCeti.PaleyExample

/-! ### Two vertices -/

-- Every Paley graph of order `q ≡ 1 (mod 4)` other than the pentagon realizes all patterns on at
-- most two vertices.
example {F : Type*} [Field F] (hF : Nat.card F % 4 = 1) (hq : 5 < Nat.card F) :
    (paleyGraph F).HasExtensionPropertyUpTo 2 :=
  hasExtensionPropertyUpTo_paleyGraph hF (by rw [quadraticPatternError_two]; exact_mod_cast hq)

-- In particular the nine-vertex rook's graph does.
example : (paleyGraph F9).HasExtensionPropertyUpTo 2 :=
  hasExtensionPropertyUpTo_paleyGraph (by simp [card_F9]) (by norm_num [card_F9])

-- In the pentagon, 0 and 1 have no common neighbour.
example : ¬(paleyGraph (ZMod 5)).HasExtensionPropertyUpTo 2 := by
  intro h
  obtain ⟨x, hx⟩ := (hasExtensionPropertyUpTo_iff_exists_isExtensionWitness _).mp h
    {0, 1} ∅ (by simp) (by decide)
  have hnone : ¬∃ z, (paleyGraph (ZMod 5)).Adj z 0 ∧ (paleyGraph (ZMod 5)).Adj z 1 := by
    simp only [paleyGraph_adj]
    decide
  exact hnone ⟨x, hx.adj (by simp), hx.adj (by simp)⟩

-- Every three-vertex graph occurs as an induced subgraph at order seventeen.
example (H : SimpleGraph (Fin 3)) : Nonempty (H ↪g paleyGraph (ZMod 17)) :=
  nonempty_embedding_paleyGraph (n := 2) (by simp) (by norm_num) H (by simp)

-- Even at this order, no vertex can witness the request A = B = {0}.
example : ¬∃ z, (paleyGraph (ZMod 17)).IsExtensionWitness {0} {0} z := by
  rintro ⟨z, hz⟩
  simpa using hz.disjoint

-- Without the congruence condition the graph can be complete already at order seven.
example : ¬(paleyGraph (ZMod 7)).HasExtensionPropertyUpTo 1 := by
  rw [paleyGraph_eq_top (by decide)]
  intro h
  obtain ⟨z, hz⟩ := (hasExtensionPropertyUpTo_iff_exists_isExtensionWitness _).mp h
    ∅ {0} (by simp) (by simp)
  apply hz.not_adj (mem_singleton_self 0)
  simpa using hz.notMem_right

-- In the tournament of order seven we may choose an arc direction for each of two vertices.
example {A B : Finset (ZMod 7)} (hAB : Disjoint A B) (hcard : #A + #B ≤ 2) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyTournament (ZMod 7)).Adj z a) ∧
      ∀ b ∈ B, (paleyTournament (ZMod 7)).Adj b z :=
  paleyTournament_exists_adj_forall (by norm_num) hAB hcard

-- Putting 0 in both sets would require opposite arcs.
example : ¬∃ z, (paleyTournament (ZMod 7)).Adj z 0 ∧ (paleyTournament (ZMod 7)).Adj 0 z := by
  have h : (paleyTournament (ZMod 7)).IsTournament := by simp
  rintro ⟨z, hz, hz'⟩
  exact h.asymm z 0 hz hz'

-- In the directed triangle every one-vertex request works.
example {A B : Finset (ZMod 3)} (hcard : #A + #B ≤ 1) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyTournament (ZMod 3)).Adj z a) ∧
      ∀ b ∈ B, (paleyTournament (ZMod 3)).Adj b z := by
  refine paleyTournament_exists_adj_forall_of_card_le (by norm_num) ?_ hcard
  rw [Finset.disjoint_left]
  intro x ha hb
  linarith [card_pos.mpr ⟨x, ha⟩, card_pos.mpr ⟨x, hb⟩]

-- No vertex of that triangle sends arcs to both 0 and 1.
example : ¬∃ z, (paleyTournament (ZMod 3)).Adj z 0 ∧ (paleyTournament (ZMod 3)).Adj z 1 := by
  simp only [paleyTournament_adj]
  decide

/-! ### Three vertices -/

-- Every Paley graph of order `q ≡ 1 (mod 4)` above `25` realizes all patterns on at most three
-- vertices. This covers the orders `29, 37, 41, 49, 53, 61, 73, 81, 89, 97, 101, 109, 113`, which
-- are all below the general threshold `144`.
example {F : Type*} [Field F] (hF : Nat.card F % 4 = 1) (hq : 25 < Nat.card F) :
    (paleyGraph F).HasExtensionPropertyUpTo 3 :=
  hasExtensionPropertyUpTo_paleyGraph hF (quadraticPatternError_three_lt_iff.2 hq)

-- So every graph on four vertices is an induced subgraph of the Paley graph of order `29`.
example (H : SimpleGraph (Fin 4)) : Nonempty (H ↪g paleyGraph (ZMod 29)) :=
  (hasExtensionPropertyUpTo_paleyGraph (n := 3) (by simp)
    (quadraticPatternError_three_lt_iff.2 (by simp))).nonempty_embedding H (by simp)

-- The Galois field of order `49` is not a prime field.
example : (paleyGraph (GaloisField 7 2)).HasExtensionPropertyUpTo 3 := by
  have hq := GaloisField.card 7 2 two_ne_zero
  exact hasExtensionPropertyUpTo_paleyGraph (by norm_num [hq])
    (quadraticPatternError_three_lt_iff.2 (by rw [hq]; norm_num))

-- The order `25` is not enough: the triangle `0, 1, 3 + 2 √2` has no common neighbour.
example : ¬(paleyGraph F25).HasExtensionPropertyUpTo 3 := by
  intro h
  obtain ⟨x, hx⟩ := (hasExtensionPropertyUpTo_iff_exists_isExtensionWitness _).mp h
    {0, 1, ⟨3, 2⟩} ∅ (by simp) (by decide)
  have hnone : ¬∃ z, (paleyGraph F25).Adj z 0 ∧ (paleyGraph F25).Adj z 1 ∧
      (paleyGraph F25).Adj z ⟨3, 2⟩ := by
    simp only [paleyGraph_adj]
    decide +kernel
  exact hnone ⟨x, hx.adj (by simp), hx.adj (by simp), hx.adj (by simp)⟩

-- In the tournament of order `27` arc directions can be chosen for each of three vertices, as in
-- every Paley tournament of larger order.
example {A B : Finset (GaloisField 3 3)} (hAB : Disjoint A B) (hcard : #A + #B ≤ 3) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyTournament (GaloisField 3 3)).Adj z a) ∧
      ∀ b ∈ B, (paleyTournament (GaloisField 3 3)).Adj b z :=
  paleyTournament_exists_adj_forall
    (quadraticPatternError_three_lt_iff.2 (by rw [GaloisField.card 3 3 three_ne_zero]; norm_num))
    hAB hcard

/-- To choose arc directions for at most three vertices of a Paley tournament, it is enough to do so
for three distinct vertices `0`, `1`, `c`: for two vertices `a`, `b` one of `b - a`, `a - b` is a
square, so translations and multiplications by nonzero squares move one of the pairs `(a, b)`,
`(b, a)` to `(0, 1)`. The arcs are certified by a set `Q` of nonzero squares: `z → x` when
`x - z ∈ Q`, and `x → z` when `z - x ∈ Q`. -/
theorem paleyTournament_exists_adj_forall_three {F : Type*} [Field F]
    (hF : Nat.card F % 4 = 3) (Q : Finset F) (hQ : ∀ x ∈ Q, x ≠ 0 ∧ IsSquare x)
    (h : ∀ c : F, c ≠ 0 ∧ c ≠ 1 → ∀ r s t : Bool, ∃ z : F,
      (bif r then -z else z) ∈ Q ∧ (bif s then 1 - z else z - 1) ∈ Q ∧
        (bif t then c - z else z - c) ∈ Q)
    {A B : Finset F} (hAB : Disjoint A B) (hcard : #A + #B ≤ 3) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyTournament F).Adj z a) ∧
      ∀ b ∈ B, (paleyTournament F).Adj b z := by
  classical
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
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

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

-- The tournaments of order `19` and `23` also admit three prescribed arc directions, although the
-- error bound does not apply to them.
example {A B : Finset (ZMod 19)} (hAB : Disjoint A B) (hcard : #A + #B ≤ 3) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyTournament (ZMod 19)).Adj z a) ∧
      ∀ b ∈ B, (paleyTournament (ZMod 19)).Adj b z :=
  paleyTournament_exists_adj_forall_three (by simp) {1, 4, 5, 6, 7, 9, 11, 16, 17} (by decide)
    (by decide +kernel) hAB hcard

example {A B : Finset (ZMod 23)} (hAB : Disjoint A B) (hcard : #A + #B ≤ 3) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyTournament (ZMod 23)).Adj z a) ∧
      ∀ b ∈ B, (paleyTournament (ZMod 23)).Adj b z :=
  paleyTournament_exists_adj_forall_three (by simp) {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}
    (by decide) (by decide +kernel) hAB hcard

end TauCeti.PaleyExample
