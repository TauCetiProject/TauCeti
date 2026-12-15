/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Tournament.Basic
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty.Finite
public import TauCeti.Combinatorics.SimpleGraph.Paley.Basic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Patterns
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Extension properties of Paley graphs and Paley tournaments

In a finite field `F` of odd characteristic with `q` elements, Weil's bound for prescribed
quadratic-character patterns (`TauCeti.abs_two_pow_mul_card_sub_le` and
`TauCeti.exists_quadraticChar_pattern_of_card_le`) shows that whenever `q > n ^ 2 * 4 ^ (n - 1)`,
every prescribed `±1` pattern of `quadraticChar F (z - a)` on a set of at most `n` elements is
realized by some `z` outside the set. This yields three combinatorial consequences:

* For `q ≡ 1 (mod 4)`, `paleyGraph F` is `n`-existentially closed
  (`SimpleGraph.HasExtensionPropertyUpTo`): for disjoint sets `A`, `B` with `#A + #B ≤ n`, some
  vertex outside `A ∪ B` is adjacent to every vertex of `A` and to no vertex of `B`.
* Consequently, every finite graph on at most `n + 1` vertices embeds as an induced subgraph of
  `paleyGraph F` via `SimpleGraph.HasExtensionPropertyUpTo.nonempty_embedding`.
* The **Paley tournament** `paleyTournament F`, the digraph on `F` with an arc `x → y` when
  `y - x` is a nonzero square (which satisfies `Digraph.IsTournament` exactly when
  `q ≡ 3 (mod 4)`), satisfies the same `n`-existential closure threshold for every finite field `F`
  with `q > n ^ 2 * 4 ^ (n - 1)`.

## Main definitions

* `TauCeti.paleyTournament`: the Paley tournament digraph of a field, with an arc `x → y` when
  `x ≠ y` and `y - x` is a square.

## Main results

* `TauCeti.exists_adj_forall_of_card_le` and `TauCeti.hasExtensionPropertyUpTo_paleyGraph`:
  `n`-existential closure of `paleyGraph F` for `q ≡ 1 (mod 4)` and `q > n ^ 2 * 4 ^ (n - 1)`.
* `TauCeti.nonempty_embedding_paleyGraph`: induced embedding of every finite graph on at most
  `n + 1` vertices into `paleyGraph F` for `q ≡ 1 (mod 4)` and `q > n ^ 2 * 4 ^ (n - 1)`.
* `TauCeti.isTournament_paleyTournament_iff`: `paleyTournament F` is a tournament if and only if
  `q ≡ 3 (mod 4)`.
* `TauCeti.paleyTournament_exists_adj_forall_of_card_le`: `n`-existential closure of
  `paleyTournament F` for every finite field with `q > n ^ 2 * 4 ^ (n - 1)`.

## References

* A. Bonato, *The search for n-e.c. graphs*, Contributions to Discrete Mathematics 4 (2009),
  Theorem 2 (4), §3, and Theorems 3–5, pp. 4–6.
* A. Blass, G. Exoo, and F. Harary, *Paley graphs satisfy all first-order adjacency axioms*,
  J. Graph Theory 5 (1981), 435–439.
* B. Bollobás and A. Thomason, *Graphs which contain all small graphs*, European J. Combin. 2
  (1981), 13–15.
* R. L. Graham and J. H. Spencer, *A constructive solution to a tournament problem*, Canad. Math.
  Bull. 14 (1971), 45–48.
-/

public section

open Finset SimpleGraph

namespace TauCeti

/-! ### Existential closure and induced subgraphs -/

section Extension

variable {F : Type*} [Field F]

/-- **Existential closure of the Paley graph.** For a field of cardinality `q ≡ 1 (mod 4)` with
`q > n ^ 2 * 4 ^ (n - 1)`, for any disjoint sets `A`, `B` with `#A + #B ≤ n` there is a vertex
outside `A ∪ B` adjacent to every vertex of `A` and to no vertex of `B`. -/
theorem exists_adj_forall_of_card_le (hF : Nat.card F % 4 = 1) {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) (A B : Finset F) (hAB : Disjoint A B)
    (hcard : #A + #B ≤ n) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyGraph F).Adj z a) ∧
      ∀ b ∈ B, ¬(paleyGraph F).Adj z b := by
  classical
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite F
  have hsq : IsSquare (-1 : F) :=
    (FiniteField.isSquare_neg_one_iff_natCard (K := F)).mpr (by omega)
  have hF2 : ringChar F ≠ 2 :=
    FiniteField.ringChar_ne_two_of_odd_card (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hF))
  let ε : F → ℤ := fun x ↦ if x ∈ A then 1 else -1
  have hε : ∀ x ∈ A ∪ B, ε x = 1 ∨ ε x = -1 := fun x _ ↦ by
    by_cases hx : x ∈ A <;> simp [ε, hx]
  have hABcard : #(A ∪ B) ≤ n := by rwa [card_union_of_disjoint hAB]
  obtain ⟨z, hzAB, hzpat⟩ := exists_quadraticChar_pattern_of_card_le hF2 hn (A ∪ B) hABcard ε hε
  refine ⟨z, fun h ↦ hzAB (mem_union_left B h), fun h ↦ hzAB (mem_union_right A h), ?_, ?_⟩
  · intro a ha
    rw [paleyGraph_adj_iff_quadraticChar_eq_one hsq, hzpat a (mem_union_left B ha)]
    simp [ε, ha]
  · intro b hb
    rw [paleyGraph_adj_iff_quadraticChar_eq_one hsq, hzpat b (mem_union_right A hb)]
    have hbA : b ∉ A := disjoint_right.mp hAB hb
    simp [ε, hbA]

/-- For a field of cardinality `q ≡ 1 (mod 4)` with `q > n ^ 2 * 4 ^ (n - 1)`, `paleyGraph F` has
the bounded extension property up to `n`. -/
theorem hasExtensionPropertyUpTo_paleyGraph (hF : Nat.card F % 4 = 1) {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) :
    (paleyGraph F).HasExtensionPropertyUpTo n :=
  (hasExtensionPropertyUpTo_def _ _).mpr fun A B hAB hcard ↦ by
    obtain ⟨z, -, hzB, hadj, hnadj⟩ := exists_adj_forall_of_card_le hF hn A B hAB hcard
    exact ⟨z, hzB, hadj, hnadj⟩

/-- **Induced subgraphs of the Paley graph.** For a field of cardinality `q ≡ 1 (mod 4)` with
`q > n ^ 2 * 4 ^ (n - 1)`, every finite graph `H` on at most `n + 1` vertices embeds as an induced
subgraph of `paleyGraph F`. -/
theorem nonempty_embedding_paleyGraph (hF : Nat.card F % 4 = 1) {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) {W : Type*} [Finite W] (H : SimpleGraph W)
    (hW : Nat.card W ≤ n + 1) :
    Nonempty (H ↪g paleyGraph F) :=
  (hasExtensionPropertyUpTo_paleyGraph hF hn).nonempty_embedding H hW

/-! ### Paley tournaments -/

/-- The **Paley tournament** of a field `F`: a directed graph with an arc from `x` to `y` when
`x ≠ y` and `y - x` is a square. For a finite field with `q ≡ 3 (mod 4)` elements this is a
tournament. -/
def paleyTournament (F : Type*) [Field F] : Digraph F where
  Adj x y := x ≠ y ∧ IsSquare (y - x)

/-- There is a directed arc from `x` to `y` in `paleyTournament K` if and only if `x ≠ y` and
`y - x` is a square. -/
@[simp]
theorem paleyTournament_adj {K : Type*} [Field K] {x y : K} :
    (paleyTournament K).Adj x y ↔ x ≠ y ∧ IsSquare (y - x) :=
  Iff.rfl

/-- For a finite field `F`, `paleyTournament F` is a tournament if and only if
`Nat.card F % 4 = 3`. -/
theorem isTournament_paleyTournament_iff [Finite F] :
    (paleyTournament F).IsTournament ↔ Nat.card F % 4 = 3 := by
  classical
  let _ := Fintype.ofFinite F
  rw [Digraph.isTournament_iff_forall]
  constructor
  · rintro ⟨hasymm, -⟩
    by_contra hne
    have hsq : IsSquare (-1 : F) := (FiniteField.isSquare_neg_one_iff_natCard (K := F)).mpr hne
    have h01 : (paleyTournament F).Adj 0 1 := ⟨zero_ne_one, by simp⟩
    have h10 : (paleyTournament F).Adj 1 0 := ⟨one_ne_zero, by rw [zero_sub]; exact hsq⟩
    exact hasymm 0 1 h01 h10
  · intro hF
    have hnsq : ¬IsSquare (-1 : F) := by
      rw [FiniteField.isSquare_neg_one_iff_natCard (K := F)]
      omega
    have hneg : quadraticChar F (-1) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
    have hiff (x y : F) (hxy : x ≠ y) :
        (paleyTournament F).Adj x y ↔ ¬(paleyTournament F).Adj y x := by
      have hmul : quadraticChar F (x - y) = -quadraticChar F (y - x) := by
        rw [MulChar.apply_sub_eq_apply_neg_one_mul_apply_sub, hneg, neg_one_mul]
      simp only [paleyTournament_adj, hxy, hxy.symm, ne_eq, not_false_eq_true, true_and]
      rw [← quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hxy.symm),
        ← quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hxy), hmul]
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr hxy.symm) with h1 | h1 <;> simp [h1]
    refine ⟨fun x y hxy ↦ (hiff x y hxy.1).mp hxy, fun x y hxy ↦ ?_⟩
    by_cases h : (paleyTournament F).Adj x y
    · exact Or.inl h
    · exact Or.inr (by_contra fun hyx ↦ h ((hiff x y hxy).mpr hyx))

/-- **Existential closure of the Paley tournament.** For every field of cardinality
`q > n ^ 2 * 4 ^ (n - 1)` and disjoint sets `A`, `B` with `#A + #B ≤ n`, some vertex `z ∉ A ∪ B`
has an arc to every vertex of `A` and an arc from every vertex of `B`. -/
theorem paleyTournament_exists_adj_forall_of_card_le {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) (A B : Finset F) (hAB : Disjoint A B)
    (hcard : #A + #B ≤ n) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyTournament F).Adj z a) ∧
      ∀ b ∈ B, (paleyTournament F).Adj b z := by
  classical
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite F
  by_cases hF2 : ringChar F = 2
  · have hn_le : n ≤ n ^ 2 * 4 ^ (n - 1) := by
      rcases eq_or_ne n 0 with rfl | hne
      · simp
      · have h1 : 1 ≤ n * 4 ^ (n - 1) :=
          Nat.mul_pos (Nat.pos_of_ne_zero hne) (Nat.pow_pos (by omega))
        calc n = n * 1 := (mul_one n).symm
          _ ≤ n * (n * 4 ^ (n - 1)) := Nat.mul_le_mul_left n h1
          _ = n ^ 2 * 4 ^ (n - 1) := by ring
    have hlt : #(A ∪ B) < #(univ : Finset F) := by
      rw [card_union_of_disjoint hAB, card_univ, ← Nat.card_eq_fintype_card]
      omega
    obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨z, fun h ↦ hz (mem_union_left B h), fun h ↦ hz (mem_union_right A h), ?_, ?_⟩
    · intro a ha
      exact ⟨fun h ↦ by subst h; exact hz (mem_union_left B ha),
        FiniteField.isSquare_of_char_two hF2 _⟩
    · intro b hb
      exact ⟨fun h ↦ by subst h; exact hz (mem_union_right A hb),
        FiniteField.isSquare_of_char_two hF2 _⟩
  · let ε : F → ℤ := fun x ↦ if x ∈ A then quadraticChar F (-1) else 1
    have hε : ∀ x ∈ A ∪ B, ε x = 1 ∨ ε x = -1 := fun x _ ↦ by
      by_cases hx : x ∈ A
      · simp only [ε, hx, ite_true]
        exact quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero)
      · simp [ε, hx]
    have hABcard : #(A ∪ B) ≤ n := by rwa [card_union_of_disjoint hAB]
    obtain ⟨z, hzAB, hzpat⟩ := exists_quadraticChar_pattern_of_card_le hF2 hn (A ∪ B) hABcard ε hε
    refine ⟨z, fun h ↦ hzAB (mem_union_left B h), fun h ↦ hzAB (mem_union_right A h), ?_, ?_⟩
    · intro a ha
      have hza : z ≠ a := fun h ↦ by subst h; exact hzAB (mem_union_left B ha)
      have hpat := hzpat a (mem_union_left B ha)
      simp only [ε, ha, ite_true] at hpat
      have h1 : quadraticChar F (a - z) = 1 := by
        rw [MulChar.apply_sub_eq_apply_neg_one_mul_apply_sub, hpat, ← sq,
          quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]
      exact ⟨hza, (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hza.symm)).mp h1⟩
    · intro b hb
      have hzb : b ≠ z := fun h ↦ by subst h; exact hzAB (mem_union_right A hb)
      have hpat := hzpat b (mem_union_right A hb)
      simp only [ε, disjoint_right.mp hAB hb, ite_false] at hpat
      exact ⟨hzb, (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hzb.symm)).mp hpat⟩

end Extension

end TauCeti
