/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty.Finite
public import TauCeti.Combinatorics.SimpleGraph.Paley.Basic
public import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Patterns
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Extension and induced subgraphs of Paley graphs

For a finite field of order `q ≡ 1 (mod 4)`, every adjacency pattern on at most `n` vertices
of the Paley graph occurs at a new vertex if `quadraticPatternError q n < q`. This means `q > 5` for
`n = 2` and `q > 25` for `n = 3`, and both bounds are sharp. For every `n`,
`n ^ 2 * 4 ^ (n - 1) < q` suffices; `TauCeti.exists_adj_forall_of_card_le` states this case for
two disjoint sets of prescribed neighbours and non-neighbours. The graph then contains every
graph on at most `n + 1` vertices as an induced subgraph.

## References

* A. Bonato, *The search for n-e.c. graphs*, Contributions to Discrete Mathematics 4 (2009),
  Theorem 4, p. 6 (Paley extension), and Theorem 2 (4), p. 4 (induced subgraphs).
* A. Blass, G. Exoo and F. Harary, *Paley graphs satisfy all first-order adjacency axioms*,
  J. Graph Theory 5 (1981), 435–439, and B. Bollobás and A. Thomason, *Graphs which contain all
  small graphs*, European J. Combin. 2 (1981), 13–15, for the character-sum approach to Paley
  extension.
-/

public section

open Finset SimpleGraph

namespace TauCeti

variable {F : Type*} [Field F] {n : ℕ}

/-- Over a field of order `q ≡ 1 (mod 4)`, an error below `q` for `n` prescribed signs
gives the extension property up to `n` for the Paley graph. -/
theorem hasExtensionPropertyUpTo_paleyGraph (hF : Nat.card F % 4 = 1)
    (hn : quadraticPatternError (Nat.card F) n < Nat.card F) :
    (paleyGraph F).HasExtensionPropertyUpTo n := by
  classical
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  -- Use the same enumeration as in paleyGraph_adj_iff_quadraticChar_eq_one.
  let := Fintype.ofFinite F
  have hodd : ringChar F ≠ 2 :=
    FiniteField.ringChar_ne_two_of_odd_card (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hF))
  have hs := (FiniteField.isSquare_neg_one_iff_natCard (K := F)).mpr (by omega)
  rw [hasExtensionPropertyUpTo_def]
  intro A B hAB hcard
  obtain ⟨z, -, hz, ha, hb⟩ := exists_notMem_forall_quadraticChar_eq_of_disjoint
    hodd hn hAB hcard (.inl rfl) (.inr rfl)
  simp only [paleyGraph_adj_iff_quadraticChar_eq_one hs]
  refine ⟨z, hz, ha, fun b h ↦ ?_⟩
  rw [hb b h]
  decide

/-- The Paley graph of order `q ≡ 1 (mod 4)` has extension up to `n` if
`q > n ^ 2 * 4 ^ (n - 1)`. -/
theorem hasExtensionPropertyUpTo_paleyGraph_of_lt (hF : Nat.card F % 4 = 1)
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) :
    (paleyGraph F).HasExtensionPropertyUpTo n :=
  hasExtensionPropertyUpTo_paleyGraph hF (quadraticPatternError_lt hn)

/-- **Paley graphs are existentially closed.** Let `q ≡ 1 (mod 4)` and `q > n ^ 2 * 4 ^ (n - 1)`.
For disjoint sets `A`, `B` of vertices with `#A + #B ≤ n`, some vertex outside `A ∪ B` is adjacent
in the Paley graph of order `q` to every vertex of `A` and to no vertex of `B`. -/
theorem exists_adj_forall_of_card_le (hF : Nat.card F % 4 = 1)
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) (A B : Finset F) (hAB : Disjoint A B)
    (hcard : #A + #B ≤ n) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyGraph F).Adj z a) ∧
      ∀ b ∈ B, ¬ (paleyGraph F).Adj z b := by
  obtain ⟨z, hB, hadj, hnadj⟩ := (hasExtensionPropertyUpTo_def _ _).mp
    (hasExtensionPropertyUpTo_paleyGraph_of_lt hF hn) A B hAB hcard
  exact ⟨z, fun hA ↦ (hadj z hA).ne rfl, hB, hadj, hnadj⟩

/-- Every graph on at most `n + 1` vertices embeds as an induced subgraph of the Paley graph
of order `q ≡ 1 (mod 4)` when `q > n ^ 2 * 4 ^ (n - 1)`. -/
theorem nonempty_embedding_paleyGraph (hF : Nat.card F % 4 = 1)
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) {W : Type*} [Finite W] (H : SimpleGraph W)
    (hW : Nat.card W ≤ n + 1) : Nonempty (H ↪g paleyGraph F) :=
  (hasExtensionPropertyUpTo_paleyGraph_of_lt hF hn).nonempty_embedding H hW

end TauCeti
