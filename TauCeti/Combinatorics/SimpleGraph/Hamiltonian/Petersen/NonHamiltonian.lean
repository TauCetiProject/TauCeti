/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Non-Hamiltonicity of the Petersen graph

The Petersen graph has no Hamiltonian cycle. Together with its toughness and its Hamiltonian
vertex deletions, this gives a 1-tough non-Hamiltonian graph.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  p. 54, remark after Theorem 4.2.
-/

public section

namespace TauCeti

open SimpleGraph

-- Check successive neighbours, discarding a branch as soon as it repeats a vertex.
-- This finite case analysis is evaluated by the kernel.
private theorem no_ten_cycle_at_zero_one :
    let v₀ : {s : Finset (Fin 5) | s.card = 2} := ⟨{0, 1}, by decide⟩
    ∀ v₁, petersenGraph.Adj v₀ v₁ →
    ∀ v₂, petersenGraph.Adj v₁ v₂ → v₂ ∉ [v₀, v₁] →
    ∀ v₃, petersenGraph.Adj v₂ v₃ → v₃ ∉ [v₀, v₁, v₂] →
    ∀ v₄, petersenGraph.Adj v₃ v₄ → v₄ ∉ [v₀, v₁, v₂, v₃] →
    ∀ v₅, petersenGraph.Adj v₄ v₅ → v₅ ∉ [v₀, v₁, v₂, v₃, v₄] →
    ∀ v₆, petersenGraph.Adj v₅ v₆ → v₆ ∉ [v₀, v₁, v₂, v₃, v₄, v₅] →
    ∀ v₇, petersenGraph.Adj v₆ v₇ → v₇ ∉ [v₀, v₁, v₂, v₃, v₄, v₅, v₆] →
    ∀ v₈, petersenGraph.Adj v₇ v₈ → v₈ ∉ [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] →
    ∀ v₉, petersenGraph.Adj v₈ v₉ → v₉ ∉ [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈] →
    ¬petersenGraph.Adj v₉ v₀ := by
  dsimp only
  let v₀ : {s : Finset (Fin 5) | s.card = 2} := ⟨{0, 1}, by decide⟩
  -- Boolean equalities separate the quantifiers so that each decidable instance is small.
  have h : (decide (∀ v₁, (if petersenGraph.Adj v₀ v₁ then
      decide (∀ v₂, (if petersenGraph.Adj v₁ v₂ ∧
        v₂ ∉ [v₀, v₁] then
        decide (∀ v₃, (if petersenGraph.Adj v₂ v₃ ∧
          v₃ ∉ [v₀, v₁, v₂] then
          decide (∀ v₄, (if petersenGraph.Adj v₃ v₄ ∧
            v₄ ∉ [v₀, v₁, v₂, v₃] then
            decide (∀ v₅, (if petersenGraph.Adj v₄ v₅ ∧
              v₅ ∉ [v₀, v₁, v₂, v₃, v₄] then
              decide (∀ v₆, (if petersenGraph.Adj v₅ v₆ ∧
                v₆ ∉ [v₀, v₁, v₂, v₃, v₄, v₅] then
                decide (∀ v₇, (if petersenGraph.Adj v₆ v₇ ∧
                  v₇ ∉ [v₀, v₁, v₂, v₃, v₄, v₅, v₆] then
                  decide (∀ v₈, (if petersenGraph.Adj v₇ v₈ ∧
                    v₈ ∉ [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] then
                    decide (∀ v₉, (if petersenGraph.Adj v₈ v₉ ∧
                      v₉ ∉ [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈] then
                      decide (¬petersenGraph.Adj v₉ v₀)
                    else true) = true)
                  else true) = true)
                else true) = true)
              else true) = true)
            else true) = true)
          else true) = true)
        else true) = true)
      else true) = true)
    else true) = true)) = true := by decide
  simpa only [decide_eq_true_eq, ite_eq_right_iff, and_imp] using h

/-- The Petersen graph is not Hamiltonian (Bondy–Murty, p. 54). -/
@[simp]
theorem not_isHamiltonian_petersenGraph : ¬petersenGraph.IsHamiltonian := by
  have : Nontrivial {s : Finset (Fin 5) | s.card = 2} :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [petersenGraph_card.1]; decide)
  intro hG
  obtain ⟨p, hp⟩ := hG.exists_isHamiltonianCycle ⟨{0, 1}, by decide⟩
  have hlen : p.length = 10 := hp.length_eq.trans petersenGraph_card.1
  have hadj (i : ℕ) (hi : i < 10) : petersenGraph.Adj (p.getVert i) (p.getVert (i + 1)) :=
    p.adj_getVert_succ (by omega)
  have hne {i j : ℕ} (hi : i < 10) (hj : j < 10) (hij : i ≠ j) :
      p.getVert i ≠ p.getVert j := fun heq =>
    hij (hp.isCycle.getVert_injOn' (by simpa only [Set.mem_Iio, hlen] using hi)
      (by simpa only [Set.mem_Iio, hlen] using hj) heq)
  have hne₀ {i : ℕ} (hi : i < 10) (hpos : i ≠ 0) :
      p.getVert i ≠ ⟨{0, 1}, by decide⟩ := by
    simpa only [Walk.getVert_zero] using hne hi (by decide) hpos
  have hclose : petersenGraph.Adj (p.getVert 9) ⟨{0, 1}, by decide⟩ := by
    simpa only [Nat.reduceAdd, ← hlen, Walk.getVert_length] using hadj 9 (by decide)
  refine no_ten_cycle_at_zero_one (p.getVert 1) ?_
    (p.getVert 2) ?_ ?_ (p.getVert 3) ?_ ?_ (p.getVert 4) ?_ ?_
    (p.getVert 5) ?_ ?_ (p.getVert 6) ?_ ?_ (p.getVert 7) ?_ ?_
    (p.getVert 8) ?_ ?_ (p.getVert 9) ?_ ?_ hclose
  · simpa only [Walk.getVert_zero] using hadj 0 (by decide)
  all_goals
    first
    | exact hadj _ (by decide)
    | (simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
       repeat' constructor
       all_goals first | exact hne (by decide) (by decide) (by decide)
                       | exact hne₀ (by decide) (by decide))

end TauCeti
