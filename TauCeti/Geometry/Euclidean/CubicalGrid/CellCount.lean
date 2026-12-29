/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Cell counts of a finite cubical grid

Subdividing each axis into `n` edges gives `n + 1` possible fixed coordinates.
Taking `n = 3 ^ j` gives the triadic grid `I(m, j)`.
-/

public section

namespace TauCeti.CubicalGrid

open Finset

/-- A `q`-cell in the product of `m` paths of length `n`. The chosen axes carry edges
indexed by their lower endpoints. The remaining axes carry vertices. -/
abbrev Cell (m n q : ℕ) :=
  Σ s : ↥(powersetCard q (univ : Finset (Fin m))),
    (↥s.val → Fin n) × (↥(s.valᶜ) → Fin (n + 1))

/-- Count cells by choosing the varying axes, their edges and the fixed vertices. -/
theorem card_cell (m n q : ℕ) :
    Fintype.card (Cell m n q) = m.choose q * n ^ q * (n + 1) ^ (m - q) := by
  rw [Fintype.card_sigma, mul_assoc]
  calc
    _ = ∑ _s : ↥(powersetCard q (univ : Finset (Fin m))), n ^ q * (n + 1) ^ (m - q) := by
      refine sum_congr rfl fun s _ ↦ ?_
      simp [(mem_powersetCard.mp s.property).2]
    _ = _ := by simp [card_powersetCard]

/-- The alternating cell count of every finite rectangular grid with equal axis lengths
is one, including the single vertex when the paths have length zero. -/
theorem alternating_sum_card_cell (m n : ℕ) :
    ∑ q ∈ range (m + 1), (-1 : ℤ) ^ q * Fintype.card (Cell m n q) = 1 := by
  calc
    _ = (-(n : ℤ) + (n + 1)) ^ m := by
      rw [add_pow]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [card_cell, neg_pow (n : ℤ)]
      push_cast
      simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = 1 := by simp

end TauCeti.CubicalGrid
