/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Ramsey.Schur
import TauCeti.Combinatorics.Ramsey.Uniformity.Two

/-!
# Regression examples: Ramsey numbers with infinitely many colours

The finite Ramsey theorems `TauCeti.ramseyProp_iff_ramseyNumber_le` and
`TauCeti.hypergraphRamseyProp_iff`, and Schur's theorem with its Ramsey bound
`TauCeti.exists_add_eq_of_ramseyNumber_le`, assume finitely many colours. These examples check,
through public statements only, that the assumption cannot be dropped:

* with colours `ℕ` and every demand `3`, no number of vertices has the Ramsey property, since a
  colouring that gives distinct edges distinct colours has no monochromatic triangle; the Ramsey
  number, an infimum in `ℕ`, is then `0`, and the equivalence of the finite Ramsey theorem fails on
  two vertices;
* the same holds at every positive uniformity `m` with every demand `m + 1`, and in particular at
  uniformity one, where it says that points can be placed in infinitely many holes one at a time;
* with colours `ℕ` the hypothesis `R(3, 3, …) ≤ N + 1` of Schur's theorem holds for every `N`,
  while the identity colouring of `ℕ` has no positive `x`, `y` with `x`, `y`, `x + y` of one colour.
-/

open TauCeti

/-! ### Complete graphs -/

-- No number of vertices has the Ramsey property.
example (n : ℕ) : ¬RamseyProp (fun _ : ℕ ↦ 3) n :=
  not_ramseyProp_of_infinite (by simp) (by simpa using Set.infinite_univ)

-- The Ramsey number, an infimum in `ℕ`, is therefore `0`.
example : ramseyNumber (fun _ : ℕ ↦ 3) = 0 :=
  ramseyNumber_eq_zero_of_infinite (by simp) (by simpa using Set.infinite_univ)

-- The equivalence of the finite Ramsey theorem fails on two vertices.
example : ¬(RamseyProp (fun _ : ℕ ↦ 3) 2 ↔ ramseyNumber (fun _ : ℕ ↦ 3) ≤ 2) := by
  rw [ramseyNumber_eq_zero_of_infinite (by simp) (by simpa using Set.infinite_univ)]
  simpa using not_ramseyProp_of_infinite (f := fun _ : ℕ ↦ 3) (n := 2) (by simp)
    (by simpa using Set.infinite_univ)

-- Colours of demand `2` do not help, as long as infinitely many demands are at least `3`.
example (n : ℕ) : ¬RamseyProp (fun k : ℕ ↦ if Even k then 2 else 3) n := by
  refine not_ramseyProp_of_infinite (fun k ↦ by split_ifs <;> simp) ?_
  refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ ↦ 2 * i + 1)
    (fun i j hij ↦ by simpa using hij) fun i ↦ ?_
  simp

/-! ### Uniform hypergraphs -/

-- At every positive uniformity `m`, with every demand `m + 1`.
example (m n : ℕ) (hm : m ≠ 0) : ¬HypergraphRamseyProp m (fun _ : ℕ ↦ m + 1) n :=
  not_hypergraphRamseyProp_of_infinite hm (by simp) (by simpa using Set.infinite_univ)

example (m : ℕ) (hm : m ≠ 0) : hypergraphRamseyNumber m (fun _ : ℕ ↦ m + 1) = 0 :=
  hypergraphRamseyNumber_eq_zero_of_infinite hm (by simp) (by simpa using Set.infinite_univ)

-- The equivalence of the finite hypergraph Ramsey theorem fails on `m + 1` vertices.
example (m : ℕ) (hm : m ≠ 0) :
    ¬(HypergraphRamseyProp m (fun _ : ℕ ↦ m + 1) (m + 1) ↔
      hypergraphRamseyNumber m (fun _ : ℕ ↦ m + 1) ≤ m + 1) := by
  rw [hypergraphRamseyNumber_eq_zero_of_infinite hm (by simp) (by simpa using Set.infinite_univ)]
  simpa using not_hypergraphRamseyProp_of_infinite (f := fun _ : ℕ ↦ m + 1) (n := m + 1) hm
    (by simp) (by simpa using Set.infinite_univ)

-- Uniformity one: the pigeonhole principle fails with infinitely many holes.
example (n : ℕ) : ¬HypergraphRamseyProp 1 (fun _ : ℕ ↦ 2) n :=
  not_hypergraphRamseyProp_of_infinite one_ne_zero (by simp) (by simpa using Set.infinite_univ)

-- Positive uniformity is needed: at uniformity zero the property only asks every demand to fit.
example : HypergraphRamseyProp 0 (fun _ : ℕ ↦ 1) 1 := by
  simp

/-! ### Schur's theorem -/

-- With colours `ℕ` the hypothesis of Schur's theorem with the Ramsey bound holds for every `N`,
-- and its conclusion fails for the identity colouring.
example (N : ℕ) : ramseyNumber (fun _ : ℕ ↦ 3) ≤ N + 1 ∧
    ¬∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧ id x = id y ∧ id (x + y) = id x := by
  rw [ramseyNumber_eq_zero_of_infinite (by simp) (by simpa using Set.infinite_univ)]
  refine ⟨Nat.zero_le _, ?_⟩
  rintro ⟨x, y, -, hy, -, -, hxy⟩
  simp only [id_eq] at hxy
  omega
