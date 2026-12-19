/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Computability.TypeTwo.PrefixSearch

/-!
# Regression examples: the prefix-search program

Relative to the zero advice the prefix-search program diverges on every input and every stream.
When the advice entries along the prefixes of `x` are `0` at length `0`, `5` at length `1` and `7`
at length `2`, the program returns `4`: the shortest successful prefix wins, so the value comes from
the entry at length `1`, not from the later positive entry at length `2`.
-/

open TauCeti.Oracle.Single TauCeti.TypeTwo

-- Relative to the zero advice the program diverges everywhere.
example : ∃ e : Code, ∀ x n, Code.eval (join (fun _ => 0) x : ℕ →. ℕ) e n = Part.none := by
  obtain ⟨e, -, he⟩ := exists_prefixSearch
  exact ⟨e, fun x n => he _ x n fun _ => rfl⟩

-- The shortest successful prefix wins: with entries `0`, `5` and `7` at the prefixes of lengths
-- `0`, `1` and `2`, the program returns `5 - 1`.
example : ∃ e : Code, ∀ (x : ℕ → ℕ) n,
    Code.eval (join (fun k => if k = Nat.pair n (prefixCode x 1) then 5
      else if k = Nat.pair n (prefixCode x 2) then 7 else 0) x : ℕ →. ℕ) e n = Part.some 4 := by
  obtain ⟨e, he, -⟩ := exists_prefixSearch
  refine ⟨e, fun x n => ?_⟩
  -- prefixes of different lengths have different codes, hence different addresses
  have hne {i j : ℕ} (hij : i ≠ j) : Nat.pair n (prefixCode x i) ≠ Nat.pair n (prefixCode x j) :=
    fun h => hij (eq_and_mem_cylinder_of_prefixCode_eq (Nat.pair_eq_pair.1 h).2).1
  have := he (fun k => if k = Nat.pair n (prefixCode x 1) then 5
    else if k = Nat.pair n (prefixCode x 2) then 7 else 0) x n 1 (by simp) fun i hi => by
      obtain rfl : i = 0 := by omega
      simp [hne (i := 0) (j := 1) (by decide), hne (i := 0) (j := 2) (by decide)]
  simpa using this
