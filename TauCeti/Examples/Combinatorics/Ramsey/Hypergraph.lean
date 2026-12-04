/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Ramsey.SmallValues
import TauCeti.Combinatorics.Ramsey.UniformityOne
import TauCeti.Combinatorics.Ramsey.UniformityTwo

/-!
# Regression examples: hypergraph Ramsey numbers in small uniformities

These examples compute hypergraph Ramsey numbers from a downstream module, through public
statements only:

* uniformity `0`: colouring the one empty subset chooses a colour, so the number is the largest
  demand, and `0` with no colours;
* uniformity `1`: colourings of the points, where the number is `1 + ∑ₖ (f k - 1)` when every
  demand is positive (so `1` with no colours), and `0` when some demand is `0`;
* uniformity `2`: the graph Ramsey numbers, such as `R(3, 3) = 6`, and `2` with no colours;
* uniformity `3`: a demand smaller than the uniformity is met by every set of that size, so the
  demands `(2, 5)` and `(2, 4, 4)` give `2` and `(1, 4)` gives `1`; the demands `(3, 3)` give `3`
  (the one triple of a three-element set has some colour), and `(4, 3)` give `4`.
-/

open Finset TauCeti

/-! ### Uniformity zero -/

-- The number is the largest demand.
example : hypergraphRamseyNumber 0 ![2, 5] = 5 := by
  rw [hypergraphRamseyNumber_zero_uniformity]
  decide

example : hypergraphRamseyNumber 0 ![3, 3, 1] = 3 := by
  rw [hypergraphRamseyNumber_zero_uniformity]
  decide

-- With no colours it is `0`.
example (f : Fin 0 → ℕ) : hypergraphRamseyNumber 0 f = 0 :=
  hypergraphRamseyNumber_of_isEmpty 0 f

/-! ### Uniformity one -/

-- The pigeonhole numbers `1 + ∑ₖ (f k - 1)`.
example : hypergraphRamseyNumber 1 ![2, 3] = 4 := by
  rw [hypergraphRamseyNumber_one_uniformity (by decide)]
  decide

example : hypergraphRamseyNumber 1 ![3, 3, 3] = 7 := by
  rw [hypergraphRamseyNumber_one_uniformity (by decide)]
  decide

example : hypergraphRamseyNumber 1 ![1, 5] = 5 := by
  rw [hypergraphRamseyNumber_one_uniformity (by decide)]
  decide

-- With no colours the formula gives `1`, the uniformity.
example (f : Fin 0 → ℕ) : hypergraphRamseyNumber 1 f = 1 := by
  rw [hypergraphRamseyNumber_one_uniformity (fun k ↦ k.elim0)]
  simp

-- A zero demand makes the number `0`.
example : hypergraphRamseyNumber 1 ![0, 3] = 0 :=
  hypergraphRamseyNumber_of_eq_zero one_pos (k := 0) rfl

/-! ### Uniformity two -/

-- The graph Ramsey numbers.
example : hypergraphRamseyNumber 2 ![3, 3] = 6 := by
  simp

example : hypergraphRamseyNumber 2 ![3, 4] = 9 := by
  simp

example : hypergraphRamseyNumber 2 ![2, 5] = 5 := by
  simp

-- With no colours both numbers are `2`.
example (f : Fin 0 → ℕ) : hypergraphRamseyNumber 2 f = ramseyNumber f := by
  rw [hypergraphRamseyNumber_of_isEmpty, ramseyNumber_of_isEmpty]

/-! ### Uniformity three -/

-- A demand below the uniformity is met by every set of that size.
example : hypergraphRamseyNumber 3 ![2, 5] = 2 := by
  refine le_antisymm (HypergraphRamseyProp.hypergraphRamseyNumber_le <|
    hypergraphRamseyProp_of_lt_uniformity (k := 0) (by decide) (by decide))
    (Nat.not_lt.1 fun h ↦ ?_)
  obtain ⟨k, S, hS, -⟩ := hypergraphRamseyProp_iff_forall.1
    (hypergraphRamseyProp_iff.2 (Nat.le_of_lt_succ h)) fun _ ↦ 0
  have := S.card_le_univ
  fin_cases k <;> simp_all

example : hypergraphRamseyNumber 3 ![2, 4, 4] = 2 := by
  refine le_antisymm (HypergraphRamseyProp.hypergraphRamseyNumber_le <|
    hypergraphRamseyProp_of_lt_uniformity (k := 0) (by decide) (by decide))
    (Nat.not_lt.1 fun h ↦ ?_)
  obtain ⟨k, S, hS, -⟩ := hypergraphRamseyProp_iff_forall.1
    (hypergraphRamseyProp_iff.2 (Nat.le_of_lt_succ h)) fun _ ↦ 0
  have := S.card_le_univ
  fin_cases k <;> simp_all

example : hypergraphRamseyNumber 3 ![1, 4] = 1 := by
  refine le_antisymm (HypergraphRamseyProp.hypergraphRamseyNumber_le <|
    hypergraphRamseyProp_of_lt_uniformity (k := 0) (by decide) (by decide))
    (Nat.not_lt.1 fun h ↦ ?_)
  obtain ⟨k, S, hS, -⟩ := hypergraphRamseyProp_iff_forall.1
    (hypergraphRamseyProp_iff.2 (Nat.le_of_lt_succ h)) fun _ ↦ 0
  have := S.card_le_univ
  fin_cases k <;> simp_all

-- The demands `(3, 3)` give `3`: on three elements the one triple has some colour, and two
-- elements have no three-element set.
example : hypergraphRamseyNumber 3 ![3, 3] = 3 := by
  refine le_antisymm (HypergraphRamseyProp.hypergraphRamseyNumber_le <|
    hypergraphRamseyProp_iff_forall.2 fun c ↦ ?_)
    (Nat.not_lt.1 fun h ↦ ?_)
  · refine ⟨c ⟨univ, by simp⟩, univ, ?_, fun t ht _ ↦ ?_⟩
    · generalize c ⟨univ, _⟩ = k
      fin_cases k <;> simp
    obtain rfl : t = univ := eq_univ_of_card t (by simpa using ht)
    rfl
  · obtain ⟨k, S, hS, -⟩ := hypergraphRamseyProp_iff_forall.1
      (hypergraphRamseyProp_iff.2 (Nat.le_of_lt_succ h)) fun _ ↦ 0
    have := S.card_le_univ
    fin_cases k <;> simp_all

-- The demands `(4, 3)` give `4`: on four elements, either some triple has colour `1` or every
-- triple has colour `0`; on three elements, colouring the one triple `0` leaves no set of four
-- elements and no triple of colour `1`.
example : hypergraphRamseyNumber 3 ![4, 3] = 4 := by
  refine le_antisymm (HypergraphRamseyProp.hypergraphRamseyNumber_le <|
    hypergraphRamseyProp_iff_forall.2 fun c ↦ ?_)
    (Nat.not_lt.1 fun h ↦ ?_)
  · by_cases h1 : ∃ t : {t : Finset (Fin 4) // #t = 3}, c t = 1
    · obtain ⟨t, ht⟩ := h1
      refine ⟨1, t, by simpa using t.property, fun u hu hut ↦ ?_⟩
      obtain rfl : u = t := eq_of_subset_of_card_le hut (by rw [hu, t.property])
      exact ht
    · push Not at h1
      refine ⟨0, univ, by simp, fun t ht _ ↦ ?_⟩
      have := h1 ⟨t, ht⟩
      generalize c ⟨t, ht⟩ = k at this
      fin_cases k <;> simp_all
  · obtain ⟨k, S, hS, hc⟩ := hypergraphRamseyProp_iff_forall.1
      (hypergraphRamseyProp_iff.2 (Nat.le_of_lt_succ h)) fun _ ↦ 0
    have := S.card_le_univ
    fin_cases k
    · simp_all
    · obtain rfl : S = univ := eq_univ_of_card S (by simpa using hS)
      simpa using hc univ (by simp) subset_rfl
