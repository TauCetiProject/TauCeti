/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.Sidon.Bose
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Examples of Bose's Sidon sets

Bose's set `TauCeti.boseSet k θ` is computed for the two smallest fields:

* over `ZMod 2`, a root `θ` of `X² + X + 1` has order `3`, and its Bose set is `{1, 2}` modulo `3`;
* over `ZMod 3`, a root `θ` of `X² + X - 1` has order `8`, and its Bose set is `{1, 6, 7}` modulo
  `8`. Each residue other than `0` and `4` is the difference of exactly one ordered pair of its
  elements, and `4`, the only nonzero multiple of `q + 1 = 4`, is the difference of none.

Both statements hold for a root in any domain containing the prime field, and such roots exist in
the algebraic closure. The order hypothesis of `TauCeti.boseSet_spec` is
needed: for `θ = 1` every exponent qualifies, and the Bose set over `ZMod 2` is not a Sidon set,
as `0 + 2 = 1 + 1` modulo `3`.

## References

* K. O'Bryant, *A complete annotated bibliography of work related to Sidon sequences*, Electron.
  J. Combin., Dynamic Survey DS11 (2004), §3.3 and the annotation of Bose (1942).
-/

public section

open Finset Polynomial

namespace TauCeti

/-- Over `ZMod 2`, a root `θ` of `X² + X + 1` has order `3`, and its Bose set is `{1, 2}`:
`θ¹ = θ + 0` and `θ² = θ + 1`. -/
example {L : Type*} [CommRing L] [IsDomain L] [Algebra (ZMod 2) L] {θ : L}
    (hθ : θ ^ 2 + θ + 1 = 0) : orderOf θ = 3 ∧ boseSet (ZMod 2) θ = {1, 2} := by
  have h2 : (2 : L) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) L) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hord : orderOf θ = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine orderOf_eq_prime (by linear_combination (θ - 1) * hθ) ?_
    rintro rfl
    exact one_ne_zero (by linear_combination hθ - h2)
  have hn : Nat.card (ZMod 2) ^ 2 - 1 = 3 := by simp
  refine ⟨hord, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro x hx
    rw [mem_insert, mem_singleton] at hx
    rw [mem_boseSet]
    rcases hx with rfl | rfl
    · exact ⟨1, by rw [hn]; norm_num, ⟨0, by simp⟩, Nat.cast_one⟩
    · exact ⟨2, by rw [hn]; norm_num, ⟨1, by rw [map_one]; linear_combination -hθ + (θ + 1) * h2⟩,
        Nat.cast_ofNat⟩
  · rw [card_boseSet (hord.trans hn.symm), card_pair (by rw [hn]; decide)]
    simp

/-- `X² + X + 1` has a root in the algebraic closure of `ZMod 2`. -/
example : ∃ θ : AlgebraicClosure (ZMod 2), θ ^ 2 + θ + 1 = 0 := by
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root (X ^ 2 + X + 1 : (AlgebraicClosure (ZMod 2))[X])
    (by rw [show (X ^ 2 + X + 1 : (AlgebraicClosure (ZMod 2))[X]).degree = 2 by
      compute_degree!]; decide)
  exact ⟨θ, by simpa using hθ⟩

/-- Over `ZMod 3`, a root `θ` of `X² + X - 1` has order `8`, and its Bose set is `{1, 6, 7}`:
`θ⁴ = -1`, `θ⁶ = θ - 1` and `θ⁷ = θ + 1`. The differences of its distinct elements are
`1, 2, 3, 5, 6, 7`, each once, and never `4`. -/
example {L : Type*} [CommRing L] [IsDomain L] [Algebra (ZMod 3) L] {θ : L}
    (hθ : θ ^ 2 + θ - 1 = 0) :
    orderOf θ = 8 ∧ boseSet (ZMod 3) θ = {1, 6, 7} ∧
      ∀ g, #((boseSet (ZMod 3) θ).offDiag.filter fun p => p.1 - p.2 = g) =
        if g = 0 ∨ g = 4 then 0 else 1 := by
  have h3 : (3 : L) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) L) 3, show (3 : ZMod 3) = 0 from rfl, map_zero]
  have h4 : θ ^ 4 = -1 := by linear_combination (θ ^ 2 - θ + 2) * hθ + (1 - θ) * h3
  have hord : orderOf θ = 8 := by
    refine orderOf_eq_prime_pow (p := 2) (n := 2) (fun h => (one_ne_zero : (1 : L) ≠ 0) ?_) ?_
    · linear_combination h + h3 - h4
    · linear_combination (θ ^ 4 - 1) * h4
  have hn : Nat.card (ZMod 3) ^ 2 - 1 = 8 := by simp
  have hset : boseSet (ZMod 3) θ = {1, 6, 7} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_boseSet]
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, by rw [hn]; norm_num, ⟨0, by simp⟩, Nat.cast_one⟩
      · exact ⟨6, by rw [hn]; norm_num, ⟨(-1 : ZMod 3), by
          rw [map_neg, map_one]; linear_combination -θ ^ 2 * h4 + hθ⟩, Nat.cast_ofNat⟩
      · exact ⟨7, by rw [hn]; norm_num, ⟨1, by
          rw [map_one]; linear_combination -θ ^ 3 * h4 - (1 - θ) * hθ + θ * h3⟩, Nat.cast_ofNat⟩
    · rw [card_boseSet (hord.trans hn.symm), Nat.card_zmod]
      -- `decide` cannot evaluate `Nat.card` inside the `ZMod` index, and rewriting the index
      -- directly hits motive errors, so replace it by a variable and substitute its value.
      generalize Nat.card (ZMod 3) ^ 2 - 1 = N at hn
      subst hn
      decide
  refine ⟨hord, hset, ?_⟩
  rw [hset]
  generalize Nat.card (ZMod 3) ^ 2 - 1 = N at hn
  subst hn
  decide

/-- `X² + X - 1` has a root in the algebraic closure of `ZMod 3`. -/
example : ∃ θ : AlgebraicClosure (ZMod 3), θ ^ 2 + θ - 1 = 0 := by
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root (X ^ 2 + X - 1 : (AlgebraicClosure (ZMod 3))[X])
    (by rw [show (X ^ 2 + X - 1 : (AlgebraicClosure (ZMod 3))[X]).degree = 2 by
      compute_degree!]; decide)
  exact ⟨θ, by simpa using hθ⟩

/-- Without the order hypothesis Bose's set need not be a Sidon set: for `θ = 1` over `ZMod 2`
every exponent qualifies, and `0 + 2 = 1 + 1` modulo `3`. -/
example {L : Type*} [Ring L] [Algebra (ZMod 2) L] : ¬ (boseSet (ZMod 2) (1 : L)).IsSidon := by
  have hn : Nat.card (ZMod 2) ^ 2 - 1 = 3 := by simp
  have hmem (i : ℕ) (hi : i < 3) :
      (i : ZMod (Nat.card (ZMod 2) ^ 2 - 1)) ∈ boseSet (ZMod 2) (1 : L) :=
    (mem_boseSet (ZMod 2)).2 ⟨i, hn ▸ hi, ⟨0, by simp⟩, rfl⟩
  intro h
  have := h.eq_and_eq_or_eq_and_eq (hmem 0 (by norm_num)) (hmem 2 (by norm_num))
    (hmem 1 (by norm_num)) (hmem 1 (by norm_num)) (by norm_num)
  generalize Nat.card (ZMod 2) ^ 2 - 1 = N at hn this
  subst hn
  exact absurd this (by decide)

end TauCeti
