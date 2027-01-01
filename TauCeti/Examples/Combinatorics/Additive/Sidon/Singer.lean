/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.Sidon.Singer
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Examples of Singer's perfect difference sets

Singer's set `TauCeti.singerSet k θ` is computed for the two smallest fields:

* over `ZMod 2`, a root `θ` of `X³ + X + 1` has order `7`, and its Singer set is `{0, 1, 3}`
  modulo `7`, whose translates are the lines of the Fano plane;
* over `ZMod 3`, a root `θ` of `X³ - X + 1` has order `26`, and its Singer set is `{0, 1, 3, 9}`
  modulo `13`.

Both statements hold for a root in any field containing the prime field, and such roots exist in
the algebraic closure. By `TauCeti.singerSet_spec` both sets are perfect difference sets. The
order hypothesis is needed: for `θ = 1` every exponent qualifies, and over `ZMod 2` the Singer
set has all `7` residues instead of `3`.

## References

* K. O'Bryant, *A complete annotated bibliography of work related to Sidon sequences*, Electron.
  J. Combin., Dynamic Survey DS11 (2004), §3.4 and the annotation of Singer (1938).
-/

public section

open Finset Polynomial

namespace TauCeti

/-- Over `ZMod 2`, a root `θ` of `X³ + X + 1` has order `7`, and its Singer set is `{0, 1, 3}`:
`θ¹ = θ + 0` and `θ³ = θ + 1`. -/
example {L : Type*} [Field L] [Algebra (ZMod 2) L] {θ : L} (hθ : θ ^ 3 + θ + 1 = 0) :
    orderOf θ = 7 ∧ singerSet (ZMod 2) θ = {0, 1, 3} := by
  have h2 : (2 : L) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) L) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hord : orderOf θ = 7 := by
    have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    refine orderOf_eq_prime ?_ ?_
    · linear_combination (θ ^ 4 - θ ^ 2 - θ + 1) * hθ + (θ ^ 2 - 1) * h2
    · rintro rfl
      exact one_ne_zero (by linear_combination hθ - h2)
  have hn : Nat.card (ZMod 2) ^ 3 - 1 = 7 := by simp
  have hm : Nat.card (ZMod 2) ^ 2 + Nat.card (ZMod 2) + 1 = 7 := by simp
  refine ⟨hord, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_singerSet]
    rcases hx with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨1, by rw [hn]; norm_num, ⟨0, by simp⟩, Nat.cast_one⟩
    · exact .inr ⟨3, by rw [hn]; norm_num, ⟨1, by
        rw [map_one]; linear_combination -hθ + (θ + 1) * h2⟩, Nat.cast_ofNat⟩
  · rw [card_singerSet (hord.trans hn.symm), Nat.card_zmod]
    generalize Nat.card (ZMod 2) ^ 2 + Nat.card (ZMod 2) + 1 = N at hm
    subst hm
    decide

/-- `X³ + X + 1` has a root in the algebraic closure of `ZMod 2`. -/
example : ∃ θ : AlgebraicClosure (ZMod 2), θ ^ 3 + θ + 1 = 0 := by
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root (X ^ 3 + X + 1 : (AlgebraicClosure (ZMod 2))[X])
    (by rw [show (X ^ 3 + X + 1 : (AlgebraicClosure (ZMod 2))[X]).degree = 3 by
      compute_degree!]; decide)
  exact ⟨θ, by simpa using hθ⟩

/-- Over `ZMod 3`, a root `θ` of `X³ - X + 1` has order `26`, and its Singer set is
`{0, 1, 3, 9}`: `θ³ = θ - 1`, `θ⁹ = θ + 1` and `θ¹³ = -1`. -/
example {L : Type*} [Field L] [Algebra (ZMod 3) L] {θ : L} (hθ : θ ^ 3 - θ + 1 = 0) :
    orderOf θ = 26 ∧ singerSet (ZMod 3) θ = {0, 1, 3, 9} := by
  have h3 : (3 : L) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) L) 3, show (3 : ZMod 3) = 0 from rfl, map_zero]
  have h9 : θ ^ 9 = θ + 1 := by
    linear_combination (θ ^ 6 + θ ^ 4 - θ ^ 3 + θ ^ 2 - 2 * θ + 2) * hθ + (θ - θ ^ 2 - 1) * h3
  have h13 : θ ^ 13 = -1 := by
    linear_combination (θ ^ 10 + θ ^ 8 - θ ^ 7 + θ ^ 6 - 2 * θ ^ 5 + 2 * θ ^ 4 - 3 * θ ^ 3 +
      4 * θ ^ 2 - 5 * θ + 7) * hθ + (4 * θ - 3 * θ ^ 2 - 2) * h3
  -- The order divides `26`, and it is not `1`, `2` or `13`.
  have hord : orderOf θ = 26 := by
    have hdvd : orderOf θ ∈ Nat.divisors 26 :=
      Nat.mem_divisors.2 ⟨orderOf_dvd_of_pow_eq_one (by linear_combination (θ ^ 13 - 1) * h13),
        by norm_num⟩
    rw [show Nat.divisors 26 = {1, 2, 13, 26} by decide] at hdvd
    simp only [mem_insert, mem_singleton] at hdvd
    rcases hdvd with h | h | h | h
    · rw [orderOf_eq_one_iff] at h
      subst h
      exact absurd hθ (by norm_num)
    · have := pow_orderOf_eq_one θ
      rw [h] at this
      exact absurd (by linear_combination hθ - θ * this : (1 : L) = 0) one_ne_zero
    · have := pow_orderOf_eq_one θ
      rw [h, h13] at this
      exact absurd (by linear_combination h3 + this : (1 : L) = 0) one_ne_zero
    · exact h
  have hn : Nat.card (ZMod 3) ^ 3 - 1 = 26 := by simp
  have hm : Nat.card (ZMod 3) ^ 2 + Nat.card (ZMod 3) + 1 = 13 := by simp
  refine ⟨hord, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_singerSet]
    rcases hx with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨1, by rw [hn]; norm_num, ⟨0, by simp⟩, Nat.cast_one⟩
    · exact .inr ⟨3, by rw [hn]; norm_num, ⟨(-1 : ZMod 3), by
        rw [map_neg, map_one]; linear_combination -hθ⟩, Nat.cast_ofNat⟩
    · exact .inr ⟨9, by rw [hn]; norm_num, ⟨1, by rw [map_one]; linear_combination -h9⟩,
        Nat.cast_ofNat⟩
  · rw [card_singerSet (hord.trans hn.symm), Nat.card_zmod]
    generalize Nat.card (ZMod 3) ^ 2 + Nat.card (ZMod 3) + 1 = N at hm
    subst hm
    decide

/-- `X³ - X + 1` has a root in the algebraic closure of `ZMod 3`. -/
example : ∃ θ : AlgebraicClosure (ZMod 3), θ ^ 3 - θ + 1 = 0 := by
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root (X ^ 3 - X + 1 : (AlgebraicClosure (ZMod 3))[X])
    (by rw [show (X ^ 3 - X + 1 : (AlgebraicClosure (ZMod 3))[X]).degree = 3 by
      compute_degree!]; decide)
  exact ⟨θ, by simpa using hθ⟩

/-- Without the order hypothesis Singer's set can be too large: for `θ = 1` over `ZMod 2` every
exponent qualifies, and the set has all `7` residues modulo `7` instead of `3`. -/
example {L : Type*} [Ring L] [Algebra (ZMod 2) L] : #(singerSet (ZMod 2) (1 : L)) = 7 := by
  have hm : Nat.card (ZMod 2) ^ 2 + Nat.card (ZMod 2) + 1 = 7 := by simp
  have : NeZero (Nat.card (ZMod 2) ^ 2 + Nat.card (ZMod 2) + 1) := ⟨by omega⟩
  rw [(eq_univ_iff_forall).2 fun x => (mem_singerSet (ZMod 2)).2 <|
    .inr ⟨x.val, by simpa [hm] using x.val_lt, ⟨0, by simp⟩, ZMod.natCast_zmod_val x⟩,
    card_univ, ZMod.card, hm]

end TauCeti
