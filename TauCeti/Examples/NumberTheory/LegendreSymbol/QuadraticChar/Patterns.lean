/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Examples.Combinatorics.SimpleGraph.Paley.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Patterns

/-!
# Examples of prescribed quadratic-character patterns

Let `N` be the number of points `x ∉ A` of a finite field with `q` elements at which the quadratic
character of `x - a` is a prescribed sign for every `a ∈ A`. In odd characteristic
`|2 ^ #A * N - q|` is at most `TauCeti.quadraticPatternError q #A`.

* With no signs `N = q`, and with one sign the error `1` is attained in every field of odd
  characteristic.
* With two signs the error `5` is attained in every field with `q ≡ 1 (mod 4)` elements, by the
  common neighbours of two adjacent vertices of the Paley graph.
* With three signs the error `2 √q + 15` is attained for `q = 25`, where it equals `q`.
* The bound can fail if a prescribed value is `0` (one point over `𝔽₅`) and in characteristic two
  (the sign `-1` over `𝔽₄`), so both hypotheses are needed.
-/

open Finset TauCeti TauCeti.PaleyExample

namespace TauCeti.QuadraticPatternExample

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

-- With no signs every point counts.
example (ε : F → ℤ) :
    #{x : F | x ∉ (∅ : Finset F) ∧ ∀ a ∈ (∅ : Finset F), quadraticChar F (x - a) = ε a} =
      Nat.card F := by
  simp

-- With one sign the error is exactly `1`: it is at most `1`, and `q` is odd.
example (hF : ringChar F ≠ 2) (a : F) (ε : F → ℤ) (hε : ε a = 1 ∨ ε a = -1) :
    |2 * (#{x | x ≠ a ∧ quadraticChar F (x - a) = ε a} : ℤ) - Nat.card F| = 1 := by
  have h := abs_two_pow_mul_card_filter_quadraticChar_eq_sub_le_quadraticPatternError hF {a} ε
    (by simpa using hε)
  simp only [card_singleton, pow_one, mem_singleton, forall_eq, quadraticPatternError_one] at h
  have h' : |2 * (#{x | x ≠ a ∧ quadraticChar F (x - a) = ε a} : ℤ) - Nat.card F| ≤ 1 := by
    exact_mod_cast h
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  rw [Nat.card_eq_fintype_card] at h' ⊢
  rw [abs_le] at h'
  rw [abs_eq zero_le_one]
  omega

section Paley

attribute [local instance] Fintype.ofFinite

-- With two signs the error `5` is attained for every `q ≡ 1 (mod 4)`: two adjacent vertices of the
-- Paley graph have `(q - 5)/4` common neighbours.
example {K : Type*} [Field K] [Finite K] [DecidableEq K] (hF : Nat.card K % 4 = 1) {a b : K}
    (hab : (paleyGraph K).Adj a b) :
    |4 * (#{x | x ∉ ({a, b} : Finset K) ∧
        ∀ c ∈ ({a, b} : Finset K), quadraticChar K (x - c) = 1} : ℤ) - Nat.card K| =
      5 := by
  have hsq := (FiniteField.isSquare_neg_one_iff_natCard (K := K)).mpr (by omega)
  have hN : #{x | x ∉ ({a, b} : Finset K) ∧
      ∀ c ∈ ({a, b} : Finset K), quadraticChar K (x - c) = 1} = (Nat.card K - 5) / 4 := by
    have hcard := (paleyGraph_isSRGWith hF).of_adj a b hab
    rw [← Nat.card_eq_fintype_card] at hcard
    refine (Nat.subtype_card _ fun x ↦ ?_).symm.trans hcard
    have h (c : K) : (paleyGraph K).Adj c x ↔ quadraticChar K (x - c) = 1 := by
      rw [SimpleGraph.adj_comm]
      exact paleyGraph_adj_iff_quadraticChar_eq_one hsq
    simp only [mem_filter_univ, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
      SimpleGraph.mem_commonNeighbors, h, and_iff_right_iff_imp]
    rintro ⟨ha, hb⟩ (rfl | rfl)
    · simp at ha
    · simp at hb
  have : 1 < Nat.card K := Finite.one_lt_card
  rw [hN, abs_eq (by norm_num)]
  omega

end Paley

-- With three signs the error is attained for `q = 25`: no `x` has `x`, `x - 1` and
-- `x - (3 + 2 √2)` all nonzero squares, and the error is `2 · 5 + 15 = 25`.
example :
    |(2 : ℝ) ^ 3 * #{x : F25 | x ∉ ({0, 1, ⟨3, 2⟩} : Finset F25) ∧
        ∀ a ∈ ({0, 1, ⟨3, 2⟩} : Finset F25), quadraticChar F25 (x - a) = 1} - Nat.card F25| =
      quadraticPatternError (Nat.card F25) 3 := by
  have h0 : #{x : F25 | x ∉ ({0, 1, ⟨3, 2⟩} : Finset F25) ∧
      ∀ a ∈ ({0, 1, ⟨3, 2⟩} : Finset F25), quadraticChar F25 (x - a) = 1} = 0 := by
    simp only [card_eq_zero, filter_eq_empty_iff, quadraticChar_apply, quadraticCharFun]
    decide +kernel
  have hq : √(25 : ℝ) = 5 := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h0, quadraticPatternError_three, Nat.card_eq_fintype_card, card_F25]
  norm_num [hq]

-- The prescribed values must be signs: the value `0` occurs at no point `x ≠ 0`, and the bound
-- fails over `𝔽₅`.
example :
    ¬|(2 : ℝ) ^ 1 * #{x : ZMod 5 | x ∉ ({0} : Finset (ZMod 5)) ∧
        ∀ a ∈ ({0} : Finset (ZMod 5)), quadraticChar (ZMod 5) (x - a) = 0} -
          Nat.card (ZMod 5)| ≤ quadraticPatternError (Nat.card (ZMod 5)) 1 := by
  have h0 : #{x : ZMod 5 | x ∉ ({0} : Finset (ZMod 5)) ∧
      ∀ a ∈ ({0} : Finset (ZMod 5)), quadraticChar (ZMod 5) (x - a) = 0} = 0 := by
    simp [quadraticChar_eq_zero_iff, -quadraticChar_apply]
  rw [h0]
  norm_num

-- Odd characteristic is needed: over `𝔽₄` every element is a square, so the sign `-1` does not
-- occur, and the bound fails.
example [Fintype (GaloisField 2 2)] [DecidableEq (GaloisField 2 2)] :
    ¬|(2 : ℝ) ^ 1 * #{x : GaloisField 2 2 | x ∉ ({0} : Finset (GaloisField 2 2)) ∧
        ∀ a ∈ ({0} : Finset (GaloisField 2 2)), quadraticChar (GaloisField 2 2) (x - a) = -1} -
          Nat.card (GaloisField 2 2)| ≤ quadraticPatternError (Nat.card (GaloisField 2 2)) 1 := by
  have h0 : #{x : GaloisField 2 2 | x ∉ ({0} : Finset (GaloisField 2 2)) ∧
      ∀ a ∈ ({0} : Finset (GaloisField 2 2)),
        quadraticChar (GaloisField 2 2) (x - a) = -1} = 0 := by
    simp [quadraticChar_neg_one_iff_not_isSquare, isSquare_of_charTwo', -quadraticChar_apply]
  rw [h0, GaloisField.card 2 2 two_ne_zero]
  norm_num

end TauCeti.QuadraticPatternExample
