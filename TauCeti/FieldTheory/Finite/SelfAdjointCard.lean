/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Self-adjoint subfield of a field with an involution moving `√(-1)`

Let `k` be a field equipped with a ring involution (`[StarRing k]`) that moves a square root `i` of
`-1` (`i * i = -1`, `star i ≠ i`). Then `star i = -i`, `2 ≠ 0` in `k`, and:

* `TauCeti.selfAdjointProdEquiv`: `(x, y) ↦ (x - i * y) / 2` is a bijection
  `selfAdjoint k × selfAdjoint k ≃ k`.
* `TauCeti.natCard_selfAdjoint_sq`: `Nat.card (selfAdjoint k) ^ 2 = Nat.card k`.
* `TauCeti.not_isSquare_neg_one_selfAdjoint`: `-1` is not a square in `selfAdjoint k`.
* `TauCeti.FiniteField.natCard_selfAdjoint_mod_four`: when `k` is finite,
  `Nat.card (selfAdjoint k) % 4 = 3`.

## Provenance

Adapted from `New.card_selfAdjoint` in `grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), decomposed into the bijection
`selfAdjointProdEquiv`, the cardinality identity `natCard_selfAdjoint_sq`, the non-square result
`not_isSquare_neg_one_selfAdjoint` (all without `[Finite k]`), and the finite-field congruence
`FiniteField.natCard_selfAdjoint_mod_four`.
-/

public section

namespace TauCeti

variable {k : Type*} [Field k] [StarRing k]

private lemma star_eq_neg_of_mul_self_eq_neg_one {i : k} (hi_sq : i * i = -1)
    (hi_moved : star i ≠ i) : star i = -i := by
  have hsq : star i * star i = i * i := by
    rw [← star_mul, hi_sq, star_neg, star_one]
  exact (mul_self_eq_mul_self_iff.mp hsq).resolve_left hi_moved

private lemma two_ne_zero_of_mul_self_eq_neg_one {i : k} (hi_sq : i * i = -1)
    (hi_moved : star i ≠ i) : (2 : k) ≠ 0 := by
  have h_star := star_eq_neg_of_mul_self_eq_neg_one hi_sq hi_moved
  intro h2
  apply hi_moved
  rw [h_star]
  have : i + i = 0 := by simpa [two_mul] using congrArg (· * i) h2
  exact neg_eq_iff_add_eq_zero.mpr this

/-- If a field `k` has a ring involution moving a square root `i` of `-1`, then
`(x, y) ↦ (x - i * y) / 2` is a bijection `selfAdjoint k × selfAdjoint k ≃ k`. -/
def selfAdjointProdEquiv {i : k} (hi_sq : i * i = -1) (hi_moved : star i ≠ i) :
    selfAdjoint k × selfAdjoint k ≃ k where
  toFun p := ((p.1 : k) - i * (p.2 : k)) / 2
  invFun z :=
    (⟨z + star z, IsSelfAdjoint.add_star_self z⟩,
      ⟨i * z + star (i * z), IsSelfAdjoint.add_star_self (i * z)⟩)
  left_inv := by
    have h_star := star_eq_neg_of_mul_self_eq_neg_one hi_sq hi_moved
    have h_two := two_ne_zero_of_mul_self_eq_neg_one hi_sq hi_moved
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hx' : star x = x := hx
    have hy' : star y = y := hy
    have h_conj : star ((x - i * y) / 2) = (x + i * y) / 2 := by
      simp [star_div₀, star_sub, star_mul', hx', hy', h_star, sub_neg_eq_add]
    ext
    · change (x - i * y) / 2 + star ((x - i * y) / 2) = x
      rw [h_conj]
      field_simp [h_two]
      ring
    · change i * ((x - i * y) / 2) + star (i * ((x - i * y) / 2)) = y
      rw [star_mul', h_conj, h_star]
      field_simp [h_two]
      linear_combination -2 * y * hi_sq
  right_inv z := by
    have h_star := star_eq_neg_of_mul_self_eq_neg_one hi_sq hi_moved
    have h_two := two_ne_zero_of_mul_self_eq_neg_one hi_sq hi_moved
    change (z + star z - i * (i * z + star (i * z))) / 2 = z
    rw [star_mul', h_star]
    field_simp [h_two]
    linear_combination (-z + star z) * hi_sq

/-- If a field `k` has a ring involution moving a square root `i` of `-1`, then
`Nat.card (selfAdjoint k) ^ 2 = Nat.card k`. -/
theorem natCard_selfAdjoint_sq {i : k} (hi_sq : i * i = -1) (hi_moved : star i ≠ i) :
    Nat.card (selfAdjoint k) ^ 2 = Nat.card k := by
  rw [sq, ← Nat.card_prod]
  exact Nat.card_congr (selfAdjointProdEquiv hi_sq hi_moved)

/-- If a field `k` has a ring involution moving a square root `i` of `-1`, then `-1` is not a
square in `selfAdjoint k`. -/
theorem not_isSquare_neg_one_selfAdjoint {i : k} (hi_sq : i * i = -1) (hi_moved : star i ≠ i) :
    ¬IsSquare (-1 : selfAdjoint k) := by
  rintro ⟨⟨x, hx⟩, hx_sq⟩
  have hx' : star x = x := hx
  have hx_eq : x * x = i * i := by
    have hval := congrArg Subtype.val hx_sq
    simpa [hi_sq] using hval.symm
  rcases mul_self_eq_mul_self_iff.mp hx_eq with rfl | rfl
  · exact hi_moved hx'
  · exact hi_moved (by simpa [star_neg] using hx')

namespace FiniteField

/-- If a finite field `k` has a ring involution moving a square root `i` of `-1`, then the number
of self-adjoint elements is congruent to `3` modulo `4`. -/
theorem natCard_selfAdjoint_mod_four [Finite k] {i : k} (hi_sq : i * i = -1)
    (hi_moved : star i ≠ i) :
    Nat.card (selfAdjoint k) % 4 = 3 := by
  cases nonempty_fintype (selfAdjoint k)
  have h := not_isSquare_neg_one_selfAdjoint hi_sq hi_moved
  rwa [_root_.FiniteField.isSquare_neg_one_iff, not_not, Fintype.card_eq_nat_card] at h

end FiniteField

end TauCeti
