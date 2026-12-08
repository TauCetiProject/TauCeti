/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Correcting an element to a unit by a complementary idempotent

Let `d`, `e` be elements of a (not necessarily commutative) ring with `e` idempotent,
`d * e = e * d = 0` and `d + e` invertible, and let `a = p * d * q` for invertible `p`, `q`. This
file proves that `a + (1 - a * x) * (p * e * q) * (1 - y * a)` is invertible for all `x`, `y`: it
factors as `p * (1 - n) * (d + e) * (1 - n') * q` with `n = d * q * x * p * e` and
`n' = e * q * y * p * d` square-zero.

This is the ring-theoretic step of Witt's extension theorem over the integral finite adeles
(`NumberField.IsCMField.exists_isUnit_mul_eq_and_conjTranspose_mul_eq`), where `d` is a diagonal
matrix and `e` the diagonal idempotent supported where `d` vanishes modulo a place.

## Main results

* `TauCeti.isUnit_add_one_sub_mul_mul_mul_one_sub_mul`: the element above is invertible.

## References

* The factorization is extracted from the proof of `New.exists_isUnit_add_Ô` in
  `src/Lib/Adelic/Witt/WittTheorem.lean` of `leanprover-community/riemann-hypothesis` at commit
  `bc0e48a9c6` (Apache 2.0; it descends from `lsernau/grh-lean`).
-/

public section

namespace TauCeti

/-- Let `d`, `e` be elements of a ring with `d * e = 0`, `e * d = 0`, `e` idempotent and `d + e`
invertible. Then for invertible `p`, `q` and any `x`, `y`, the element
`a + (1 - a * x) * (p * e * q) * (1 - y * a)` with `a = p * d * q` is invertible. -/
theorem isUnit_add_one_sub_mul_mul_mul_one_sub_mul {S : Type*} [Ring S] {p q d e : S}
    (hp : IsUnit p) (hq : IsUnit q) (hde : d * e = 0) (hed : e * d = 0) (he : IsIdempotentElem e)
    (hu : IsUnit (d + e)) (x y : S) :
    IsUnit (p * d * q + (1 - p * d * q * x) * (p * e * q) * (1 - y * (p * d * q))) := by
  -- the element is `p * ((1 - n) * (d + e) * (1 - n')) * q` for the square-zero elements
  -- `n = d * q * x * p * e` and `n' = e * q * y * p * d`
  have hn : IsUnit (1 - d * q * x * p * e) := IsNilpotent.isUnit_one_sub ⟨2, by
    simp only [pow_two, mul_assoc, ← mul_assoc e d, hed, zero_mul, mul_zero]⟩
  have hn' : IsUnit (1 - e * q * y * p * d) := IsNilpotent.isUnit_one_sub ⟨2, by
    simp only [pow_two, mul_assoc, ← mul_assoc d e, hde, zero_mul, mul_zero]⟩
  have h : p * d * q + (1 - p * d * q * x) * (p * e * q) * (1 - y * (p * d * q)) =
      p * ((1 - d * q * x * p * e) * (d + e) * (1 - e * q * y * p * d)) * q := by
    have hee : e * e = e := he
    have h₁ : d * q * x * p * e * d = 0 := by rw [mul_assoc _ e d, hed, mul_zero]
    have h₂ : d * (e * q * y * p * d) = 0 := by simp only [← mul_assoc, hde, zero_mul]
    have h₃ : e * (e * q * y * p * d) = e * q * y * p * d := by simp only [← mul_assoc, hee]
    have h₄ : d * q * x * p * e * e = d * q * x * p * e := by rw [mul_assoc _ e e, hee]
    have h₅ : d * q * x * p * e * (e * q * y * p * d) = d * q * x * p * (e * q * y * p * d) := by
      rw [mul_assoc (d * q * x * p) e, h₃]
    calc _ = p * (d + e - d * q * x * p * e * d - d * q * x * p * e * e - d * (e * q * y * p * d) -
          e * (e * q * y * p * d) + d * q * x * p * e * d * (e * q * y * p * d) +
          d * q * x * p * e * e * (e * q * y * p * d)) * q := by
          rw [h₁, h₂, h₃, h₄, h₅, zero_mul]
          noncomm_ring
      _ = _ := by noncomm_ring
  rw [h]
  exact ((hp.mul ((hn.mul hu).mul hn')).mul hq)

end TauCeti
