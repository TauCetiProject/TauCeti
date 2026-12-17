/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Gosper.Form

/-!
# Examples of Gosper forms and Gosper–Petkovšek forms

The rational function `(X + 3) / (X (X + 1))` of Petkovšek–Wilf–Zeilberger, Example 5.3.2, has
the Gosper–Petkovšek form `a = 1`, `b = X`, `c = (X + 1) (X + 2)`, so this is the `c` of least
degree among its Gosper forms. The triple `a = X + 3`, `b = X (X + 1)`, `c = 1` satisfies the
identity `q b c = p a c(X + 1)` but is not a Gosper form: `a` and `b(X + 2) = (X + 2) (X + 3)`
share the factor `X + 3`. A rational function `q / 0` has no Gosper–Petkovšek form unless
`q = 0`.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, Example 5.3.2, p. 85.
-/

open Polynomial TauCeti

-- Petkovšek–Wilf–Zeilberger, Example 5.3.2.
example : IsGosperPetkovsekForm (X * (X + C 1) : ℚ[X]) (X + C 3) 1 X ((X + C 1) * (X + C 2)) := by
  have hc : ((X + C 1) * (X + C 2) : ℚ[X]).Monic := (monic_X_add_C 1).mul (monic_X_add_C 2)
  -- `X` is coprime to `X + C r` for `r ≠ 0`.
  have hX : ∀ r : ℚ, r ≠ 0 → IsCoprime (X : ℚ[X]) (X + C r) := fun r hr ↦ by
    simpa using isCoprime_X_sub_C_of_isUnit_sub (a := (0 : ℚ)) (b := -r) (by simpa using hr)
  refine isGosperPetkovsekForm_iff.2
    ⟨isGosperForm_iff.2 ⟨hc.ne_zero, ?_, fun _ ↦ isCoprime_one_left⟩, monic_X, hc,
      isCoprime_one_left, ?_⟩
  · simp only [mul_comp, add_comp, X_comp, C_comp]
    simp only [map_one, map_ofNat]
    ring
  · convert (hX 2 two_ne_zero).mul_right (hX 3 three_ne_zero) using 1
    simp only [mul_comp, add_comp, X_comp, C_comp]
    simp only [map_one, map_ofNat]
    ring

-- The identity holds, but `a = X + 3` and `b(X + 2) = (X + 2) (X + 3)` are not coprime.
example : ¬IsGosperForm (X * (X + C 1) : ℚ[X]) (X + C 3) (X + C 3) (X * (X + C 1)) 1 := by
  intro h
  have h2 := (isGosperForm_iff.1 h).2.2 2
  simp only [mul_comp, add_comp, X_comp, C_comp, Nat.cast_ofNat] at h2
  rw [show (X + C 2 + C 1 : ℚ[X]) = X + C 3 by rw [add_assoc, ← map_add]; norm_num] at h2
  exact not_isUnit_X_add_C 3 (isCoprime_self.1 h2.of_mul_right_right)

-- Without `p ≠ 0` there is no Gosper–Petkovšek form: `q * b * c ≠ 0 = p * a * c(X + 1)`.
example (a b c : ℚ[X]) : ¬IsGosperPetkovsekForm 0 1 a b c := fun h ↦ by
  obtain ⟨hG, hb, -⟩ := isGosperPetkovsekForm_iff.1 h
  obtain ⟨hc, h, -⟩ := isGosperForm_iff.1 hG
  simp [hb.ne_zero, hc] at h
