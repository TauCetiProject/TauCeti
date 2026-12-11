/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

/-!
# The `L`-function of the Kronecker character of an integer

For a discriminant `D ≡ 0, 1 (mod 4)`, `D ≠ 0`, the Kronecker character `χ_D = (D / ·)` is a
Dirichlet character of modulus `|D|`, but its construction takes proofs that `D` is a
discriminant. This file packages `L(s, χ_D)` as a function of the integer `D` alone, extended by
`0` away from the discriminants, so that sums of `L(s, χ_D)` over ranges of integers need no such
proofs.

## Main definitions

* `TauCeti.kroneckerLFunction D s`: `L(s, χ_D)` for a discriminant `D ≠ 0`, and `0` otherwise.

## Main results

* `TauCeti.kroneckerLFunction_eq`: at a discriminant, `kroneckerLFunction D` is the `L`-function
  of the Kronecker character `χ_D`.
* `TauCeti.kroneckerLFunction_eq_zero_of_not`: away from the discriminants, `kroneckerLFunction D`
  vanishes.
-/

public section

open DirichletCharacter

namespace TauCeti

variable {D : ℤ}

/-- `L(s, χ_D)` for the Kronecker character `χ_D = (D / ·)` of a discriminant `D ≡ 0, 1 (mod 4)`,
`D ≠ 0`, and `0` for every other integer `D`. -/
noncomputable def kroneckerLFunction (D : ℤ) (s : ℂ) : ℂ :=
  if h : (D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) ∧ D ≠ 0 then
    have : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr h.2⟩
    LFunction (kroneckerChar ℂ D h.1 h.2) s
  else 0

/-- At a discriminant `D ≡ 0, 1 (mod 4)`, `D ≠ 0`, `kroneckerLFunction D` is the `L`-function of
the Kronecker character `χ_D`. -/
theorem kroneckerLFunction_eq [NeZero D.natAbs] (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4])
    (hD₀ : D ≠ 0) (s : ℂ) : kroneckerLFunction D s = LFunction (kroneckerChar ℂ D hD hD₀) s :=
  dite_eq_left ⟨hD, hD₀⟩

/-- Away from the discriminants, `kroneckerLFunction D` vanishes. -/
theorem kroneckerLFunction_eq_zero_of_not (h : ¬ ((D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) ∧ D ≠ 0))
    (s : ℂ) : kroneckerLFunction D s = 0 :=
  dite_eq_right h

end TauCeti
