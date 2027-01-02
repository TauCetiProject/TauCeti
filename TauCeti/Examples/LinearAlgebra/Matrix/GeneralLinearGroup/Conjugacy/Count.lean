/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Classes
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Count

/-!
# Examples: the number of conjugacy classes of `GL_n(𝔽_q)` for small `n`

Let `c_n` be the number of conjugacy classes of `GL_n` over a field with `q` elements. Comparing
coefficients in `(∑ₙ c_n X ^ n) ∏_{j ≥ 1} (1 - q X ^ j) = ∏_{j ≥ 1} (1 - X ^ j)` gives
`c₁ = q - 1` and, with the value `c₂ = q² - 1` of `TauCeti.card_conjClasses_GL2`, `c₃ = q³ - q`.
At `n = 2` the comparison agrees with that value, which was found from the rational canonical form.
-/

public section

open Finset Matrix PowerSeries

namespace TauCeti.Examples.ConjugacyCount

variable (K : Type*) [Field K] [Finite K]

/-- The coefficient of `X ^ n` in the identity for the generating function. -/
private theorem sum_natCard_conjClasses_GL_mul_coeff (n : ℕ) :
    ∑ p ∈ antidiagonal n, (Nat.card (ConjClasses (GL (Fin p.1) K)) : ℤ) *
      coeff p.2 (formalQPochhammerTail (Nat.card K : ℤ)) =
        coeff n (formalQPochhammerTail (1 : ℤ)) := by
  simpa [coeff_mul] using
    congrArg (coeff n) (mk_natCard_conjClasses_GL_mul_formalQPochhammerTail K ℤ)

/-- `GL₀` is trivial, with one conjugacy class. -/
private theorem natCard_conjClasses_GL_zero : Nat.card (ConjClasses (GL (Fin 0) K)) = 1 := by
  simpa using sum_natCard_conjClasses_GL_mul_coeff K 0

/-- `GL₁(𝔽_q)` has `q - 1` conjugacy classes. -/
theorem natCard_conjClasses_GL_one :
    (Nat.card (ConjClasses (GL (Fin 1) K)) : ℤ) = Nat.card K - 1 := by
  have h := sum_natCard_conjClasses_GL_mul_coeff K 1
  simp [Nat.antidiagonal_succ, natCard_conjClasses_GL_zero, coeff_one_formalQPochhammerTail] at h
  linear_combination h

/-- `GL₃(𝔽_q)` has `q³ - q` conjugacy classes. -/
theorem natCard_conjClasses_GL_three :
    (Nat.card (ConjClasses (GL (Fin 3) K)) : ℤ) = Nat.card K ^ 3 - Nat.card K := by
  have h := sum_natCard_conjClasses_GL_mul_coeff K 3
  have h2 : (Nat.card (ConjClasses (GL (Fin 2) K)) : ℤ) = Nat.card K ^ 2 - 1 := by
    rw [card_conjClasses_GL2, Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos)]
    simp
  simp [Nat.antidiagonal_succ, natCard_conjClasses_GL_zero, natCard_conjClasses_GL_one,
    h2, coeff_one_formalQPochhammerTail, coeff_two_formalQPochhammerTail,
    coeff_three_formalQPochhammerTail] at h
  linear_combination h

/-- The coefficient of `X ^ 2` gives the value `q² - 1` of `TauCeti.card_conjClasses_GL2` again. -/
example : (Nat.card (ConjClasses (GL (Fin 2) K)) : ℤ) = Nat.card K ^ 2 - 1 := by
  have h := sum_natCard_conjClasses_GL_mul_coeff K 2
  simp [Nat.antidiagonal_succ, natCard_conjClasses_GL_zero, natCard_conjClasses_GL_one,
    coeff_one_formalQPochhammerTail, coeff_two_formalQPochhammerTail] at h
  linear_combination h

end TauCeti.Examples.ConjugacyCount
