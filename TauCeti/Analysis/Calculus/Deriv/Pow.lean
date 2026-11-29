/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Derivatives of normalized natural powers

In a characteristic-zero nontrivially normed field, `x ↦ x ^ (k + 1) / (k + 1)` has derivative
`t ^ k` at `t` (`TauCeti.hasDerivAt_pow_div`). This normalized monomial primitive arises when
integrating powers of tail integrals or Picard iterates.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- In characteristic zero, the derivative of `x ↦ x ^ (k + 1) / (k + 1)` at `t` is `t ^ k`. -/
theorem hasDerivAt_pow_div (k : ℕ) (t : 𝕜) :
    HasDerivAt (fun x : 𝕜 ↦ x ^ (k + 1) / (k + 1)) (t ^ k) t := by
  convert (hasDerivAt_pow (k + 1) t).div_const ((k : 𝕜) + 1) using 1
  have hne : (k : 𝕜) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp [hne]

end TauCeti
