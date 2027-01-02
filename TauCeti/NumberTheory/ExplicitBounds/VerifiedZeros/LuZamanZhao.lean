/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.NumberTheory.DirichletCharacter.LFunction.DerivBound

/-!
# Lu, Zaman and Zhao's verification of a real zero-free interval

`TauCeti.LuZamanZhaoRecord` states the finite verification as a hypothesis. Since
the zero-free interval includes its lower endpoint, every real zero `β` of a
covered character satisfies the strict inequality `1 / 5 < (1 - β) log q`.

## References

* R. F. Lu, A. Zaman and H. Zhao, *Numerical computations concerning Landau-Siegel zeros*
  (2026), Theorem 1.1.
-/

public section

open DirichletCharacter

namespace TauCeti

/-- Lu, Zaman and Zhao, Theorem 1.1. For every nonprincipal quadratic character
of modulus up to `10¹⁰`, including imprimitive characters, the L-function does not
vanish on the real ray starting at `1 - 1 / (5 log q)`. -/
def LuZamanZhaoRecord : Prop :=
  ∀ (q : ℕ) [NeZero q], q ≤ 10 ^ 10 → ∀ χ : DirichletCharacter ℂ q,
    χ.IsQuadratic → χ ≠ 1 → ∀ σ : ℝ, 1 - 1 / (5 * Real.log q) ≤ σ → χ.LFunction σ ≠ 0

theorem luZamanZhaoRecord_def :
    LuZamanZhaoRecord =
      (∀ (q : ℕ) [NeZero q], q ≤ 10 ^ 10 → ∀ χ : DirichletCharacter ℂ q,
        χ.IsQuadratic → χ ≠ 1 → ∀ σ : ℝ, 1 - 1 / (5 * Real.log q) ≤ σ → χ.LFunction σ ≠ 0) :=
  (rfl)

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {β : ℝ}

/-- Apply the verification at a specified real point, including the boundary. -/
theorem LuZamanZhaoRecord.LFunction_ne_zero (h : LuZamanZhaoRecord)
    (hq : q ≤ 10 ^ 10) (hχ : χ.IsQuadratic) (hn : χ ≠ 1)
    (hβ : 1 - 1 / (5 * Real.log q) ≤ β) : χ.LFunction β ≠ 0 :=
  h q hq χ hχ hn β hβ

/-- The record gives a strict gap for every real zero at a covered modulus. -/
theorem LuZamanZhaoRecord.lt_one_sub_mul_log (h : LuZamanZhaoRecord)
    (hq : q ≤ 10 ^ 10) (hχ : χ.IsQuadratic) (hn : χ ≠ 1) (hz : χ.LFunction β = 0) :
    1 / 5 < (1 - β) * Real.log q := by
  rw [← div_lt_iff₀ (zero_lt_one.trans (one_lt_log_level_of_ne_one hn)), div_div, lt_sub_comm]
  exact lt_of_not_ge fun hβ ↦ h.LFunction_ne_zero hq hχ hn hβ hz

end TauCeti
