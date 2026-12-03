/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import TauCeti.RingTheory.MvPolynomial.Harmonic
import TauCeti.Data.Nat.Factorial.Basic

/-!
# Dimension of homogeneous harmonic polynomials

The Fischer decomposition in `TauCeti.RingTheory.MvPolynomial.Harmonic` gives the
dimension as a difference of multichoose numbers. Here we derive the factorial formula
`MvPolynomial.finrank_harmonicSubmodule_mul` for at least three variables.
-/

public section

namespace MvPolynomial

open Nat

/-- In `n ≥ 3` variables over a characteristic-zero field, the dimension of
`harmonicSubmodule σ K l` is `(2l + n - 2)(l + n - 3)! / ((n - 2)! l!)`,
stated after clearing denominators in `ℕ`. -/
theorem finrank_harmonicSubmodule_mul {σ K : Type*} [Fintype σ] [Field K] [CharZero K]
    (hn : 3 ≤ Fintype.card σ) (l : ℕ) :
    Module.finrank K (harmonicSubmodule σ K l) * ((Fintype.card σ - 2)! * l !) =
      (2 * l + Fintype.card σ - 2) * (l + Fintype.card σ - 3)! := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card σ = m + 3 := ⟨Fintype.card σ - 3, by omega⟩
  have hdenom : m + 3 - 2 = m + 1 := by omega
  rw [hm, hdenom]
  cases l with
  | zero =>
    rw [finrank_harmonicSubmodule_of_le_one (by omega)]
    simp [factorial_succ]
  | succ d =>
    have hcard : Fintype.card σ = (m + 2) + 1 := by omega
    have hdim := finrank_harmonicSubmodule_succ_eq_multichoose_add (K := K) hcard d
    rw [hdim, add_mul, Nat.multichoose_mul_factorial_mul_factorial]
    calc
      _ = (m + 1 + (d + 1))! + (d + 1) * (m + 1 + d)! := by
        rw [← Nat.multichoose_mul_factorial_mul_factorial (m + 1) d, factorial_succ d]
        ring
      _ = _ := by
        have hsucc : m + 1 + (d + 1) = m + 1 + d + 1 := by omega
        have hfactorial : d + 1 + (m + 3) - 3 = m + 1 + d := by omega
        have hcoeff : 2 * (d + 1) + (m + 3) - 2 = 2 * (d + 1) + (m + 1) := by omega
        rw [hsucc, factorial_succ, hfactorial, hcoeff]
        ring

end MvPolynomial
