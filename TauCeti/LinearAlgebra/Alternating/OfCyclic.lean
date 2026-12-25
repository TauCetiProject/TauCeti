/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Cyclically invariant functions of three arguments

A function `F a b c` of three arguments that is unchanged by the cyclic rotation
`(a, b, c) ↦ (b, c, a)` and vanishes when its first two arguments agree vanishes whenever any two
of its arguments agree (`TauCeti.apply_eq_zero_of_cyclic_of_apply_self`): rotating moves the
repeated pair to the front. This is how a trilinear map defined as a cyclic sum, such as an
exterior derivative or a Schouten bracket in degree three, is shown to be alternating.
-/

public section

namespace TauCeti

/-- A function of three arguments that is invariant under cyclic rotation of its arguments and
vanishes when its first two arguments agree vanishes on every triple with a repeated entry. -/
theorem apply_eq_zero_of_cyclic_of_apply_self {α N : Type*} [Zero N] {F : α → α → α → N}
    (hcyc : ∀ a b c, F a b c = F b c a) (hself : ∀ a b, F a a b = 0) {v : Fin 3 → α}
    {i j : Fin 3} (hv : v i = v j) (hij : i ≠ j) : F (v 0) (v 1) (v 2) = 0 := by
  have hlast (a b : α) : F a b b = 0 := by rw [hcyc, hself]
  have houter (a b : α) : F a b a = 0 := by rw [hcyc, hlast]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hv
      simp only [hv, hself, hlast, houter]

end TauCeti
