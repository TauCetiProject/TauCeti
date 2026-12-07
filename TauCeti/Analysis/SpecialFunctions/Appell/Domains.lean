/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Domains for the Appell and Horn series

The bidisc `max(‖x‖, ‖y‖) < 1` is a common domain of absolute convergence for Appell's
`F₁`, `F₃` and Horn's `G₂`. This file defines `Complex.appellBidisc`, its membership
criterion, and its openness, independently of the series themselves.
-/

public section

namespace Complex

/-- `max(‖x‖, ‖y‖) < 1`, the bidisc on which Appell's `F₁`, `F₃` and Horn's `G₂` converge. -/
def appellBidisc : Set (ℂ × ℂ) := {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}

@[simp] theorem mem_appellBidisc {p : ℂ × ℂ} : p ∈ appellBidisc ↔ ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 := (Iff.rfl)

theorem isOpen_appellBidisc : IsOpen appellBidisc :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

end Complex
