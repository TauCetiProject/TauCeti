/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

/-!
# Numerical Euler pairing on a curve

`TauCeti.GlobalShtukas.eulerPairing` is the genus-dependent Euler form on integer rank–degree
classes. It uses componentwise addition on `ℤ × ℤ` and is additive in each argument.
-/

public section

namespace TauCeti.GlobalShtukas

/-- The numerical Euler pairing at genus `g` on rank–degree classes `x` and `y`,
with rank in the first coordinate and degree in the second. See Schiffmann,
*Indecomposable vector bundles and stable Higgs bundles over smooth projective curves*, §2.1. -/
def eulerPairing (g : ℕ) (x y : ℤ × ℤ) : ℤ :=
  (1 - (g : ℤ)) * x.1 * y.1 + x.1 * y.2 - y.1 * x.2

/-- Evaluate `eulerPairing` on explicit rank–degree pairs. -/
@[simp]
theorem eulerPairing_apply (g : ℕ) (x y : ℤ × ℤ) :
    eulerPairing g x y = (1 - (g : ℤ)) * x.1 * y.1 + x.1 * y.2 - y.1 * x.2 := by
  rfl

/-- At fixed genus `g`, `eulerPairing` is additive in its left argument. -/
theorem eulerPairing_add_left (g : ℕ) (x x' y : ℤ × ℤ) :
    eulerPairing g (x + x') y = eulerPairing g x y + eulerPairing g x' y := by
  simp only [Prod.fst_add, Prod.snd_add, eulerPairing_apply]
  ring

/-- At fixed genus `g`, `eulerPairing` is additive in its right argument. -/
theorem eulerPairing_add_right (g : ℕ) (x y y' : ℤ × ℤ) :
    eulerPairing g x (y + y') = eulerPairing g x y + eulerPairing g x y' := by
  simp only [Prod.fst_add, Prod.snd_add, eulerPairing_apply]
  ring

end TauCeti.GlobalShtukas
