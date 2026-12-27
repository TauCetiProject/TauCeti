/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RepresentationTheory.ArthurParameter.Parity
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Split odd special orthogonal parameters supported on the trivial character

The sole label in `Unit` denotes the trivial character, of degree one and sign +1.
For these self-dual sums the two conditions for SO(2n+1) are total dimension 2n
and parity for the symplectic dual group. We write the positive rank as n + 1.
-/

namespace TauCeti.Examples.RepresentationTheory.ArthurParameter

open TauCeti.ArthurParameter

/-- A single even-dimensional block gives a parameter of the required size and sign. -/
example (n : ℕ) :
    let s : Multiset (Unit × ℕ) := {((), 2 * n + 1)}
    (s.map (fun a ↦ a.2 + 1)).sum = 2 * (n + 1) ∧ HasParity (fun _ ↦ 1) (-1) s := by
  dsimp
  simp [blockSign, pow_add, pow_mul, pow_two, Nat.mul_add]

/-- The odd-dimensional block together with the trivial block has the correct size,
but passes parity only in rank one, when the two blocks coincide. -/
example (n : ℕ) :
    let s : Multiset (Unit × ℕ) := {((), 2 * n), ((), 0)}
    (s.map (fun a ↦ a.2 + 1)).sum = 2 * (n + 1) ∧ HasParity (fun _ ↦ 1) (-1) s ↔
      n = 0 := by
  dsimp
  have h : (1 : ℤˣ) ≠ -1 := by decide
  simp [hasParity_pair, h, blockSign, pow_mul, pow_two, Nat.mul_add]
  omega

end TauCeti.Examples.RepresentationTheory.ArthurParameter
