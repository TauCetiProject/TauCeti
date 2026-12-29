/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.GroupWithZero.Defs

import Mathlib.Algebra.Group.Irreducible.Lemmas
import TauCeti.Algebra.Group.Irreducible.Lemmas

/-!
# Irreducibility pulled back along divisibility-reflecting maps

Mathlib's `Irreducible.of_map` pulls irreducibility back along a local monoid homomorphism.
Comparison maps such as the inclusion of polynomials into restricted or overconvergent power
series are not local, but they reflect divisibility by a fixed element `x`. In a commutative
monoid with zero and left cancellation this already suffices: if `f x` is irreducible, so is
`x` (specializing `Irreducible.of_map_of_dvd_of_isLeftRegular` without a separate regularity
hypothesis).

## Main results

* `Irreducible.of_map_of_dvd`: irreducibility of `f x` implies irreducibility of `x`
  when `f x ∣ f y` implies `x ∣ y`.
-/

public section

variable {M N F : Type*} [CommMonoidWithZero M] [IsLeftCancelMulZero M] [Monoid N]
  [FunLike F M N] [MulHomClass F M N]

/-- If a multiplicative homomorphism `f` reflects divisibility by an element `x`, then `x` is
irreducible whenever `f x` is. Unlike `Irreducible.of_map`, `f` need not be local or preserve
`1`. -/
theorem Irreducible.of_map_of_dvd {f : F} {x : M}
    (hdvd : ∀ y, f x ∣ f y → x ∣ y) (h : Irreducible (f x)) : Irreducible x :=
  h.of_map_of_dvd_of_isLeftRegular hdvd <|
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero fun h0 ↦
      h.not_isSquare ⟨f 0, by rw [h0, ← map_mul, mul_zero]⟩
