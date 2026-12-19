/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.FiniteField
public import TauCeti.NumberTheory.BinaryQuartic.Dehomogenize
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Checks for quartic discriminants and nonsingular quartics over finite fields

* `x⁴ - y⁴` dehomogenizes to `X⁴ - 1`, and `Δ(x⁴ - y⁴) = -256` is the polynomial discriminant
  of `X⁴ - 1`.
* For `x³ y - x y³`, which vanishes at `[1 : 0]`, `Δ = 4` is `1²` times the discriminant `4` of
  the cubic `X³ - X`.
* Over `𝔽₂`, `𝔽₃` and `𝔽₅` there are `12`, `144` and `2400` binary quartic forms with nonzero
  discriminant.
-/

public section

open Polynomial TauCeti TauCeti.BinaryQuartic

namespace TauCeti.Examples.NumberTheory.BinaryQuartic

/-- `Δ(x⁴ - y⁴) = -256` is the discriminant of the quartic `X⁴ - 1`. -/
example : (dehomogenize (![1, 0, 0, 0, -1] : TauCeti.BinaryQuartic ℤ)).discr = -256 := by
  rw [← disc_eq_discr_dehomogenize (by simp)]
  simp [disc_def]

/-- `Δ(x³ y - x y³) = 4` is `1²` times the discriminant of the cubic `X³ - X`. -/
example : (dehomogenize (![0, 1, 0, -1, 0] : TauCeti.BinaryQuartic ℤ)).discr = 4 := by
  have h := disc_eq_sq_mul_discr_dehomogenize (f := (![0, 1, 0, -1, 0] : TauCeti.BinaryQuartic ℤ))
    (by simp)
  simp only [disc_def] at h
  simpa using h.symm

example : {f : TauCeti.BinaryQuartic (ZMod 2) | f.disc ≠ 0}.ncard = 12 := by
  simpa using ncard_setOf_disc_ne_zero (ZMod 2)

example : {f : TauCeti.BinaryQuartic (ZMod 3) | f.disc ≠ 0}.ncard = 144 := by
  simpa using ncard_setOf_disc_ne_zero (ZMod 3)

example : {f : TauCeti.BinaryQuartic (ZMod 5) | f.disc ≠ 0}.ncard = 2400 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  simpa using ncard_setOf_disc_ne_zero (ZMod 5)

end TauCeti.Examples.NumberTheory.BinaryQuartic
