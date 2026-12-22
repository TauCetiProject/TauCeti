/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.SignedControl.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Examples of the signed control polynomials

At level `0` the plus polynomial is the empty product `1` and the minus polynomial is `X - 1`;
exchanging them would make `ω_0⁺` vanish at the trivial character, which has the even conductor
exponent `0`. At level `1` the plus polynomial is still `1`, since the characters of order `p`
have the even conductor exponent `2`.

At `p = 5` and `n = 2`, `ω_2⁺ = Φ_25` and `ω_2⁻ = (X - 1) Φ_5`, of degrees `20` and `5` adding up
to `25`. A primitive fifth root of unity, a character of order `5` with conductor exponent `2`, is
a root of `ω_2⁻` only; a primitive `25`-th root of unity, a character of order `25` with conductor
exponent `3`, is a root of `ω_2⁺` only. The trivial character is a root of `ω_2⁻` but not of
`ω_2⁺`, since `Φ_25(1) = 5 ≠ 0` in characteristic zero.
-/

public section

open Polynomial

example : signedControlPlus ℚ 5 0 = 1 := signedControlPlus_zero 5

example : signedControlMinus ℚ 5 0 = X - 1 := signedControlMinus_zero 5

example : signedControlPlus ℚ 5 1 = 1 := by
  simp [signedControlPlus_succ]

example : signedControlPlus ℚ 5 2 = cyclotomic 25 ℚ := by
  simp [signedControlPlus_succ, show Even 2 from even_two]

example : signedControlMinus ℚ 5 2 = (X - 1) * cyclotomic 5 ℚ := by
  simp [signedControlMinus_succ, show Even 2 from even_two]

example : (signedControlPlus ℚ 5 2).natDegree = 20 := by
  rw [natDegree_signedControlPlus]
  decide

example : (signedControlMinus ℚ 5 2).natDegree = 5 := by
  rw [natDegree_signedControlMinus]
  decide

section Roots

example {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (5 ^ 1)) :
    (signedControlMinus ℂ 5 2).IsRoot ζ ∧ ¬(signedControlPlus ℂ 5 2).IsRoot ζ := by
  rw [isRoot_signedControlMinus_iff 5 (by decide) hζ, isRoot_signedControlPlus_iff 5 (by decide) hζ]
  decide

example {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (5 ^ 2)) :
    (signedControlPlus ℂ 5 2).IsRoot ζ ∧ ¬(signedControlMinus ℂ 5 2).IsRoot ζ := by
  rw [isRoot_signedControlMinus_iff 5 (by decide) hζ, isRoot_signedControlPlus_iff 5 (by decide) hζ]
  decide

example : (signedControlMinus ℂ 5 2).IsRoot 1 ∧ ¬(signedControlPlus ℂ 5 2).IsRoot 1 := by
  have h1 : IsPrimitiveRoot (1 : ℂ) (5 ^ 0) := by simp
  rw [isRoot_signedControlMinus_iff 5 (by decide) h1, isRoot_signedControlPlus_iff 5 (by decide) h1]
  decide

end Roots
