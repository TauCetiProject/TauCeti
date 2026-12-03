/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Order.AsymptoticSpectrum.StrassenPreorder

/-!
# The asymptotic spectrum

The `asymptoticSpectrum` of a relation consists of the real-valued maps that are monotone,
additive, multiplicative and preserve one. The basic value formulas use the unary numerals
`Nat.unaryCast` and recursive powers `npowRec` from the Strassen preorder theory, without
requiring a semiring structure on the domain.

## References

* J. Zuiddam, *Algebraic complexity, asymptotic spectra and entanglement polytopes*, PhD thesis,
  University of Amsterdam, 2018, Definition 2.8.
-/

public section

namespace TauCeti

variable {R : Type*} [One R] [Add R] [Mul R]

/-- The asymptotic spectrum of `le` consists of maps `φ : R → ℝ` preserving addition,
multiplication and one, and satisfying `φ a ≤ φ b` whenever `le a b`. -/
def asymptoticSpectrum (le : R → R → Prop) : Set (R → ℝ) :=
  {φ | (∀ a b, φ (a + b) = φ a + φ b) ∧ (∀ a b, φ (a * b) = φ a * φ b) ∧
    φ 1 = 1 ∧ ∀ a b, le a b → φ a ≤ φ b}

variable {le : R → R → Prop} {φ : R → ℝ}

/-- Membership in `asymptoticSpectrum le` is preservation of addition, multiplication and one,
together with monotonicity for `le`. -/
@[simp]
theorem mem_asymptoticSpectrum_iff : φ ∈ asymptoticSpectrum le ↔
    (∀ a b, φ (a + b) = φ a + φ b) ∧ (∀ a b, φ (a * b) = φ a * φ b) ∧
      φ 1 = 1 ∧ ∀ a b, le a b → φ a ≤ φ b :=
  Iff.rfl

namespace AsymptoticSpectrum

/-- A spectral point preserves addition. -/
theorem map_add (hφ : φ ∈ asymptoticSpectrum le) (a b : R) :
    φ (a + b) = φ a + φ b := (mem_asymptoticSpectrum_iff.mp hφ).1 a b

/-- A spectral point preserves multiplication. -/
theorem map_mul (hφ : φ ∈ asymptoticSpectrum le) (a b : R) :
    φ (a * b) = φ a * φ b := (mem_asymptoticSpectrum_iff.mp hφ).2.1 a b

/-- A spectral point preserves one. -/
theorem map_one (hφ : φ ∈ asymptoticSpectrum le) : φ 1 = 1 :=
  (mem_asymptoticSpectrum_iff.mp hφ).2.2.1

/-- A spectral point is monotone for `le`. -/
theorem monotone (hφ : φ ∈ asymptoticSpectrum le) {a b : R} (hab : le a b) : φ a ≤ φ b :=
  (mem_asymptoticSpectrum_iff.mp hφ).2.2.2 a b hab

/-- A spectral point `φ` sends zero to zero if `0 + 0` and `0` are equivalent for `le`. -/
theorem map_zero [Zero R] (hφ : φ ∈ asymptoticSpectrum le)
    (hzero : AntisymmRel le (0 + 0) 0) : φ 0 = 0 := by
  let hadd := map_add hφ
  have heq : φ (0 + 0) = φ 0 :=
    le_antisymm (monotone hφ hzero.1) (monotone hφ hzero.2)
  have hcancel : φ 0 + φ 0 = 0 + φ 0 := by
    rw [← hadd, heq, zero_add]
  exact add_right_cancel hcancel

/-- A spectral point `φ` sends the unary numeral `Nat.unaryCast n` to `n` if
`0 + 0` and `0` are equivalent for `le`. -/
theorem map_unaryCast [Zero R] (hφ : φ ∈ asymptoticSpectrum le)
    (hzero : AntisymmRel le (0 + 0) 0) (n : ℕ) : φ (Nat.unaryCast n) = n := by
  let hadd := map_add hφ
  let hone := map_one hφ
  induction n with
  | zero => simpa only [Nat.unaryCast, Nat.cast_zero] using map_zero hφ hzero
  | succ n ih =>
    calc
      φ (Nat.unaryCast (n + 1)) = φ (Nat.unaryCast n) + φ 1 := hadd _ _
      _ = (n : ℝ) + 1 := by rw [ih, hone]
      _ = ((n + 1 : ℕ) : ℝ) := (Nat.cast_succ n).symm

/-- A spectral point `φ` sends the recursive power `npowRec n a` to `φ a ^ n`. -/
theorem map_npowRec (hφ : φ ∈ asymptoticSpectrum le) (a : R) (n : ℕ) :
    φ (npowRec n a) = φ a ^ n := by
  let hmul := map_mul hφ
  let hone := map_one hφ
  induction n with
  | zero => simpa only [npowRec, pow_zero] using hone
  | succ n ih => simp only [npowRec, hmul, ih, pow_succ]

end AsymptoticSpectrum

end TauCeti
