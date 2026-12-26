/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The asymptotic spectrum

The `asymptoticSpectrum` of a relation consists of the real-valued maps that are monotone,
additive, multiplicative and preserve one. The basic value formulas use the unary numerals
`Nat.unaryCast` and recursive powers `npowRec` from Mathlib, without requiring a semiring
structure on the domain. The spectrum is closed in the product topology on `R → ℝ`
(`TauCeti.isClosed_asymptoticSpectrum`).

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

/-- Enlarging the relation imposes more monotonicity constraints on spectral points. -/
theorem asymptoticSpectrum_antitone : Antitone (asymptoticSpectrum (R := R)) := by
  intro r s hrs φ hφ
  obtain ⟨ha, hm, h₁, hmono⟩ := mem_asymptoticSpectrum_iff.mp hφ
  exact mem_asymptoticSpectrum_iff.mpr ⟨ha, hm, h₁, fun a b hab => hmono a b (hrs a b hab)⟩

/-- The asymptotic spectrum is closed in `R → ℝ`. -/
theorem isClosed_asymptoticSpectrum (le : R → R → Prop) : IsClosed (asymptoticSpectrum le) := by
  have h : asymptoticSpectrum le = {φ : R → ℝ | ∀ a b, φ (a + b) = φ a + φ b} ∩
      ({φ : R → ℝ | ∀ a b, φ (a * b) = φ a * φ b} ∩ ({φ : R → ℝ | φ 1 = 1} ∩
        ⋂ a, ⋂ b, ⋂ (_ : le a b), {φ : R → ℝ | φ a ≤ φ b})) := by
    ext φ
    simp only [mem_asymptoticSpectrum_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact (isClosed_setOfPred_map_add R ℝ).inter <| (isClosed_setOfPred_map_mul R ℝ).inter <|
    (isClosed_setOfPred_map_one R ℝ).inter <|
      isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply a) (continuous_apply b)

namespace AsymptoticSpectrum

/-- A spectral point preserves addition. -/
protected theorem map_add (hφ : φ ∈ asymptoticSpectrum le) (a b : R) :
    φ (a + b) = φ a + φ b := (mem_asymptoticSpectrum_iff.mp hφ).1 a b

/-- A spectral point preserves multiplication. -/
protected theorem map_mul (hφ : φ ∈ asymptoticSpectrum le) (a b : R) :
    φ (a * b) = φ a * φ b := (mem_asymptoticSpectrum_iff.mp hφ).2.1 a b

/-- A spectral point preserves one. -/
protected theorem map_one (hφ : φ ∈ asymptoticSpectrum le) : φ 1 = 1 :=
  (mem_asymptoticSpectrum_iff.mp hφ).2.2.1

/-- A spectral point is monotone for `le`. -/
protected theorem mono (hφ : φ ∈ asymptoticSpectrum le) {a b : R} (hab : le a b) : φ a ≤ φ b :=
  (mem_asymptoticSpectrum_iff.mp hφ).2.2.2 a b hab

/-- A spectral point takes equal values at elements equivalent for `le`. -/
theorem map_eq_of_antisymmRel (hφ : φ ∈ asymptoticSpectrum le) {a b : R}
    (h : AntisymmRel le a b) : φ a = φ b :=
  le_antisymm (AsymptoticSpectrum.mono hφ h.1) (AsymptoticSpectrum.mono hφ h.2)

/-- A spectral point `φ` sends zero to zero if `0 + 0` and `0` are equivalent for `le`. -/
protected theorem map_zero [Zero R] (hφ : φ ∈ asymptoticSpectrum le)
    (hzero : AntisymmRel le (0 + 0) 0) : φ 0 = 0 := by
  have hcancel : φ 0 + φ 0 = 0 + φ 0 := by
    rw [← AsymptoticSpectrum.map_add hφ, map_eq_of_antisymmRel hφ hzero, zero_add]
  exact add_right_cancel hcancel

/-- A spectral point is nonnegative above `0` if `0 + 0` and `0` are equivalent for `le`. -/
theorem nonneg [Zero R] (hφ : φ ∈ asymptoticSpectrum le)
    (hzero : AntisymmRel le (0 + 0) 0) {a : R} (ha : le 0 a) : 0 ≤ φ a := by
  rw [← AsymptoticSpectrum.map_zero hφ hzero]
  exact AsymptoticSpectrum.mono hφ ha

/-- A spectral point `φ` sends the unary numeral `Nat.unaryCast n` to `n` if
`0 + 0` and `0` are equivalent for `le`. -/
theorem map_unaryCast [Zero R] (hφ : φ ∈ asymptoticSpectrum le)
    (hzero : AntisymmRel le (0 + 0) 0) (n : ℕ) : φ (Nat.unaryCast n) = n := by
  induction n with
  | zero => simpa only [Nat.unaryCast, Nat.cast_zero] using AsymptoticSpectrum.map_zero hφ hzero
  | succ n ih =>
    simp only [Nat.unaryCast, AsymptoticSpectrum.map_add hφ, ih, AsymptoticSpectrum.map_one hφ,
      Nat.cast_succ]

/-- A spectral point `φ` sends the recursive power `npowRec n a` to `φ a ^ n`. -/
theorem map_npowRec (hφ : φ ∈ asymptoticSpectrum le) (a : R) (n : ℕ) :
    φ (npowRec n a) = φ a ^ n := by
  let hmul := AsymptoticSpectrum.map_mul hφ
  let hone := AsymptoticSpectrum.map_one hφ
  induction n with
  | zero => simpa only [npowRec, pow_zero] using hone
  | succ n ih => simp only [npowRec, hmul, ih, pow_succ]

end AsymptoticSpectrum

end TauCeti
