/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.Analysis.Normed.Module.Bases.CoordinateIntegral

/-!
# Coordinate integrality at all complex p-adic places

A vector in a complex module is coordinate-integral at every place over a prime `p` if all its
basis coordinates map to the closed unit ball under every embedding into `ℂ_[p]`.
-/

public section

open Module

namespace TauCeti

variable {ι E : Type*}

section AddCommMonoid

variable [AddCommMonoid E] [Module ℂ E]

/-- Global coordinate integrality at a prime `p` means coordinate integrality under every complex
embedding into `ℂ_[p]`. -/
def IsCoordinateIntegralEverywhere (p : ℕ) [Fact p.Prime] (b : Basis ι ℂ E) (x : E) : Prop :=
  ∀ place : ℂ →+* ℂ_[p], IsCoordinateIntegralAt place b x

/-- Global coordinate integrality is equivalent to integrality at every place over `p`. -/
theorem isCoordinateIntegralEverywhere_def {p : ℕ} [Fact p.Prime] {b : Basis ι ℂ E} {x : E} :
    IsCoordinateIntegralEverywhere p b x ↔
      ∀ place : ℂ →+* ℂ_[p], IsCoordinateIntegralAt place b x := Iff.rfl

/-- Every basis vector is coordinate-integral at every place. -/
@[simp]
theorem isCoordinateIntegralEverywhere_basis (p : ℕ) [Fact p.Prime] (b : Basis ι ℂ E) (i : ι) :
    IsCoordinateIntegralEverywhere p b (b i) :=
  fun place ↦ isCoordinateIntegralAt_basis place b i

variable {p : ℕ} [Fact p.Prime] {b : Basis ι ℂ E} {x y : E}

/-- The zero vector is globally coordinate-integral. -/
@[simp]
theorem isCoordinateIntegralEverywhere_zero (p : ℕ) [Fact p.Prime] (b : Basis ι ℂ E) :
    IsCoordinateIntegralEverywhere p b 0 :=
  fun place ↦ isCoordinateIntegralAt_zero place b

/-- Global coordinate integrality is preserved by addition. -/
theorem IsCoordinateIntegralEverywhere.add (hx : IsCoordinateIntegralEverywhere p b x)
    (hy : IsCoordinateIntegralEverywhere p b y) : IsCoordinateIntegralEverywhere p b (x + y) :=
  fun place ↦ (hx place).add (hy place)

/-- A scalar integral at every place over `p` preserves global coordinate integrality. -/
theorem IsCoordinateIntegralEverywhere.smul (hx : IsCoordinateIntegralEverywhere p b x)
    {a : ℂ} (ha : ∀ place : ℂ →+* ℂ_[p], ‖place a‖ ≤ 1) :
    IsCoordinateIntegralEverywhere p b (a • x) :=
  fun place ↦ (hx place).smul (ha place)

end AddCommMonoid

/-- Global coordinate integrality is preserved by negation. -/
theorem IsCoordinateIntegralEverywhere.neg [AddCommGroup E] [Module ℂ E] {p : ℕ} [Fact p.Prime]
    {b : Basis ι ℂ E} {x : E} (hx : IsCoordinateIntegralEverywhere p b x) :
    IsCoordinateIntegralEverywhere p b (-x) :=
  fun place ↦ (hx place).neg

/-- Negation leaves the global coordinate-integrality condition unchanged. -/
@[simp]
theorem isCoordinateIntegralEverywhere_neg_iff [AddCommGroup E] [Module ℂ E] {p : ℕ}
    [Fact p.Prime] {b : Basis ι ℂ E} {x : E} :
    IsCoordinateIntegralEverywhere p b (-x) ↔ IsCoordinateIntegralEverywhere p b x := by
  simp only [isCoordinateIntegralEverywhere_def, isCoordinateIntegralAt_neg_iff]

end TauCeti
