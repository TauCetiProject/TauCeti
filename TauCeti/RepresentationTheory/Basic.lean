/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic

/-!
# Basic lemmas for group representations

Elementary scalar-action lemmas for `Representation`.

## Main results

* `Representation.smul_eq_zero_iff`: scalar vanishing `a • ρ g = 0` for a group representation
  is independent of `g : G`.
-/

public section

namespace Representation

variable {A G W : Type*} [CommSemiring A] [Group G] [AddCommMonoid W] [Module A W]

/-- Scalar vanishing `a • ρ g = 0` for a group representation is independent of `g : G`. -/
theorem smul_eq_zero_iff (ρ : Representation A G W) (a : A) (g₁ g₂ : G) :
    a • ρ g₁ = 0 ↔ a • ρ g₂ = 0 :=
  have imp (x y : G) (h : a • ρ x = 0) : a • ρ y = 0 := by
    simpa [mul_smul_comm, ← map_mul] using congrArg (ρ (y * x⁻¹) * ·) h
  ⟨imp g₁ g₂, imp g₂ g₁⟩

end Representation
