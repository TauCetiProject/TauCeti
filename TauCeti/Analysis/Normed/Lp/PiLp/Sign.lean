/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Coordinate signs on finite `ℓᵖ` products

Multiplication by independent signs is an involutive linear isometry. In Euclidean coordinates
it lets one absorb the diagonal of a signed pairing into one of its arguments without changing
that argument's length.
-/

public section

open scoped ENNReal

namespace PiLp

variable {ι 𝕜 : Type*} [Fintype ι] [Semiring 𝕜]
  {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The linear isometry changing the signs of coordinates as specified by `s`. -/
noncomputable def sign (s : ι → ℤˣ) : PiLp p E ≃ₗᵢ[𝕜] PiLp p E :=
  LinearIsometryEquiv.piLpCongrRight p fun i ↦
    if s i = 1 then .refl 𝕜 (E i) else .neg 𝕜

/-- The sign change multiplies each coordinate by the corresponding integer unit. -/
@[simp] theorem sign_apply (s : ι → ℤˣ) (x : PiLp p E) (i : ι) :
    sign (𝕜 := 𝕜) s x i = (s i : ℤ) • x i := by
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [sign, h]

/-- Applying the same coordinate signs twice recovers the original point. -/
theorem sign_involutive (s : ι → ℤˣ) :
    Function.Involutive (sign (p := p) (E := E) (𝕜 := 𝕜) s) := by
  intro x
  ext i
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]

/-- The all-positive signs act by the identity. -/
@[simp] theorem sign_one :
    sign (p := p) (E := E) (𝕜 := 𝕜) (1 : ι → ℤˣ) = .refl 𝕜 (PiLp p E) := by
  ext x i
  simp

end PiLp
