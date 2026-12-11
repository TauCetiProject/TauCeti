/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate signs on finite `ℓᵖ` products

Multiplication by independent signs is an involutive linear isometry. In Euclidean coordinates
it lets one absorb the diagonal of a signed pairing into one of its arguments without changing
that argument's length.
-/

public section

open scoped ENNReal InnerProductSpace

namespace PiLp

section Lp

variable {ι 𝕜 : Type*} [Fintype ι] [Semiring 𝕜]
  {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The linear isometry changing the signs of coordinates as specified by `s`. -/
noncomputable def sign (s : ι → ℤˣ) : PiLp p E ≃ₗᵢ[𝕜] PiLp p E :=
  LinearIsometryEquiv.piLpCongrRight p fun i ↦
    if s i = 1 then .refl 𝕜 (E i) else .neg 𝕜

/-- The sign change multiplies each coordinate by the corresponding integer unit. -/
@[simp] theorem sign_apply (s : ι → ℤˣ) (x : PiLp p E) (i : ι) :
    sign (𝕜 := 𝕜) s x i = s i • x i := by
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [sign, h]

/-- Applying the same coordinate signs twice recovers the original point. -/
theorem sign_involutive (s : ι → ℤˣ) :
    Function.Involutive (sign (p := p) (E := E) (𝕜 := 𝕜) s) := by
  intro x
  ext i
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]

/-- The inverse sign change is the same sign change. -/
@[simp] theorem sign_symm (s : ι → ℤˣ) :
    (sign (p := p) (E := E) (𝕜 := 𝕜) s).symm = sign s := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact (sign_involutive s x).symm

/-- Two successive identical sign changes cancel. -/
@[simp] theorem sign_sign (s : ι → ℤˣ) (x : PiLp p E) :
    sign (𝕜 := 𝕜) s (sign (𝕜 := 𝕜) s x) = x := sign_involutive s x

/-- The all-positive signs act by the identity. -/
@[simp] theorem sign_one :
    sign (p := p) (E := E) (𝕜 := 𝕜) (1 : ι → ℤˣ) = .refl 𝕜 (PiLp p E) := by
  ext x i
  simp

end Lp

/-- A coordinate sign change is self-adjoint for the product inner product. -/
theorem inner_sign_left {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]
    (s : ι → ℤˣ) (x y : PiLp 2 E) :
    ⟪sign (𝕜 := 𝕜) s x, y⟫_𝕜 = ⟪x, sign (𝕜 := 𝕜) s y⟫_𝕜 := by
  rw [LinearIsometryEquiv.inner_map_eq_flip, sign_symm]

end PiLp
