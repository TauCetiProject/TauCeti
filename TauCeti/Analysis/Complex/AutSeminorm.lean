/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm

/-!
# The seminorm of an automorphism of `ℂ`

For a ring automorphism `σ` of `ℂ`, `Complex.autSeminorm σ` is the ring seminorm `x ↦ ‖σ x‖`: the
absolute value composed with `σ`. Bounding `‖σ x‖` for every `σ` is how sizes of algebraic
coefficients are measured, and this family of seminorms lets such bounds be phrased with
`TauCeti.IsBoundedCombination`.

## Main definitions

* `Complex.autSeminorm σ`: the ring seminorm `x ↦ ‖σ x‖` on `ℂ`, with `Complex.autSeminorm_apply`.
-/

public section

namespace Complex

/-- The ring seminorm `x ↦ ‖σ x‖` on `ℂ` attached to an automorphism `σ` of `ℂ`: the absolute value
composed with `σ`. -/
noncomputable def autSeminorm (σ : ℂ ≃+* ℂ) : RingSeminorm ℂ :=
  ((NormedField.toMulRingNorm ℂ).toMulRingSeminorm.comp σ.toRingHom).toRingSeminorm

/-- The seminorm attached to `σ` evaluated at `x` is `‖σ x‖`. -/
@[simp]
theorem autSeminorm_apply (σ : ℂ ≃+* ℂ) (x : ℂ) : autSeminorm σ x = ‖σ x‖ := by
  simp [autSeminorm]

end Complex
