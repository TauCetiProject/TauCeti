/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.Sqrt

/-!
# The square root of a positive real number as a unit of a real or complex field

For a real number `d > 0` and a field `𝕜` which is `ℝ` or `ℂ`, `RCLike.ofRealSqrtUnit 𝕜` is the
invertible scalar `√d`, the image of `Real.sqrtUnit` in `𝕜ˣ`. It is self-adjoint and squares to `d`.
Over `ℂ` it agrees with the principal square root of `d`, by `Complex.sqrtUnit_ofReal`.

## Main declarations

* `RCLike.ofRealSqrtUnit`: the unit `√d` of `𝕜`, for `d > 0`.
* `RCLike.val_inv_ofRealSqrtUnit`: the inverse of `√d` is `√d / d`.
* `RCLike.ofRealSqrtUnit_mul_self`, `RCLike.star_ofRealSqrtUnit`,
  `RCLike.star_ofRealSqrtUnit_mul_self`: for `s = √d`, `s s = d`, `s* = s` and `s* s = d`.
-/

public section

namespace RCLike

variable (𝕜 : Type*) [RCLike 𝕜] {d : ℝ} (hd : 0 < d)

/-- The positive square root of a positive real number, as a unit of `𝕜`: the image of
`Real.sqrtUnit`. -/
noncomputable def ofRealSqrtUnit : 𝕜ˣ :=
  Units.map (algebraMap ℝ 𝕜).toMonoidHom (Real.sqrtUnit hd)

/-- The underlying scalar of `RCLike.ofRealSqrtUnit`. -/
@[simp]
theorem val_ofRealSqrtUnit : (ofRealSqrtUnit 𝕜 hd : 𝕜) = (√d : ℝ) := by
  simp [ofRealSqrtUnit]

/-- The inverse of the unit `√d` is `√d / d`. -/
theorem val_inv_ofRealSqrtUnit :
    (↑(ofRealSqrtUnit 𝕜 hd)⁻¹ : 𝕜) = (d : 𝕜)⁻¹ * (√d : ℝ) := by
  rw [Units.val_inv_eq_inv_val, val_ofRealSqrtUnit, ← ofReal_inv, ← ofReal_inv, ← ofReal_mul,
    ← Real.sqrt_div_self, div_eq_mul_inv, mul_comm]

/-- The unit `√d` squares to `d`. -/
theorem ofRealSqrtUnit_mul_self : (ofRealSqrtUnit 𝕜 hd : 𝕜) * ofRealSqrtUnit 𝕜 hd = d := by
  rw [val_ofRealSqrtUnit, ← ofReal_mul, Real.mul_self_sqrt hd.le]

/-- The unit `√d` is self-adjoint. -/
@[simp]
theorem star_ofRealSqrtUnit : star (ofRealSqrtUnit 𝕜 hd) = ofRealSqrtUnit 𝕜 hd := by
  ext; simp

/-- For the unit `s = √d` one has `s* s = d`. -/
theorem star_ofRealSqrtUnit_mul_self :
    star (ofRealSqrtUnit 𝕜 hd : 𝕜) * ofRealSqrtUnit 𝕜 hd = d := by
  rw [← Units.coe_star, star_ofRealSqrtUnit, ofRealSqrtUnit_mul_self]

end RCLike
