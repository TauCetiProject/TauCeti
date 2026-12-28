/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.Sqrt
public import TauCeti.Analysis.Real.Sqrt
public import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# The square root of a positive real number as a complex unit

For a real number `d > 0`, `Complex.ofRealSqrtUnit` is the invertible complex number `√d`, the image
of `Real.sqrtUnit` in `ℂˣ`. It is self-adjoint and squares to `d`, and it agrees with the principal
square root `Complex.sqrtUnit` of `d`. The map `d ↦ √d` is a continuous character
`Complex.ofRealSqrtHom` of the group of positive real units.

## Main declarations

* `Complex.ofRealSqrtUnit`: the unit `√d` of `ℂ`, for `d > 0`.
* `Complex.ofRealSqrtUnit_mul_self`, `Complex.star_ofRealSqrtUnit`,
  `Complex.star_ofRealSqrtUnit_mul_self`: for `s = √d`, `s s = d`, `s* = s` and `s* s = d`.
* `Complex.sqrtUnit_ofReal`: comparison with the principal square root.
* `Complex.ofRealSqrtHom`: the continuous character `d ↦ √d` of the positive real units.
-/

public section

namespace Complex

variable {d : ℝ} (hd : 0 < d)

/-- The positive square root of a positive real number, as a unit of `ℂ`: the image of
`Real.sqrtUnit`. -/
noncomputable def ofRealSqrtUnit : ℂˣ :=
  Units.map ofRealHom.toMonoidHom (Real.sqrtUnit hd)

/-- The underlying complex number of `Complex.ofRealSqrtUnit`. -/
@[simp]
theorem val_ofRealSqrtUnit : (ofRealSqrtUnit hd : ℂ) = (√d : ℝ) := by
  simp [ofRealSqrtUnit]

/-- The unit `√d` squares to `d`. -/
theorem ofRealSqrtUnit_mul_self : (ofRealSqrtUnit hd : ℂ) * ofRealSqrtUnit hd = d := by
  rw [val_ofRealSqrtUnit, mul_self_ofReal_sqrt hd.le]

/-- The unit `√d` is self-adjoint. -/
@[simp]
theorem star_ofRealSqrtUnit : star (ofRealSqrtUnit hd) = ofRealSqrtUnit hd := by
  ext; simp

/-- For the unit `s = √d` one has `s* s = d`. -/
theorem star_ofRealSqrtUnit_mul_self :
    star (ofRealSqrtUnit hd : ℂ) * ofRealSqrtUnit hd = d := by
  rw [← Units.coe_star, star_ofRealSqrtUnit, ofRealSqrtUnit_mul_self]

/-- The principal square root of a positive real number is its positive square root. -/
theorem sqrtUnit_ofReal (h : (d : ℂ) ≠ 0) : sqrtUnit h = ofRealSqrtUnit hd := by
  ext; simp [sqrt_ofReal_of_nonneg hd.le]

/-- The positive square root, as a continuous character of the positive real units with values in
`ℂˣ`: the restriction of the character `x ↦ ‖x‖ ^ (1 / 2)` of `ℝˣ`. -/
noncomputable def ofRealSqrtHom : Units.posSubgroup ℝ →ₜ* ℂˣ :=
  (TauCeti.normCpowCharacter ℝ (1 / 2)).comp
    (TauCeti.ContinuousMonoidHom.subgroupSubtype (Units.posSubgroup ℝ))

/-- The complex number underlying `Complex.ofRealSqrtHom r` is the real square root of `r`. -/
@[simp]
theorem val_ofRealSqrtHom (r : Units.posSubgroup ℝ) :
    (ofRealSqrtHom r : ℂ) = (√(r.val : ℝ) : ℝ) := by
  have h : (0 : ℝ) ≤ (r.val : ℝ) := ((Units.mem_posSubgroup _).mp r.property).le
  have h' : (ofRealSqrtHom r : ℂ) = (‖(r.val : ℝ)‖ : ℂ) ^ (1 / 2 : ℂ) := by
    rw [ofRealSqrtHom, ContinuousMonoidHom.comp_toFun, TauCeti.coe_normCpowCharacter_apply,
      TauCeti.ContinuousMonoidHom.subgroupSubtype_apply]
  rw [h', Real.norm_of_nonneg h, Real.sqrt_eq_rpow, ofReal_cpow h]
  simp

/-- The value of `Complex.ofRealSqrtHom` at `r` is the unit `√r`. -/
theorem ofRealSqrtHom_apply (r : Units.posSubgroup ℝ) :
    ofRealSqrtHom r = ofRealSqrtUnit ((Units.mem_posSubgroup _).mp r.property) :=
  Units.ext <| by rw [val_ofRealSqrtHom, val_ofRealSqrtUnit]

/-- The square of `Complex.ofRealSqrtHom r` is `r`. -/
theorem ofRealSqrtHom_mul_self (r : Units.posSubgroup ℝ) :
    (ofRealSqrtHom r : ℂ) * ofRealSqrtHom r = (r.val : ℝ) := by
  rw [ofRealSqrtHom_apply, ofRealSqrtUnit_mul_self]

end Complex
