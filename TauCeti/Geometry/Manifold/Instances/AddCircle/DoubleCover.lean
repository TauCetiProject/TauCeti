/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AddCircle
public import TauCeti.Geometry.Manifold.Instances.AddCircle

/-!
# The rotated double covers of a circle

On the circle `AddCircle p = ℝ ⧸ pℤ`, the map `x ↦ 2 • x + c` is the doubling map followed by the
rotation by `c` (`AddCircle.doubleCover c`). This file computes its derivative, which is `2` at
every point, and its fiber over `c`, which is `{0, p / 2}`.

## Main definitions

* `AddCircle.doubleCover`: the map `x ↦ 2 • x + c`.

## Main results

* `AddCircle.mfderiv_doubleCover`, `AddCircle.surjective_mfderiv_doubleCover`: its derivative is
  `2`, hence surjective.
* `AddCircle.doubleCover_eq_iff`: its fiber over `c` is `{0, p / 2}`.
-/

public section

open scoped Manifold

namespace AddCircle

variable {p : ℝ}

/-- The **double cover** `x ↦ 2 • x + c` of the circle `ℝ ⧸ pℤ`, the doubling map followed by the
rotation by `c`. -/
noncomputable def doubleCover (c : AddCircle p) : C(AddCircle p, AddCircle p) :=
  ⟨fun x ↦ (2 : ℤ) • x + c, (continuous_zsmul 2).add continuous_const⟩

@[simp]
theorem doubleCover_apply (c x : AddCircle p) : doubleCover c x = (2 : ℤ) • x + c :=
  (rfl)

/-- The fiber of the double cover over `c` is `{0, p / 2}`. -/
theorem doubleCover_eq_iff {c x : AddCircle p} :
    doubleCover c x = c ↔ x = 0 ∨ x = ((p / 2 : ℝ) : AddCircle p) := by
  rw [doubleCover_apply, add_eq_right]
  refine ⟨eq_zero_or_eq_coe_period_div_two p two_ne_zero, ?_⟩
  rintro (rfl | rfl)
  · exact smul_zero _
  · rw [← coe_zsmul, zsmul_eq_mul, Int.cast_ofNat, mul_div_cancel₀ p two_ne_zero, coe_period]

variable [Fact (0 < p)]

/-- The double cover has derivative `2` at every point. -/
@[simp]
theorem mfderiv_doubleCover (c x : AddCircle p) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (doubleCover c) x = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  -- The double cover lifts `u ↦ 2 u + s` on `ℝ`.
  refine (hasMFDerivAt_of_comp_coe_eq (f := fun u : ℝ ↦ (2 : ℝ) • u + s) ?_
    (((hasFDerivAt_id t).const_smul (2 : ℝ)).add_const s)).mfderiv
  funext u
  simp only [Function.comp_apply, doubleCover_apply, two_smul, coe_add]

/-- The derivative of the double cover is surjective at every point. -/
theorem surjective_mfderiv_doubleCover (c x : AddCircle p) :
    Function.Surjective (mfderiv 𝓘(ℝ) 𝓘(ℝ) (doubleCover c) x) := by
  rw [mfderiv_doubleCover]
  exact (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℝ) ≠ 0)).smul_bijective.surjective

end AddCircle
