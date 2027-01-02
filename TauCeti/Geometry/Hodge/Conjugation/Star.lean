/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Geometry.Hodge.Conjugation

/-!
# The conjugation of a star module

The star operation of a complex star module is a conjugation in the sense of
`TauCeti.Hodge.Conjugation`. The projection onto its real twist in weight `p` is the real part `ℜ`
if `p` is even and `i` times the imaginary part `ℑ` if `p` is odd.

## Main definitions

* `TauCeti.Hodge.Conjugation.ofStar`: the conjugation of a complex star module.
* `TauCeti.Hodge.Conjugation.twistZeroEquivSelfAdjoint`: the real twist in weight `0` of a complex
  star module is the space of its self-adjoint elements.

## Main results

* `TauCeti.Hodge.Conjugation.twistProj_ofStar_of_even` and
  `TauCeti.Hodge.Conjugation.twistProj_ofStar_of_odd`: the projections onto the real twists of a
  complex star module.
-/

public section

open scoped ComplexStarModule

namespace TauCeti.Hodge.Conjugation

variable (W : Type*) [AddCommGroup W] [Module ℂ W] [StarAddMonoid W] [StarModule ℂ W]

/-- The star operation of a complex star module, as a conjugation. -/
def ofStar : Conjugation W where
  toEquiv := starLinearEquiv ℂ
  involutive := star_star

/-- The conjugation of a complex star module is its star operation. -/
@[simp]
theorem ofStar_toEquiv_apply (x : W) : (ofStar W).toEquiv x = star x :=
  (rfl)

/-- The real twist in weight `0` of a complex star module is the space of its self-adjoint
elements. -/
def twistZeroEquivSelfAdjoint : (ofStar W).twist 0 ≃ₗ[ℝ] selfAdjoint W where
  __ := Equiv.subtypeEquivRight fun x ↦ by simp [selfAdjoint.mem_iff]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The identification of the real twist in weight `0` with the self-adjoint elements does not
change the vector. -/
@[simp]
theorem coe_twistZeroEquivSelfAdjoint (x : (ofStar W).twist 0) :
    (twistZeroEquivSelfAdjoint W x : W) = x :=
  (rfl)

/-- The identification of the self-adjoint elements with the real twist in weight `0` does not
change the vector. -/
@[simp]
theorem coe_twistZeroEquivSelfAdjoint_symm (x : selfAdjoint W) :
    ((twistZeroEquivSelfAdjoint W).symm x : W) = x :=
  (rfl)

variable {W} in
/-- In even weight the projection of a complex star module onto its real twist is the real part. -/
theorem twistProj_ofStar_of_even {p : ℤ} (hp : Even p) (x : W) :
    (ofStar W).twistProj p x = ℜ x := by
  simp [twistProj_apply, Int.negOnePow_even p hp, realPart_apply_coe]

variable {W} in
/-- In odd weight the projection of a complex star module onto its real twist is `i` times the
imaginary part. -/
theorem twistProj_ofStar_of_odd {p : ℤ} (hp : Odd p) (x : W) :
    (ofStar W).twistProj p x = Complex.I • (ℑ x : W) := by
  simp [twistProj_apply, Int.negOnePow_odd p hp, imaginaryPart_apply_coe, smul_smul,
    sub_eq_add_neg]

end TauCeti.Hodge.Conjugation
