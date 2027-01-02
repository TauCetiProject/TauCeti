/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Geometry.Hodge.Conjugation
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The conjugation of a star module and the real twists of the complex numbers

The star operation of a complex star module is a conjugation in the sense of
`TauCeti.Hodge.Conjugation`. The projection onto its real twist in weight `p` is the real part `ℜ`
if `p` is even and `i` times the imaginary part `ℑ` if `p` is odd.

For the complex numbers the star operation is complex conjugation, and the vectors on which it acts
as the sign `(-1) ^ p` are the real line `ℝ(p) = (2πi)ᵖ ℝ`, for every integer `p`. For a natural
number `p` the line `ℝ(p)` is the real Tate line of `TauCeti.Analysis.Complex.TateLine`, which
specializes the results on real twists to these lines.

## Main definitions

* `TauCeti.Hodge.Conjugation.ofStar`: the conjugation of a complex star module.
* `TauCeti.Hodge.Conjugation.twistOfStarZeroEquiv`: the real twist in weight `0` of a complex star
  module is the space of its self-adjoint elements. For `ℂ` this space is `ℝ`, by Mathlib's
  `Complex.selfAdjointEquiv`.

## Main results

* `TauCeti.Hodge.Conjugation.twistProj_ofStar_of_even` and
  `TauCeti.Hodge.Conjugation.twistProj_ofStar_of_odd`: the projections onto the real twists of a
  complex star module.
* `TauCeti.Hodge.Conjugation.twist_ofStar_complex`: the real twist of `ℂ` in weight `p` is
  `(2πi)ᵖ ℝ`.
-/

public section

open scoped ComplexStarModule Real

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
def twistOfStarZeroEquiv : (ofStar W).twist 0 ≃ₗ[ℝ] selfAdjoint W where
  __ := Equiv.subtypeEquivRight fun x ↦ by simp [selfAdjoint.mem_iff]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The identification of the real twist in weight `0` with the self-adjoint elements does not
change the vector. -/
@[simp]
theorem coe_twistOfStarZeroEquiv (x : (ofStar W).twist 0) : (twistOfStarZeroEquiv W x : W) = x :=
  (rfl)

/-- The identification of the self-adjoint elements with the real twist in weight `0` does not
change the vector. -/
@[simp]
theorem coe_twistOfStarZeroEquiv_symm (x : selfAdjoint W) :
    ((twistOfStarZeroEquiv W).symm x : W) = x :=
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

/-- The real twist of `ℂ` in weight `p` is the real line `ℝ(p) = (2πi)ᵖ ℝ`. -/
theorem twist_ofStar_complex (p : ℤ) :
    (ofStar ℂ).twist p = Submodule.span ℝ {((2 * π * Complex.I) ^ p : ℂ)} := by
  ext z
  rw [mem_twist_iff_exists (c := 2 * π * Complex.I) _ (by simp [map_ofNat])
      Complex.two_pi_I_ne_zero, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.1 hy
    exact ⟨r, by simp [mul_comm]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, by simp, by simp [mul_comm]⟩

/-- The real twists of `ℂ` are real lines. -/
@[simp]
theorem finrank_twist_ofStar_complex (p : ℤ) :
    Module.finrank ℝ ((ofStar ℂ).twist p) = 1 := by
  rw [twist_ofStar_complex, finrank_span_singleton (zpow_ne_zero p Complex.two_pi_I_ne_zero)]

end TauCeti.Hodge.Conjugation
