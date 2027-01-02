/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Analysis.Complex.TateLine
public import TauCeti.Geometry.Hodge.Conjugation
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The conjugation of a star module and the real twists of the complex numbers

The star operation of a complex star module is a conjugation in the sense of
`TauCeti.Hodge.Conjugation`. For the complex numbers it is complex conjugation, and the vectors on
which it acts as the sign `(-1) ^ p` are the real line `ℝ(p) = (2πi)ᵖ ℝ`, for every integer `p`.
The projection of `ℂ` onto `ℝ(p)` along `ℝ(p + 1)` is the real part if `p` is even and `i` times the
imaginary part if `p` is odd. For a natural number `p` the line `ℝ(p)` is the real Tate line
`Complex.realTateLine p` of `TauCeti.Analysis.Complex.TateLine`.

## Main definitions

* `TauCeti.Hodge.Conjugation.ofStar`: the conjugation of a complex star module.
* `TauCeti.Hodge.Conjugation.realEquivTwistZero`: the identification of `ℝ` with the real twist of
  `ℂ` in weight `0`.

## Main results

* `TauCeti.Hodge.Conjugation.twist_ofStar_complex`: the real twist of `ℂ` in weight `p` is
  `(2πi)ᵖ ℝ`.
* `TauCeti.Hodge.Conjugation.twist_ofStar_complex_natCast`: for a natural number `p` it is the real
  Tate line `Complex.realTateLine p`.
* `TauCeti.Hodge.Conjugation.twistProj_ofStar_complex_of_even` and
  `TauCeti.Hodge.Conjugation.twistProj_ofStar_complex_of_odd`: the projections onto the real twists
  of `ℂ`.
-/

public section

open scoped Real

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

/-- In a weight `k` which is a natural number, the real twist of `ℂ` is the real Tate line
`Complex.realTateLine k`. -/
theorem twist_ofStar_complex_natCast (k : ℕ) :
    (ofStar ℂ).twist (k : ℤ) = Complex.realTateLine k := by
  ext z
  rw [twist_ofStar_complex, zpow_natCast, Submodule.mem_span_singleton,
    Complex.mem_realTateLine_iff]
  simp [eq_comm]

/-- The real twists of `ℂ` are real lines. -/
@[simp]
theorem finrank_twist_ofStar_complex (p : ℤ) :
    Module.finrank ℝ ((ofStar ℂ).twist p) = 1 := by
  rw [twist_ofStar_complex, finrank_span_singleton (zpow_ne_zero p Complex.two_pi_I_ne_zero)]

/-- In even weight the projection of `ℂ` onto its real twist is the real part. -/
theorem twistProj_ofStar_complex_of_even {p : ℤ} (hp : Even p) (z : ℂ) :
    (ofStar ℂ).twistProj p z = z.re := by
  rw [twistProj_apply, Int.negOnePow_even p hp]
  apply Complex.ext <;> simp [← two_mul]

/-- In odd weight the projection of `ℂ` onto its real twist is `i` times the imaginary part. -/
theorem twistProj_ofStar_complex_of_odd {p : ℤ} (hp : Odd p) (z : ℂ) :
    (ofStar ℂ).twistProj p z = z.im * Complex.I := by
  rw [twistProj_apply, Int.negOnePow_odd p hp]
  apply Complex.ext <;> simp [← two_mul]

/-- The real numbers are the real twist of `ℂ` in weight `0`. The inverse is the real part. -/
noncomputable def realEquivTwistZero : ℝ ≃ₗ[ℝ] (ofStar ℂ).twist 0 :=
  .ofLinearMap
    (Complex.ofRealCLM.toLinearMap.codRestrict _ fun r ↦ by simp)
    (Complex.reLm ∘ₗ Submodule.subtype _)
    (LinearMap.ext fun z ↦ Subtype.ext <| by
      simpa using Complex.conj_eq_iff_re.1 (by simpa using (mem_twist _).1 z.property))
    (LinearMap.ext fun r ↦ by simp)

/-- The identification of `ℝ` with the real twist of `ℂ` in weight `0` is the inclusion of the real
numbers. -/
@[simp]
theorem coe_realEquivTwistZero (r : ℝ) : (realEquivTwistZero r : ℂ) = r :=
  (rfl)

/-- The identification of the real twist of `ℂ` in weight `0` with `ℝ` is the real part. -/
@[simp]
theorem realEquivTwistZero_symm_apply (z : (ofStar ℂ).twist 0) :
    realEquivTwistZero.symm z = (z : ℂ).re :=
  (rfl)

end TauCeti.Hodge.Conjugation
