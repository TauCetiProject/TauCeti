/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Oscillator.Matrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Miller's coordinates for the oscillator group

Miller's matrix group `S₄` is the image of `Oscillator.toMatrixHom` in the group of invertible
complex matrices. Its coordinates differ from those on the covering group `Oscillator` only
in the rotation angle. The equivalence `TauCeti.Oscillator.millerEquiv` parametrizes this
image by a displacement, an angle modulo `2π` and a real central coordinate.
The surjective homomorphism is `toMatrixHom.toHomUnits.rangeRestrict`. By
`MonoidHom.ker_rangeRestrict`, `MonoidHom.ker_toHomUnits` and `toMatrix_eq_one_iff`,
its kernel consists of the full turns `(0, 2πk, 0)` for integers `k`.

The displacement can itself be written in polar form `2r exp(iθ)`. The two factors of `2`
cancel the divisor `4` in the central term of the product, giving the sine correction
in `TauCeti.Oscillator.polar_mul_polar`.

## References

* W. Miller, Jr., *Lie Theory and Special Functions*, Academic Press, 1968,
  §4-11, (4.95)–(4.96), p. 113, and §4-14, (4.120), p. 121.
-/

public section

noncomputable section

namespace TauCeti.Oscillator

open Complex
open scoped ComplexConjugate

/-- Two oscillators have the same matrix precisely when their displacements and central
coordinates agree and their rotation angles agree modulo `2π`. -/
theorem toMatrix_eq_toMatrix_iff {g h : Oscillator} :
    g.toMatrix = h.toMatrix ↔
      g.w = h.w ∧ (g.angle : Real.Angle) = h.angle ∧ g.delta = h.delta := by
  have ha : (Circle.exp (-g.angle) : ℂ) = Circle.exp (-h.angle) ↔
      (g.angle : Real.Angle) = h.angle := by
    rw [Circle.coe_inj, Circle.exp_neg, Circle.exp_neg, inv_inj]
    rw [← Real.Angle.toCircle_coe, ← Real.Angle.toCircle_coe]
    exact (Function.LeftInverse.injective
      (g := fun z : Circle => ((z : ℂ).arg : Real.Angle)) Real.Angle.arg_toCircle).eq_iff
  rw [toMatrix_def, toMatrix_def, ← ha]
  constructor
  · intro e
    have hw : g.w = h.w := by simpa using congrFun (congrFun e 1) 2
    refine ⟨hw, by simpa using congrFun (congrFun e 1) 1, ?_⟩
    simpa [hw] using congrFun (congrFun e 0) 2
  · rintro ⟨hw, he, hd⟩
    rw [hw, he, hd]

/-- Miller's (4.96) writes the correction to the central coordinate as an
antisymmetric difference of conjugate products. -/
theorem ofReal_mul_delta (g h : Oscillator) :
    ((g * h).delta : ℂ) = g.delta + (h.delta : ℂ) + I / 8 *
      (conj g.w * h.w * (Circle.exp (-g.angle) : ℂ) -
        g.w * conj h.w * (Circle.exp g.angle : ℂ)) := by
  have hc : conj (Circle.exp (-g.angle) : ℂ) = Circle.exp g.angle := by
    rw [← Circle.coe_inv_eq_conj, Circle.exp_neg, inv_inv]
  rw [mul_delta, ofReal_sub, ofReal_add, ofReal_div, im_eq_sub_conj]
  simp only [map_mul, starRingEnd_self_apply, hc, ofReal_ofNat]
  rw [← div_div, div_I]
  ring

private theorem rangeRestrict_eq_iff {g h : Oscillator} :
    toMatrixHom.toHomUnits.rangeRestrict g = toMatrixHom.toHomUnits.rangeRestrict h ↔
      g.w = h.w ∧ (g.angle : Real.Angle) = h.angle ∧ g.delta = h.delta := by
  simp only [Subtype.ext_iff, MonoidHom.coe_rangeRestrict, Units.ext_iff,
    MonoidHom.coe_toHomUnits, coe_toMatrixHom, toMatrix_eq_toMatrix_iff]

/-- Miller's coordinates on the matrix group `S₄`. The subgroup is the range of the
matrix homomorphism lifted to units. Its inverse parametrization takes any lift to
the covering group and reduces the angle modulo `2π`. -/
def millerEquiv : (ℂ × Real.Angle × ℝ) ≃ toMatrixHom.toHomUnits.range := by
  refine Equiv.ofBijective
    (fun p => toMatrixHom.toHomUnits.rangeRestrict ⟨p.1, p.2.1.toReal, p.2.2⟩) ?_
  constructor
  · rintro ⟨w, α, δ⟩ ⟨v, β, ε⟩ e
    simpa only [rangeRestrict_eq_iff, Real.Angle.coe_toReal, Prod.mk.injEq] using e
  · intro M
    obtain ⟨g, rfl⟩ := toMatrixHom.toHomUnits.rangeRestrict_surjective M
    exact ⟨(g.w, g.angle, g.delta), rangeRestrict_eq_iff.mpr
      ⟨rfl, Real.Angle.coe_toReal g.angle, rfl⟩⟩

/-- Evaluate Miller's parametrization using the principal representative of the angle. -/
theorem millerEquiv_apply (p : ℂ × Real.Angle × ℝ) :
    millerEquiv p = toMatrixHom.toHomUnits.rangeRestrict ⟨p.1, p.2.1.toReal, p.2.2⟩ :=
  (rfl)

/-- The canonical surjection onto the matrix group takes an oscillator to Miller's
coordinates with its rotation angle reduced modulo `2π`. -/
@[simp] theorem millerEquiv_symm_rangeRestrict (g : Oscillator) :
    millerEquiv.symm (toMatrixHom.toHomUnits.rangeRestrict g) =
      (g.w, (g.angle : Real.Angle), g.delta) := by
  rw [Equiv.symm_apply_eq]
  simp only [millerEquiv_apply, rangeRestrict_eq_iff, Real.Angle.coe_toReal, and_self]

/-- Miller's matrix (4.95) in reduced coordinates, with bottom right entry corrected
to `1`. The rotation factor is `exp(-iα)`. -/
theorem coe_millerEquiv_apply (w : ℂ) (α : Real.Angle) (δ : ℝ) :
    (millerEquiv (w, α, δ)).val.val =
      !![1, ((-α).toCircle : ℂ) * conj w / 2, (δ : ℂ) * I - (normSq w : ℂ) / 8;
        0, ((-α).toCircle : ℂ), -w / 2;
        0, 0, 1] := by
  rw [millerEquiv_apply, MonoidHom.coe_rangeRestrict, MonoidHom.coe_toHomUnits,
    coe_toMatrixHom, toMatrix_def]
  simp only [← Real.Angle.toCircle_coe, Real.Angle.coe_neg, Real.Angle.coe_toReal]

/-- The product in Miller's matrix group adds angles modulo `2π`, rotates the second
displacement and corrects the sum of the central coordinates by the signed area term. -/
theorem millerEquiv_mul_millerEquiv (w v : ℂ) (α β : Real.Angle) (δ ε : ℝ) :
    millerEquiv (w, α, δ) * millerEquiv (v, β, ε) =
      millerEquiv (w + ((-α).toCircle : ℂ) * v, α + β,
        δ + ε - (conj w * (((-α).toCircle : ℂ) * v)).im / 4) := by
  rw [← Equiv.symm_apply_eq, millerEquiv_apply, millerEquiv_apply, ← map_mul,
    millerEquiv_symm_rangeRestrict]
  simp only [mul_w, mul_angle, mul_delta, ← Real.Angle.toCircle_coe, Real.Angle.coe_neg,
    Real.Angle.coe_add, Real.Angle.coe_toReal]

/-- An oscillator with displacement `2r exp(iθ)`, rotation angle `α` and central coordinate
`δ`. This parametrization allows arbitrary real radii, including zero. -/
def polar (r θ α δ : ℝ) : Oscillator :=
  ⟨2 * r * (Circle.exp θ : ℂ), α, δ⟩

/-- The displacement has twice the radial parameter as its signed radius. -/
@[simp] theorem polar_w (r θ α δ : ℝ) :
    (polar r θ α δ).w = 2 * r * (Circle.exp θ : ℂ) := (rfl)

/-- The rotation angle is independent of the displacement angle. -/
@[simp] theorem polar_angle (r θ α δ : ℝ) : (polar r θ α δ).angle = α := (rfl)

/-- Passing to polar coordinates leaves the central coordinate unchanged. -/
@[simp] theorem polar_delta (r θ α δ : ℝ) : (polar r θ α δ).delta = δ := (rfl)

/-- Every oscillator has a polar presentation of nonnegative radius. -/
@[simp] theorem polar_norm_div_two_arg (g : Oscillator) :
    polar (‖g.w‖ / 2) g.w.arg g.angle g.delta = g := by
  apply Oscillator.ext
  · rw [polar_w, ← ofReal_ofNat, ← ofReal_mul, mul_div_cancel₀ _ two_ne_zero,
      Circle.coe_exp, norm_mul_exp_arg_mul_I]
  · exact polar_angle ..
  · exact polar_delta ..

/-- Miller's polar multiplication law (4.120) on the covering group. The displacement
divided by two is the sum of the two polar vectors after rotating the second by `-α₁`. -/
theorem polar_mul_polar (r₁ θ₁ α₁ δ₁ r₂ θ₂ α₂ δ₂ : ℝ) :
    polar r₁ θ₁ α₁ δ₁ * polar r₂ θ₂ α₂ δ₂ =
      ⟨2 * (r₁ * (Circle.exp θ₁ : ℂ) + r₂ * (Circle.exp (θ₂ - α₁) : ℂ)), α₁ + α₂,
       δ₁ + δ₂ + r₁ * r₂ * Real.sin (α₁ + θ₁ - θ₂)⟩ := by
  apply Oscillator.ext
  · simp only [mul_w, polar_w, polar_angle, sub_eq_add_neg, Circle.exp_add, Circle.coe_mul]
    ring
  · simp only [mul_angle, polar_angle]
  · simp only [mul_delta, polar_delta, polar_w, polar_angle]
    have h : conj (2 * r₁ * (Circle.exp θ₁ : ℂ)) *
        ((Circle.exp (-α₁) : ℂ) * (2 * r₂ * (Circle.exp θ₂ : ℂ))) =
        ↑(4 * r₁ * r₂) * (Circle.exp (-(α₁ + θ₁ - θ₂)) : ℂ) := by
      simp only [map_mul, map_ofNat, conj_ofReal, ← Circle.coe_inv_eq_conj,
        ← Circle.exp_neg, sub_eq_add_neg, neg_add, neg_neg, Circle.exp_add, Circle.coe_mul,
        ofReal_mul, ofReal_ofNat]
      ring
    rw [h, im_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_im, Real.sin_neg]
    ring

end TauCeti.Oscillator
