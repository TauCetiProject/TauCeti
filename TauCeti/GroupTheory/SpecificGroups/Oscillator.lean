/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.SpecificGroups.Heisenberg.HalfForm

/-!
# The oscillator group

The oscillator group is the semidirect product of the Heisenberg group of the complex plane
and the additive group of real angles acting by rotations. The construction uses the
bilinear-form Heisenberg group `LinearMap.BilinForm.Heisenberg` for a scaled complex area form,
and `SemidirectProduct`.
We use the coordinates of Miller,
*Lie Theory and Special Functions*, §4-11, (4.95)–(4.96), with the angle not reduced modulo
`2π`. The homomorphism `heisenbergToOscillator` identifies the real unitriangular Heisenberg
group with the zero-angle subgroup.
-/

public section

namespace TauCeti

open Complex
open scoped ComplexConjugate

/-- An element of the oscillator group, in complex displacement, real angle and central
coordinates. The angle is not taken modulo `2π`. -/
@[ext]
structure Oscillator where
  /-- The complex displacement. -/
  w : ℂ
  /-- The real rotation angle. -/
  angle : ℝ
  /-- The central coordinate. -/
  delta : ℝ

namespace Oscillator

/-- The coordinates `(w, α, δ)` of the oscillator group. -/
def equivProd : Oscillator ≃ ℂ × ℝ × ℝ where
  toFun g := (g.w, g.angle, g.delta)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivProd_apply (g : Oscillator) : equivProd g = (g.w, g.angle, g.delta) := (rfl)

@[simp]
theorem equivProd_symm_apply (p : ℂ × ℝ × ℝ) : equivProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := (rfl)

attribute [local instance] trivialMulDistribMulAction Complex.finrank_real_complex_fact

/-- The area form in the normalization of the oscillator group. -/
private noncomputable def area : LinearMap.BilinForm ℝ ℂ :=
  (-1 / 2 : ℝ) • Complex.orientation.areaForm

/-- The area form is minus half the imaginary part of the conjugate product. -/
@[simp] private theorem area_apply (w v : ℂ) : area w v = -(conj w * v).im / 2 := by
  rw [area, LinearMap.smul_apply, LinearMap.smul_apply, Complex.areaForm, smul_eq_mul]
  ring

/-- Multiplication by a unit complex number preserves the area form. -/
private noncomputable def circleIsometry : Circle →* LinearMap.isometryGroup area :=
  ((Units.mulLeftLinearEquiv ℝ ℂ).comp Circle.toUnits).codRestrict _ (by
    intro u
    rw [LinearMap.mem_isometryGroup_iff]
    intro x y
    have hu : conj (u : ℂ) * (u : ℂ) = 1 := by
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    have hxy : conj ((u : ℂ) * x) * ((u : ℂ) * y) = conj x * y := by
      rw [map_mul]
      calc
        _ = (conj (u : ℂ) * (u : ℂ)) * (conj x * y) := by ring
        _ = _ := by rw [hu, one_mul]
    rw [area_apply, area_apply]
    exact congrArg (fun z : ℂ => -z.im / 2) hxy)

/-- Real angles act as rotations by the negative angle on the Heisenberg group. -/
private noncomputable def rotation : Multiplicative ℝ →* MulAut area.Heisenberg :=
  (area.heisenbergAction.comp circleIsometry).comp
    (Real.probChar.toAddMonoidHom.comp negAddMonoidHom).toMultiplicativeLeft

/-- Rotation leaves the central coordinate unchanged and rotates the displacement. -/
@[simp] private theorem rotation_apply (a : Multiplicative ℝ) (p : area.Heisenberg) :
    rotation a p =
      ⟨p.left, Multiplicative.ofAdd ((Circle.exp (-a.toAdd) : ℂ) * p.right.toAdd)⟩ := by
  rw [rotation]
  simp only [MonoidHom.comp_apply, AddMonoidHom.coe_toMultiplicativeLeft,
    Function.comp_apply, AddMonoidHom.comp_apply, AddChar.toAddMonoidHom_apply,
    Real.probChar_apply', negAddMonoidHom_apply,
    toMul_ofMul]
  exact area.heisenbergAction_apply (circleIsometry (Circle.exp (-a.toAdd))) p

/-- Coordinates for the semidirect product used to transport the group structure. -/
private noncomputable def equivSemidirect :
    Oscillator ≃ area.Heisenberg ⋊[rotation] Multiplicative ℝ where
  toFun g :=
    ⟨⟨Multiplicative.ofAdd g.delta, Multiplicative.ofAdd g.w⟩, Multiplicative.ofAdd g.angle⟩
  invFun g := ⟨g.left.right.toAdd, g.right.toAdd, g.left.left.toAdd⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The semidirect-product coordinates store the center and displacement on the left and the
angle on the right. -/
@[simp] private theorem equivSemidirect_apply (g : Oscillator) :
    equivSemidirect g =
      ⟨⟨Multiplicative.ofAdd g.delta, Multiplicative.ofAdd g.w⟩, Multiplicative.ofAdd g.angle⟩ :=
  rfl

/-- The group structure transported from the Heisenberg group acted on by real rotations. -/
@[no_expose] noncomputable instance : Group Oscillator := equivSemidirect.group

/-- The coordinate equivalence preserves the transported multiplication. -/
private theorem equivSemidirect_mul (g h : Oscillator) :
    equivSemidirect (g * h) = equivSemidirect g * equivSemidirect h := by
  rw [Equiv.mul_def equivSemidirect, Equiv.apply_symm_apply]

/-- The displacement of the identity is zero. -/
@[simp] theorem one_w : (1 : Oscillator).w = 0 := by rfl

/-- The angle of the identity is zero. -/
@[simp] theorem one_angle : (1 : Oscillator).angle = 0 := by rfl

/-- The central coordinate of the identity is zero. -/
@[simp] theorem one_delta : (1 : Oscillator).delta = 0 := by rfl

/-- Displacements add after rotating the second displacement by the negative first angle. -/
@[simp] theorem mul_w (g h : Oscillator) : (g * h).w = g.w + (Circle.exp (-g.angle) : ℂ) * h.w := by
  simpa only [equivSemidirect_apply, SemidirectProduct.mul_left,
    FactorSet.Extension.mul_right, rotation_apply, toAdd_mul, toAdd_ofAdd] using
    congrArg (fun p => p.left.right.toAdd) (equivSemidirect_mul g h)

/-- The angle coordinate is additive under multiplication. -/
@[simp] theorem mul_angle (g h : Oscillator) : (g * h).angle = g.angle + h.angle := by
  simpa only [equivSemidirect_apply, SemidirectProduct.mul_right,
    toAdd_mul, toAdd_ofAdd] using
    congrArg (fun p => p.right.toAdd) (equivSemidirect_mul g h)

/-- The central coordinates add with a correction: minus one quarter of the imaginary part of
the conjugate of the first displacement times the second displacement rotated by the negative
first angle. -/
@[simp] theorem mul_delta (g h : Oscillator) :
    (g * h).delta = g.delta + h.delta -
      (conj g.w * ((Circle.exp (-g.angle) : ℂ) * h.w)).im / 4 := by
  have hδ : (g * h).delta =
      g.delta + h.delta + area g.w ((Circle.exp (-g.angle) : ℂ) * h.w) / 2 := by
    simpa only [equivSemidirect_apply, SemidirectProduct.mul_left,
      LinearMap.BilinForm.Heisenberg.toAdd_mul_left, rotation_apply, toAdd_ofAdd]
      using congrArg (fun p => p.left.left.toAdd) (equivSemidirect_mul g h)
  rw [hδ, area_apply]
  ring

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

/-- Inversion negates the angle. -/
@[simp] theorem inv_angle (g : Oscillator) : (g⁻¹).angle = -g.angle := by
  have h : (g⁻¹).angle + g.angle = 0 := by
    simpa only [mul_angle, one_angle] using congrArg Oscillator.angle (inv_mul_cancel g)
  exact eq_neg_of_add_eq_zero_left h

/-- The inverse displacement is the negative displacement rotated by the original angle. -/
@[simp] theorem inv_w (g : Oscillator) : (g⁻¹).w = -(Circle.exp g.angle : ℂ) * g.w := by
  have h : (g⁻¹).w + (Circle.exp g.angle : ℂ) * g.w = 0 := by
    simpa only [mul_w, inv_angle, neg_neg, one_w] using congrArg Oscillator.w (inv_mul_cancel g)
  simpa only [neg_mul] using eq_neg_of_add_eq_zero_left h

/-- Inversion negates the central coordinate. -/
@[simp] theorem inv_delta (g : Oscillator) : (g⁻¹).delta = -g.delta := by
  have hw : (Circle.exp (-g.angle) : ℂ) * (g⁻¹).w = -g.w := by
    have h : g.w + (Circle.exp (-g.angle) : ℂ) * (g⁻¹).w = 0 := by
      simpa only [mul_w, one_w] using congrArg Oscillator.w (mul_inv_cancel g)
    exact eq_neg_of_add_eq_zero_right h
  have hδ : g.delta + (g⁻¹).delta = 0 := by
    simpa only [mul_delta, hw, mul_neg, ← Complex.normSq_eq_conj_mul_self, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_div, sub_zero, one_delta] using
      congrArg Oscillator.delta (mul_inv_cancel g)
  exact eq_neg_of_add_eq_zero_right hδ

end Oscillator

/-- The real unitriangular Heisenberg group embeds into the oscillator group. The central shift
`z - x * y / 2` changes the asymmetric Heisenberg cocycle into the alternating one. -/
noncomputable def heisenbergToOscillator : HeisenbergGroup ℝ →* Oscillator where
  toFun g := ⟨⟨g.x, g.y⟩, 0, -(g.z - g.x * g.y / 2) / 2⟩
  map_one' := by
    apply Oscillator.ext
    · apply Complex.ext <;> simp
    · simp
    · simp
  map_mul' g h := by
    apply Oscillator.ext
    · rw [Oscillator.mul_w]
      simp only [neg_zero, Circle.exp_zero, Circle.coe_one, one_mul]
      exact Complex.ext (HeisenbergGroup.mul_x g h) (HeisenbergGroup.mul_y g h)
    · rw [Oscillator.mul_angle]
      exact (add_zero (0 : ℝ)).symm
    · rw [Oscillator.mul_delta]
      simp only [neg_zero, Circle.exp_zero, Circle.coe_one, one_mul, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, HeisenbergGroup.mul_x, HeisenbergGroup.mul_y,
        HeisenbergGroup.mul_z]
      ring

/-- The embedding combines the two noncentral Heisenberg coordinates into one displacement. -/
@[simp] theorem heisenbergToOscillator_apply_w (g : HeisenbergGroup ℝ) :
    (heisenbergToOscillator g).w = ⟨g.x, g.y⟩ := by rfl

/-- The Heisenberg embedding has zero rotation angle. -/
@[simp] theorem heisenbergToOscillator_apply_angle (g : HeisenbergGroup ℝ) :
    (heisenbergToOscillator g).angle = 0 := by rfl

/-- The embedding shifts and rescales the central Heisenberg coordinate. -/
@[simp] theorem heisenbergToOscillator_apply_delta (g : HeisenbergGroup ℝ) :
    (heisenbergToOscillator g).delta = -(g.z - g.x * g.y / 2) / 2 := by rfl

/-- The Heisenberg embedding is injective. -/
theorem heisenbergToOscillator_injective : Function.Injective heisenbergToOscillator := by
  intro g h e
  have hw : (⟨g.x, g.y⟩ : ℂ) = ⟨h.x, h.y⟩ := by
    simpa only [heisenbergToOscillator_apply_w] using congrArg Oscillator.w e
  obtain ⟨hx, hy⟩ : g.x = h.x ∧ g.y = h.y := by
    simpa only [Complex.mk.injEq] using hw
  have hd : -(g.z - g.x * g.y / 2) / 2 = -(h.z - h.x * h.y / 2) / 2 := by
    simpa only [heisenbergToOscillator_apply_delta] using congrArg Oscillator.delta e
  apply HeisenbergGroup.ext hx hy
  rw [hx, hy] at hd
  linarith

/-- The image of the Heisenberg embedding consists of the oscillator elements with zero angle.
Use this lemma explicitly: `MonoidHom.mem_range` already simplifies the left-hand side. -/
theorem mem_range_heisenbergToOscillator_iff {g : Oscillator} :
    g ∈ heisenbergToOscillator.range ↔ g.angle = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact heisenbergToOscillator_apply_angle p
  · intro h
    refine ⟨⟨g.w.re, g.w.im, -(2 * g.delta) + g.w.re * g.w.im / 2⟩, ?_⟩
    apply Oscillator.ext
    · rw [heisenbergToOscillator_apply_w, Complex.eta]
    · rw [heisenbergToOscillator_apply_angle, h]
    · simp only [heisenbergToOscillator_apply_delta]
      ring

end TauCeti
