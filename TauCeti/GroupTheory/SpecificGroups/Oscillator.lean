/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
import Mathlib.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.SpecificGroups.Heisenberg.HalfForm

/-!
# The oscillator group

The oscillator group is the semidirect product of the Heisenberg group of the complex plane
and the additive group of real angles acting by rotations. The construction uses the
bilinear-form Heisenberg group `LinearMap.BilinForm.Heisenberg` and `SemidirectProduct`.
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

attribute [local instance] trivialMulDistribMulAction

/-- The area form in the normalization of the oscillator group. -/
private noncomputable def area : LinearMap.BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun w v : ℂ => -(conj w * v).im / 2)
    (by intros; simp only [map_add, add_mul, Complex.add_im]; ring)
    (by intros; simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring)
    (by intros; simp only [mul_add, Complex.add_im]; ring)
    (by intros; simp only [Complex.mul_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring)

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
    exact congrArg (fun z : ℂ => -z.im / 2) hxy)

/-- Real angles act as rotations by the negative angle on the Heisenberg group. -/
private noncomputable def rotation : Multiplicative ℝ →* MulAut area.Heisenberg :=
  (area.heisenbergAction.comp circleIsometry).comp
    (Circle.expHom.comp negAddMonoidHom).toMultiplicativeLeft

/-- Rotation leaves the central coordinate unchanged and rotates the displacement. -/
private theorem rotation_apply (a : Multiplicative ℝ) (p : area.Heisenberg) :
    rotation a p =
      ⟨p.left, Multiplicative.ofAdd ((Circle.exp (-a.toAdd) : ℂ) * p.right.toAdd)⟩ := by
  have h : area.heisenbergAction (circleIsometry (Circle.exp (-a.toAdd))) p =
      ⟨p.left, Multiplicative.ofAdd ((Circle.exp (-a.toAdd) : ℂ) * p.right.toAdd)⟩ := by
    exact area.heisenbergAction_apply (circleIsometry (Circle.exp (-a.toAdd))) p
  exact h

/-- Coordinates for the semidirect product used to transport the group structure. -/
private noncomputable def equivSemidirect :
    Oscillator ≃ area.Heisenberg ⋊[rotation] Multiplicative ℝ where
  toFun g :=
    ⟨⟨Multiplicative.ofAdd g.delta, Multiplicative.ofAdd g.w⟩, Multiplicative.ofAdd g.angle⟩
  invFun g := ⟨g.left.right.toAdd, g.right.toAdd, g.left.left.toAdd⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The group structure transported from the Heisenberg group acted on by real rotations. -/
@[no_expose] noncomputable instance : Group Oscillator := equivSemidirect.group

/-- The displacement of the identity is zero. -/
@[simp] theorem one_w : (1 : Oscillator).w = 0 := by rfl

/-- The angle of the identity is zero. -/
@[simp] theorem one_angle : (1 : Oscillator).angle = 0 := by rfl

/-- The central coordinate of the identity is zero. -/
@[simp] theorem one_delta : (1 : Oscillator).delta = 0 := by rfl

/-- Displacements add after rotating the second displacement by the negative first angle. -/
@[simp] theorem mul_w (g h : Oscillator) : (g * h).w = g.w + (Circle.exp (-g.angle) : ℂ) * h.w := by
  -- Compute the displacement in semidirect-product coordinates.
  change ((equivSemidirect g * equivSemidirect h).left.right).toAdd = _
  simp only [SemidirectProduct.mul_left, FactorSet.Extension.mul_right, rotation_apply]; rfl

/-- The angle coordinate is additive under multiplication. -/
@[simp] theorem mul_angle (g h : Oscillator) : (g * h).angle = g.angle + h.angle := by rfl

/-- The central coordinate gains the signed area term of the two translated displacements. -/
@[simp] theorem mul_delta (g h : Oscillator) :
    (g * h).delta = g.delta + h.delta -
      (conj g.w * ((Circle.exp (-g.angle) : ℂ) * h.w)).im / 4 := by
  calc
    (g * h).delta =
        g.delta + h.delta + area g.w ((Circle.exp (-g.angle) : ℂ) * h.w) / 2 := by
      -- Compute the central coordinate before expanding the area form.
      change ((equivSemidirect g * equivSemidirect h).left.left).toAdd = _
      simp only [SemidirectProduct.mul_left, LinearMap.BilinForm.Heisenberg.toAdd_mul_left,
        rotation_apply]; rfl
    _ = g.delta + h.delta + (-(conj g.w * ((Circle.exp (-g.angle) : ℂ) * h.w)).im / 2) / 2 :=
      rfl
    _ = _ := by ring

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
  have hx : g.x = h.x := congrArg (fun u : Oscillator => u.w.re) e
  have hy : g.y = h.y := congrArg (fun u : Oscillator => u.w.im) e
  have hd : -(g.z - g.x * g.y / 2) / 2 = -(h.z - h.x * h.y / 2) / 2 :=
    congrArg Oscillator.delta e
  apply HeisenbergGroup.ext hx hy
  rw [hx, hy] at hd
  linarith

/-- The image of the Heisenberg embedding consists of the oscillator elements with zero angle. -/
theorem mem_range_heisenbergToOscillator_iff {g : Oscillator} :
    g ∈ heisenbergToOscillator.range ↔ g.angle = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    rfl
  · intro h
    refine ⟨⟨g.w.re, g.w.im, -(2 * g.delta) + g.w.re * g.w.im / 2⟩, ?_⟩
    apply Oscillator.ext
    · exact Complex.ext rfl rfl
    · exact h.symm
    · simp only [heisenbergToOscillator_apply_delta]
      ring

end TauCeti
