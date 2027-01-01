/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differentiating right translates

The value at `x` of the right translate of `f` by `g` is `f (x * g)`. Differentiate this
orbit map in `g` at one, in a direction `X`. This gives a function of `x` without putting
a topology on a space of functions. We use the convention of `mvfderiv`, which is zero
where the orbit map fails to be differentiable.

The orbit map makes sense even on a monoid, as used in smooth coinduction. On a group
with differentiable left translations, `rightTranslationDeriv_eq_frameDeriv` identifies
this derivative with `frameDeriv` along the left-invariant vector field of `X`, and
`frameDeriv_mulInvariantVectorField_comp_mul_left` deduces that this derivative commutes with left
translations of any function.
-/

public noncomputable section

open Manifold
open scoped Manifold

namespace TauCeti

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

section

variable [Mul G] [One G]

/-- Differentiate `g ↦ f (x * g)` at one in direction `X` for each `x`. -/
def rightTranslationDeriv (X : TangentSpace I (1 : G)) (f : G → V) : G → V :=
  fun x ↦ mvfderiv I (fun g ↦ f (x * g)) 1 X

/-- The derivative of the orbit map evaluated at `x`. -/
theorem rightTranslationDeriv_apply (X : TangentSpace I (1 : G)) (f : G → V) (x : G) :
    rightTranslationDeriv X f x = mvfderiv I (fun g ↦ f (x * g)) 1 X :=
  (rfl)

/-- A constant function has zero derivative in every direction. -/
@[simp]
theorem rightTranslationDeriv_const (X : TangentSpace I (1 : G)) (v : V) :
    rightTranslationDeriv X (fun _ ↦ v) = 0 := by
  funext x
  rw [rightTranslationDeriv_apply, mvfderiv_const, zero_apply, Pi.zero_apply]

/-- The derivative in direction zero vanishes. -/
@[simp]
theorem rightTranslationDeriv_zero_direction (f : G → V) :
    rightTranslationDeriv (0 : TangentSpace I (1 : G)) f = 0 := by
  funext x
  rw [rightTranslationDeriv_apply, map_zero, Pi.zero_apply]

/-- Right differentiation is additive in the direction. -/
theorem rightTranslationDeriv_add_direction (X Y : TangentSpace I (1 : G)) (f : G → V) :
    rightTranslationDeriv (X + Y) f = rightTranslationDeriv X f + rightTranslationDeriv Y f := by
  funext x
  simp only [rightTranslationDeriv_apply, map_add, Pi.add_apply]

/-- Scaling the direction scales the result by the same scalar of the ground field. -/
theorem rightTranslationDeriv_smul_direction (a : 𝕜) (X : TangentSpace I (1 : G)) (f : G → V) :
    rightTranslationDeriv (a • X) f = a • rightTranslationDeriv X f := by
  funext x
  simp only [rightTranslationDeriv_apply, map_smul, Pi.smul_apply]

/-- Right differentiation commutes with multiplication by a constant coefficient. -/
theorem rightTranslationDeriv_const_smul {R : Type*} [DivisionSemiring R] [Module R V]
    [SMulCommClass 𝕜 R V] [ContinuousConstSMul R V]
    (X : TangentSpace I (1 : G)) (a : R) (f : G → V) :
    rightTranslationDeriv X (a • f) = a • rightTranslationDeriv X f := by
  funext x
  rw [rightTranslationDeriv_apply, Pi.smul_apply, rightTranslationDeriv_apply]
  exact DFunLike.congr_fun (mvfderiv_const_smul_field
    (I := I) (fun g ↦ f (x * g)) 1 a) X

/-- Right differentiation is additive if both orbit maps are differentiable at one. -/
theorem rightTranslationDeriv_add
    (X : TangentSpace I (1 : G)) {f g : G → V}
    (hf : ∀ x, MDifferentiableAt I 𝓘(𝕜, V) (fun a ↦ f (x * a)) 1)
    (hg : ∀ x, MDifferentiableAt I 𝓘(𝕜, V) (fun a ↦ g (x * a)) 1) :
    rightTranslationDeriv X (f + g) = rightTranslationDeriv X f + rightTranslationDeriv X g := by
  funext x
  simp only [rightTranslationDeriv_apply, Pi.add_apply]
  exact DFunLike.congr_fun (mvfderiv_fun_add (hf x) (hg x)) X

/-- A multiplicative function is an eigenfunction for right differentiation. Its
eigenvalue is its derivative at one in the chosen direction. -/
theorem rightTranslationDeriv_mulHom {R F : Type*} [NormedField R] [NormedAlgebra 𝕜 R]
    [FunLike F G R] [MulHomClass F G R] (X : TangentSpace I (1 : G)) (χ : F) :
    rightTranslationDeriv X (⇑χ : G → R) = mvfderiv I χ 1 X • ⇑χ := by
  funext x
  have h : (fun g ↦ χ (x * g)) = χ x • ⇑χ := by
    funext g
    exact map_mul χ x g
  rw [rightTranslationDeriv_apply, h, mvfderiv_const_smul_field, Pi.smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

end

/-- Right differentiation commutes with precomposition by a left translation. -/
theorem rightTranslationDeriv_comp_mul_left [Semigroup G] [One G] (X : TangentSpace I (1 : G))
    (f : G → V) (a : G) :
    rightTranslationDeriv X (fun y ↦ f (a * y)) = fun x ↦ rightTranslationDeriv X f (a * x) := by
  funext x
  simp only [rightTranslationDeriv_apply, mul_assoc]

/-- Differentiating the right translates of a function on a group is the same as
differentiating along the left-invariant vector field. If the function fails to be
differentiable at a point, both derivatives vanish there. -/
theorem rightTranslationDeriv_eq_frameDeriv [Group G]
    (hL : ∀ a : G, MDifferentiable I I (a * ·)) (X : GroupLieAlgebra I G) (f : G → V) :
    rightTranslationDeriv X f = frameDeriv I mulInvariantVectorField X f := by
  funext x
  rw [rightTranslationDeriv_apply, frameDeriv_apply]
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, V) f x
  · rw [mulInvariantVectorField]
    exact mvfderiv_comp_apply_of_eq 1 hf (hL x 1) (mul_one x) X
  have h : ¬ MDifferentiableAt I 𝓘(𝕜, V) (fun g ↦ f (x * g)) 1 := by
    intro hd
    apply hf
    simpa only [Function.comp_def, mul_inv_cancel_left] using
      hd.comp_of_eq x (hL x⁻¹ x) (inv_mul_cancel x)
  rw [mvfderiv_zero_of_not_mdifferentiableAt h, mvfderiv_zero_of_not_mdifferentiableAt hf,
    zero_apply, zero_apply]

/-- Differentiation along a left-invariant vector field commutes with precomposition by a left
translation, for every function `f`: `R_X (f (a ·)) = (R_X f) (a ·)`. -/
theorem frameDeriv_mulInvariantVectorField_comp_mul_left [Group G]
    (hL : ∀ a : G, MDifferentiable I I (a * ·)) (X : GroupLieAlgebra I G) (f : G → V) (a : G) :
    frameDeriv I mulInvariantVectorField X (fun x ↦ f (a * x)) =
      fun x ↦ frameDeriv I mulInvariantVectorField X f (a * x) := by
  rw [← rightTranslationDeriv_eq_frameDeriv hL, ← rightTranslationDeriv_eq_frameDeriv hL,
    rightTranslationDeriv_comp_mul_left]

end TauCeti
