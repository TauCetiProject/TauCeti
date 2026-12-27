/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Differentiating right translates

The value at `x` of the right translate of `f` by `g` is `f (x * g)`. Differentiate this
orbit map in `g` at one, in a direction `X`. This gives a function of `x` without putting
a topology on a space of functions. We use the convention of `mvfderiv`, which is zero
where the orbit map fails to be differentiable.
-/

public noncomputable section

open Manifold
open scoped Manifold

namespace TauCeti

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [Mul G] [One G] [TopologicalSpace G] [ChartedSpace H G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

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
  rw [rightTranslationDeriv_apply, mvfderiv_const]
  rfl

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
    smul_eq_mul, mul_comm]
  rfl

end TauCeti
