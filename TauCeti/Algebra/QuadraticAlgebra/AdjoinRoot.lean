/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Polynomial presentation of quadratic algebras

`TauCeti.QuadraticAlgebra.equivAdjoinRoot` identifies the two-coordinate model of a quadratic
algebra with the quotient by its monic quadratic relation, using the two universal properties.
-/

public section

open Polynomial

namespace TauCeti.QuadraticAlgebra

open _root_.QuadraticAlgebra

variable {R : Type*} [CommRing R]

/-- The class of `X` satisfies the quadratic relation with coefficients `-d` and `-b`. -/
theorem adjoinRoot_root_mul_root (d b : R) :
    AdjoinRoot.root (X ^ 2 + C b * X + C d) * AdjoinRoot.root (X ^ 2 + C b * X + C d) =
      (-d) • 1 + (-b) • AdjoinRoot.root (X ^ 2 + C b * X + C d) := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + C b * X + C d)
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at h
  simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_neg, mul_one]
  linear_combination h

/-- The generator `ω` of the quadratic algebra with coefficients `-d` and `-b`
annihilates the polynomial `X² + bX + d`. -/
theorem aeval_omega_quadratic (d b : R) :
    aeval (omega : _root_.QuadraticAlgebra R (-d) (-b)) (X ^ 2 + C b * X + C d) = 0 := by
  simp only [aeval_def, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, sq,
    omega_mul_omega_eq_algebraMap, map_neg]
  ring

/-- The quadratic algebra with relation `ω² + bω + d = 0` is the quotient by that relation. -/
noncomputable def equivAdjoinRoot (d b : R) :
    _root_.QuadraticAlgebra R (-d) (-b) ≃ₐ[R] AdjoinRoot (X ^ 2 + C b * X + C d) :=
  AlgEquiv.ofAlgHom (lift ⟨AdjoinRoot.root _, adjoinRoot_root_mul_root d b⟩)
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) omega (by
      simpa only [Algebra.toRingHom_ofId, ← aeval_def] using aeval_omega_quadratic d b))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, lift_apply_apply,
        re_omega, im_omega, zero_smul, one_smul, zero_add, AlgHom.id_apply]))
    (_root_.QuadraticAlgebra.algHom_ext (by
      simp only [AlgHom.comp_apply, lift_apply_apply, re_omega, im_omega, zero_smul,
        one_smul, zero_add, AdjoinRoot.liftAlgHom_root, AlgHom.id_apply]))

/-- The coordinates of `z` give its coefficients on `1` and the class of `X`. -/
@[simp] theorem equivAdjoinRoot_apply (d b : R) (z : _root_.QuadraticAlgebra R (-d) (-b)) :
    equivAdjoinRoot d b z = z.re • 1 + z.im • AdjoinRoot.root (X ^ 2 + C b * X + C d) := by
  rw [equivAdjoinRoot, AlgEquiv.ofAlgHom_apply, lift_apply_apply]

/-- The inverse presentation sends the class of `X` to `ω`. -/
@[simp] theorem equivAdjoinRoot_symm_root (d b : R) :
    (equivAdjoinRoot d b).symm (AdjoinRoot.root (X ^ 2 + C b * X + C d)) = omega := by
  apply (equivAdjoinRoot d b).injective
  simp only [AlgEquiv.apply_symm_apply, equivAdjoinRoot_apply, re_omega, im_omega,
    zero_smul, one_smul, zero_add]

/-- The inverse presentation evaluates a polynomial representative at `ω`. -/
@[simp] theorem equivAdjoinRoot_symm_mk (d b : R) (q : R[X]) :
    (equivAdjoinRoot d b).symm (AdjoinRoot.mk _ q) = aeval omega q := by
  rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, equivAdjoinRoot_symm_root]

end TauCeti.QuadraticAlgebra
