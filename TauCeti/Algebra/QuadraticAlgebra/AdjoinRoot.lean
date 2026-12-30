/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.QuadraticAlgebra
public import TauCeti.Algebra.QuadraticAlgebra.Basic
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant

/-!
# Polynomial presentation of quadratic algebras

`TauCeti.QuadraticAlgebra.equivAdjoinRoot` identifies the two-coordinate model of a quadratic
algebra with the quotient by its monic quadratic relation, using the two universal properties.
It transports the standard quadratic basis to `adjoinRootBasis` and `adjoinRootPowerBasis`.
The discriminant of the transported basis is given by `discr_adjoinRootBasis`, and it is the square
of the class of the derivative of the relation (`adjoinRoot_mk_derivative_sq`).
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

/-- The class of the derivative of `X² + bX + d` squares to the discriminant `b² - 4d`. -/
theorem adjoinRoot_mk_derivative_sq (d b : R) :
    AdjoinRoot.mk (X ^ 2 + C b * X + C d) (derivative (X ^ 2 + C b * X + C d)) ^ 2 =
      algebraMap R (AdjoinRoot (X ^ 2 + C b * X + C d)) (b ^ 2 - 4 * d) := by
  have h := congrArg (AdjoinRoot.mk (X ^ 2 + C b * X + C d))
    (sq_derivative_quadratic_sub_mul_eq_C_discrim 1 b d)
  rwa [map_one, one_mul, map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero, map_pow,
    discrim, mul_one, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq] at h

/-- The quadratic algebra with relation `ω² + bω + d = 0` is the quotient by that relation. -/
noncomputable def equivAdjoinRoot (d b : R) :
    _root_.QuadraticAlgebra R (-d) (-b) ≃ₐ[R] AdjoinRoot (X ^ 2 + C b * X + C d) :=
  AlgEquiv.ofAlgHom (lift ⟨AdjoinRoot.root _, adjoinRoot_root_mul_root d b⟩)
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) omega (by
      -- Mathlib's `QuadraticAlgebra.aeval_omega_eq_zero`, with signs normalized.
      simpa only [Algebra.toRingHom_ofId, ← aeval_def, map_neg, neg_mul, sub_neg_eq_add] using
        aeval_omega_eq_zero (-d) (-b)))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, lift_omega, AlgHom.id_apply]))
    (_root_.QuadraticAlgebra.algHom_ext (by
      simp only [AlgHom.comp_apply, lift_omega, AdjoinRoot.liftAlgHom_root, AlgHom.id_apply]))

/-- The coordinates of `z` give its coefficients on `1` and the class of `X`. -/
@[simp] theorem _root_.QuadraticAlgebra.equivAdjoinRoot_apply (d b : R)
    (z : _root_.QuadraticAlgebra R (-d) (-b)) :
    equivAdjoinRoot d b z = z.re • 1 + z.im • AdjoinRoot.root (X ^ 2 + C b * X + C d) := by
  rw [equivAdjoinRoot, AlgEquiv.ofAlgHom_apply, lift_apply_apply]

/-- The presentation sends `ω` to the class of `X`. -/
theorem equivAdjoinRoot_omega (d b : R) :
    equivAdjoinRoot d b omega = AdjoinRoot.root (X ^ 2 + C b * X + C d) := by
  rw [equivAdjoinRoot, AlgEquiv.ofAlgHom_apply, lift_omega]

/-- The inverse presentation sends the class of `X` to `ω`. -/
@[simp] theorem equivAdjoinRoot_symm_root (d b : R) :
    (equivAdjoinRoot d b).symm (AdjoinRoot.root (X ^ 2 + C b * X + C d)) = omega := by
  rw [equivAdjoinRoot, AlgEquiv.ofAlgHom_symm_apply, AdjoinRoot.liftAlgHom_root]

/-- The inverse presentation evaluates a polynomial representative at `ω`. -/
@[simp] theorem equivAdjoinRoot_symm_mk (d b : R) (q : R[X]) :
    (equivAdjoinRoot d b).symm (AdjoinRoot.mk _ q) = aeval omega q := by
  rw [equivAdjoinRoot, AlgEquiv.ofAlgHom_symm_apply, AdjoinRoot.liftAlgHom_mk,
    Algebra.toRingHom_ofId, aeval_def]

/-- The basis `(1, X)` in the quotient by `X² + bX + d`. -/
noncomputable def adjoinRootBasis (d b : R) :
    Module.Basis (Fin 2) R (AdjoinRoot (X ^ 2 + C b * X + C d)) :=
  (_root_.QuadraticAlgebra.basis (-d) (-b)).map (equivAdjoinRoot d b).toLinearEquiv

/-- The first basis vector of the quadratic quotient is `1`. -/
@[simp] theorem adjoinRootBasis_zero (d b : R) : adjoinRootBasis d b 0 = 1 := by
  rw [adjoinRootBasis, Module.Basis.map_apply, basis_apply_zero,
    AlgEquiv.toLinearEquiv_apply, map_one]

/-- The second basis vector of the quadratic quotient is the class of `X`. -/
@[simp] theorem adjoinRootBasis_one (d b : R) :
    adjoinRootBasis d b 1 = AdjoinRoot.root (X ^ 2 + C b * X + C d) := by
  rw [adjoinRootBasis, Module.Basis.map_apply, basis_apply_one,
    AlgEquiv.toLinearEquiv_apply, equivAdjoinRoot_omega]

/-- The power basis of the quotient by `X² + bX + d`, generated by the class of `X`. -/
noncomputable def adjoinRootPowerBasis (d b : R) :
    PowerBasis R (AdjoinRoot (X ^ 2 + C b * X + C d)) where
  gen := AdjoinRoot.root _
  dim := 2
  basis := adjoinRootBasis d b
  basis_eq_pow := Fin.forall_fin_two.2
    ⟨(adjoinRootBasis_zero d b).trans (pow_zero _).symm,
      (adjoinRootBasis_one d b).trans (pow_one _).symm⟩

/-- The quadratic power basis has `2` elements. -/
@[simp] theorem adjoinRootPowerBasis_dim (d b : R) : (adjoinRootPowerBasis d b).dim = 2 := by
  rw [adjoinRootPowerBasis]

/-- The generator of the quadratic power basis is the class of `X`. -/
@[simp] theorem adjoinRootPowerBasis_gen (d b : R) :
    (adjoinRootPowerBasis d b).gen = AdjoinRoot.root (X ^ 2 + C b * X + C d) := by
  rw [adjoinRootPowerBasis]

/-- Reindexing the quadratic power basis by `Fin 2` recovers `adjoinRootBasis`. -/
@[simp] theorem adjoinRootPowerBasis_basis (d b : R) :
    (adjoinRootPowerBasis d b).basis.reindex (finCongr (adjoinRootPowerBasis_dim d b)) =
      adjoinRootBasis d b := by
  have h : finCongr (adjoinRootPowerBasis_dim d b) = Equiv.refl (Fin 2) := finCongr_refl _
  exact (congrArg (adjoinRootBasis d b).reindex h).trans (Module.Basis.reindex_refl _)

/-- The discriminant of the basis of the quotient by `X² + bX + d` is `b² - 4d`. -/
@[simp] theorem discr_adjoinRootBasis (d b : R) :
    Algebra.discr R (adjoinRootBasis d b) = b ^ 2 - 4 * d := by
  rw [adjoinRootBasis, Module.Basis.coe_map]
  calc
    _ = Algebra.discr R (_root_.QuadraticAlgebra.basis (-d) (-b)) :=
      (Algebra.discr_eq_discr_of_algEquiv _ (equivAdjoinRoot d b)).symm
    _ = b ^ 2 - 4 * d := by
      rw [Algebra.discr_quadraticAlgebra, discr_def]
      ring

end TauCeti.QuadraticAlgebra
