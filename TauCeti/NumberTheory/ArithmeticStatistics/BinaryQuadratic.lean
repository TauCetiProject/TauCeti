/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuadraticAlgebra
public import TauCeti.RingTheory.QuadraticAlgebra

/-!
# The algebra of a binary quadratic form

`adjoinRoot` presents the algebra of `ax² + bxy + cy²` by adjoining a root of
`X² + bX + ac`. The presentation `QuadraticAlgebra.equivAdjoinRoot` transports the
standard quadratic basis to `powerBasis`; `discr_eq` computes its discriminant
without a nonvanishing hypothesis on the coefficients.
-/

public section

open Polynomial

namespace TauCeti.BinaryQuadratic

variable {R : Type*} [CommRing R]

/-- The algebra of `ax² + bxy + cy²` presented by `X² + bX + ac`. -/
abbrev adjoinRoot (a b c : R) : Type _ :=
  AdjoinRoot (X ^ 2 + C b * X + C (a * c))

/-- The canonical power basis of `adjoinRoot a b c`, consisting of `1` and the class of `X`. -/
noncomputable def powerBasis (a b c : R) : PowerBasis R (adjoinRoot a b c) :=
  PowerBasis.map
    { gen := QuadraticAlgebra.omega
      dim := 2
      basis := QuadraticAlgebra.basis (-(a * c)) (-b)
      basis_eq_pow := Fin.forall_fin_two.2
        ⟨(QuadraticAlgebra.basis_apply_zero _ _).trans (pow_zero _).symm,
          QuadraticAlgebra.basis_apply_one.trans (pow_one _).symm⟩ }
    (QuadraticAlgebra.equivAdjoinRoot (a * c) b)

/-- The power basis of the binary quadratic algebra has `2` elements. -/
@[simp] theorem powerBasis_dim (a b c : R) : (powerBasis a b c).dim = 2 := by
  rw [powerBasis, PowerBasis.map_dim]

/-- The generator of the power basis is the class of `X`. -/
@[simp] theorem powerBasis_gen (a b c : R) :
    (powerBasis a b c).gen = AdjoinRoot.root (X ^ 2 + C b * X + C (a * c)) := by
  rw [powerBasis, PowerBasis.map_gen]
  apply (QuadraticAlgebra.equivAdjoinRoot (a * c) b).symm.injective
  rw [AlgEquiv.symm_apply_apply, QuadraticAlgebra.equivAdjoinRoot_symm_root]

/-- The discriminant of the canonical power basis is `b² - 4ac`. -/
theorem discr_eq (a b c : R) : Algebra.discr R (powerBasis a b c).basis = b ^ 2 - 4 * a * c := by
  calc
    Algebra.discr R (powerBasis a b c).basis =
        Algebra.discr R (QuadraticAlgebra.equivAdjoinRoot (a * c) b ∘
          QuadraticAlgebra.basis (-(a * c)) (-b)) := by
      rw [powerBasis, PowerBasis.map_basis]
      exact congrArg (Algebra.discr R) (Module.Basis.coe_map _ _)
    _ = Algebra.discr R (QuadraticAlgebra.basis (-(a * c)) (-b)) :=
      (Algebra.discr_eq_discr_of_algEquiv _ _).symm
    _ = b ^ 2 - 4 * a * c := by
      rw [Algebra.discr_quadraticAlgebra, QuadraticAlgebra.discr_def]
      ring

end TauCeti.BinaryQuadratic
