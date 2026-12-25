/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# The bialgebra of polynomials

The polynomial ring `R[X]` is the algebra of the additive monoid `ℕ` over `R`, and Mathlib's
bialgebra structure on monoid algebras makes it a bialgebra in which `X` is group-like
(`Polynomial.isGroupLikeElem_X`). It is the coordinate ring of the affine line with its
multiplication. Evaluation at a group-like element of an `R`-bialgebra is a homomorphism of
bialgebras (`Polynomial.aevalBialgHom`), and the counit of `R[X]` is evaluation at `1`
(`Polynomial.counitAlgHom_eq_aeval_one`).
-/

public section

open scoped Polynomial

namespace Polynomial

variable {R : Type*} [CommSemiring R]

/-- The variable is a group-like element of the bialgebra of polynomials. -/
@[simp]
theorem isGroupLikeElem_X : IsGroupLikeElem R (X : R[X]) :=
  AddMonoidAlgebra.isGroupLikeElem_single_one (A := R) 1

/-- The counit of the bialgebra of polynomials is evaluation at `1`. -/
theorem counitAlgHom_eq_aeval_one : Bialgebra.counitAlgHom R R[X] = aeval 1 :=
  algHom_ext (by simp [isGroupLikeElem_X.counit_eq_one])

variable {A : Type*} [Semiring A] [Bialgebra R A] {a : A}

/-- Evaluation at a group-like element, as a homomorphism of bialgebras. -/
noncomputable def aevalBialgHom (ha : IsGroupLikeElem R a) : R[X] →ₐc[R] A :=
  .ofAlgHom (aeval a) (algHom_ext (by simp [ha.counit_eq_one, isGroupLikeElem_X.counit_eq_one]))
    (algHom_ext (by simp [ha.comul_eq_tmul_self, isGroupLikeElem_X.comul_eq_tmul_self]))

/-- The homomorphism of algebras underlying `aevalBialgHom` is `aeval`. -/
@[simp]
theorem toAlgHom_aevalBialgHom (ha : IsGroupLikeElem R a) :
    (aevalBialgHom ha : R[X] →ₐ[R] A) = aeval a :=
  (rfl)

/-- `aevalBialgHom` evaluates polynomials. -/
@[simp]
theorem aevalBialgHom_apply (ha : IsGroupLikeElem R a) (p : R[X]) :
    aevalBialgHom ha p = aeval a p :=
  (rfl)

end Polynomial
