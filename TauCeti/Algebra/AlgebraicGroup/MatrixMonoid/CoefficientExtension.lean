/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.WordMonomial
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.BaseChange
import TauCeti.Algebra.HopfAlgebra.FiniteDual.BaseChange.Algebra

/-!
# Extension of coefficients for Schur algebras

The finite free homogeneous matrix coalgebra and its convolution dual both commute with
arbitrary scalar extension. The resulting algebra equivalence preserves dual monomials,
so their actions can be compared over different rings using the same exponent matrices.

See J. A. Green, *Polynomial Representations of GLₙ*, §2, for the coefficient description.
-/

public section

open scoped TensorProduct

namespace TauCeti.SchurAlgebra

open MatrixMonoid

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ)

/-- Scalar extension of the Schur algebra, dual to the comparison of homogeneous
matrix coordinates. This works even for non-flat extensions. -/
noncomputable def baseChangeAlgEquiv :
    S ⊗[R] SchurAlgebra R ι n ≃ₐ[S] SchurAlgebra S ι n := by
  let e := homogeneousSubcoalgebraBaseChangeEquiv R S ι n
  refine (ConvolutionDual.baseChangeAlgEquiv R S
    (homogeneousSubcoalgebra R ι n).toSubmodule).trans
      (AlgEquiv.ofAlgHom e.symm.toCoalgHom.convPrecomp e.toCoalgHom.convPrecomp ?_ ?_)
  all_goals
    apply AlgHom.ext
    intro f
    apply WithConv.ext
    ext x
    simp

/-- Scalar extension of the evaluation pairing on homogeneous coordinates. -/
@[simp]
theorem baseChangeAlgEquiv_tmul_apply (s t : S) (f : SchurAlgebra R ι n)
    (x : (homogeneousSubcoalgebra R ι n).toSubmodule) :
    baseChangeAlgEquiv R S ι n (s ⊗ₜ[R] f)
        (homogeneousSubcoalgebraBaseChangeEquiv R S ι n (t ⊗ₜ[R] x)) =
      s * t * algebraMap R S (f x) := by
  simp [baseChangeAlgEquiv]

/-- Evaluation on a monomial extends its coefficient along the ring map. -/
@[simp]
theorem baseChangeAlgEquiv_tmul_apply_basis (s : S) (f : SchurAlgebra R ι n)
    (m : {m : ι × ι →₀ ℕ // m.degree = n}) :
    baseChangeAlgEquiv R S ι n (s ⊗ₜ[R] f) (homogeneousSubcoalgebraBasis S ι n m) =
      s * algebraMap R S (f (homogeneousSubcoalgebraBasis R ι n m)) := by
  simpa using baseChangeAlgEquiv_tmul_apply R S ι n s 1 f
    (homogeneousSubcoalgebraBasis R ι n m)

variable {R S ι n} in
/-- Evaluating an extended functional on a word monomial extends its matrix entry. -/
@[simp]
theorem baseChangeAlgEquiv_tmul_apply_homogeneousWordMonomial
    (s : S) (f : SchurAlgebra R ι n) (I J : Fin n → ι) :
    baseChangeAlgEquiv R S ι n (s ⊗ₜ[R] f) (homogeneousWordMonomial S ι I J) =
      s * algebraMap R S (f (homogeneousWordMonomial R ι I J)) := by
  simp only [homogeneousWordMonomial_eq_basis, baseChangeAlgEquiv_tmul_apply_basis]

/-- The comparison preserves the dual monomial basis. -/
@[simp]
theorem baseChangeAlgEquiv_one_tmul_basis (m : {m : ι × ι →₀ ℕ // m.degree = n}) :
    baseChangeAlgEquiv R S ι n (1 ⊗ₜ[R] basis R ι n m) = basis S ι n m := by
  apply WithConv.ext
  apply (homogeneousSubcoalgebraBasis S ι n).ext
  intro k
  by_cases h : k = m <;> simp [h]

/-- The inverse comparison recovers the integral indexing of the dual basis. -/
@[simp]
theorem baseChangeAlgEquiv_symm_basis (m : {m : ι × ι →₀ ℕ // m.degree = n}) :
    (baseChangeAlgEquiv R S ι n).symm (basis S ι n m) = 1 ⊗ₜ[R] basis R ι n m := by
  rw [AlgEquiv.symm_apply_eq, baseChangeAlgEquiv_one_tmul_basis]

end TauCeti.SchurAlgebra
