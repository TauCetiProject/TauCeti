/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.GradedSimple
public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.GradedDimension
public import TauCeti.RingTheory.MvPolynomial.Symmetric.GradedRank

/-!
# The normalized nilHecke coinvariant module

The nilHecke module `L(n)` is the polynomial coinvariant module shifted down by `n.choose 2`.
With variables of degree two, its Artin basis vectors have degrees
`2 * ∑ i, a i - n.choose 2`. Their degree generating function is the symmetric quantum
factorial `[n]!`, which is the rank-one character used in restrictions of KLR modules.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for `L(n)` and its graded dimension.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial PolynomialCoinvariant LaurentPolynomial CategoryTheory

open scoped Pointwise

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The bounded Artin monomials in the coinvariant module are homogeneous of twice their total
exponent. -/
theorem basisOfSymmetric_artinMonomialBasis_mem_coinvariantGrading (a : ArtinExponent n) :
    basisOfSymmetric (artinMonomialBasis R n) a ∈
      (coinvariantGrading R n).piece (2 * ∑ i : Fin n, (a i : ℤ)) := by
  rw [basisOfSymmetric_apply, artinMonomialBasis_apply]
  apply mk_mem_coinvariantGrading_piece
  have h := IsWeightedHomogeneous.prod Finset.univ
    (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) R) ^ (a i : ℕ))
    (fun i ↦ (a i : ℕ) • (2 : ℤ))
    (fun i _ ↦ (isWeightedHomogeneous_X R (fun _ ↦ (2 : ℤ)) i).pow _)
  simpa [nsmul_eq_mul, ← Finset.sum_mul, mul_comm] using h

variable (R n) in
/-- The normalized nilHecke coinvariant module `L(n)`, shifted down by `n.choose 2`.
Over a field it is simple, and its graded dimension is `[n]!`. -/
abbrev normalizedCoinvariantModule : GradedModuleCat (gradedPiece R n) :=
  (coinvariantModule R n).shiftObj (-(n.choose 2 : ℤ))

/-- In the normalized coinvariant module the Artin vector of exponent `a` has degree
`2 * ∑ i, a i - n.choose 2`. -/
theorem basisOfSymmetric_artinMonomialBasis_mem_normalizedCoinvariantModule (a : ArtinExponent n) :
    basisOfSymmetric (artinMonomialBasis R n) a ∈
      (normalizedCoinvariantModule R n).grading.piece
        (2 * ∑ i : Fin n, (a i : ℤ) - n.choose 2) := by
  rw [GradedModuleCat.mem_shiftObj_piece_iff]
  simpa only [sub_neg_eq_add, sub_add_cancel] using
    basisOfSymmetric_artinMonomialBasis_mem_coinvariantGrading (R := R) a

variable (K : Type*) [Field K] (n : ℕ)

/-- Over a field the normalized coinvariant module `L(n)` is simple. -/
theorem simple_normalizedCoinvariantModule : Simple (normalizedCoinvariantModule K n) :=
  GradedModuleCat.simple_of_isSimpleModule _

/-- The normalized nilHecke coinvariant module has graded dimension the symmetric quantum
factorial, including at zero strands. -/
-- The general shift rule already simplifies the left-hand side, so this is not a simp lemma.
theorem smulGradedDimension_normalizedCoinvariantModule :
    (normalizedCoinvariantModule K n).smulGradedDimension 1 = laurentQuantumFactorial n := by
  let M := normalizedCoinvariantModule K n
  have h := M.grading.gradedDimension_eq_sum_basis
    (basisOfSymmetric (artinMonomialBasis K n))
    (fun a ↦ 2 * ∑ i : Fin n, (a i : ℤ) - n.choose 2)
    (fun a ↦ basisOfSymmetric_artinMonomialBasis_mem_normalizedCoinvariantModule a)
    (by
      refine ⟨fun p ↦ inferInstance, M.grading.finite_piece_ne_bot.subset ?_⟩
      intro p hp hbot
      exact hp (by simp [hbot]))
  rw [sum_T_artinExponent_degree] at h
  ext p
  rw [GradedModuleCat.coeff_smulGradedDimension, one_smul]
  simpa only [coeff_gradedDimension] using congrArg (fun q : ℤ[T;T⁻¹] ↦ q.coeff p) h

end TauCeti.NilHeckeAlgebra
