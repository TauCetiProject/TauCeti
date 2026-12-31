/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.GradedSimple
public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.GradedDimension
public import TauCeti.RingTheory.MvPolynomial.Demazure.Staircase
public import TauCeti.QuantumGroups.QuantumInteger.Factorial

/-!
# The normalized nilHecke coinvariant module

Here `L(n)` denotes the nilHecke module obtained by shifting the polynomial coinvariant module
down by `n.choose 2`.
With variables of degree two, its Artin basis vectors have degrees
`2 * ∑ i, a i - n.choose 2`. Their degree generating function is the symmetric quantum
factorial `[n]!`, which is the rank-one character used in restrictions of KLR modules.
Before the shift, the coinvariant module has graded dimension `q^(n.choose 2) [n]!`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the coinvariant module as a simple nilHecke module, determined up to a grading
  shift. Their module `L(n)` starts in degree `0`; the shift by `-n(n-1)/2` is the symmetric
  normalization used here.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial PolynomialCoinvariant LaurentPolynomial CategoryTheory

open scoped Pointwise

/-- The quantum factorial enumerates the normalized degrees of the Artin monomials, when the
variables have degree two. -/
theorem sum_T_artinExponent_degree (n : ℕ) :
    (∑ a : ArtinExponent n, T (2 * (∑ i : Fin n, (a i : ℤ)) - n.choose 2)) =
      laurentQuantumFactorial n := by
  have hdegree (a : ArtinExponent n) :
      2 * (∑ i : Fin n, (a i : ℤ)) - n.choose 2 =
        ∑ i : Fin n, (2 * (a i : ℤ) + 1 - (n - i.val : ℕ)) := by
    have hbound : ∑ i : Fin n, (n - i.val - 1) = n.choose 2 := by
      simpa [Nat.sub_sub, Nat.choose_two_right, Finset.sum_range_id] using
        (sum_staircase (n := n))
    have h := congrArg (Nat.cast : ℕ → ℤ) hbound
    push_cast at h
    rw [← h, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    rw [Nat.cast_sub (by omega : 1 ≤ n - i.val)]
    ring
  simp_rw [hdegree, T_sum]
  rw [← Fintype.prod_sum (fun (i : Fin n) (j : Fin (n - i.val)) ↦
    (T (2 * (j : ℤ) + 1 - (n - i.val : ℕ)) : ℤ[T;T⁻¹]))]
  have hfactor (i : Fin n) :
      (∑ j : Fin (n - i.val), (T (2 * (j : ℤ) + 1 - (n - i.val : ℕ)) : ℤ[T;T⁻¹])) =
        laurentQuantumInteger (n - i.val : ℕ) := by
    rw [laurentQuantumInteger_natCast_eq_sum, ← Fin.sum_univ_eq_sum_range]
  simp_rw [hfactor]
  calc
    _ = ∏ i : Fin n, laurentQuantumInteger (i.val + 1) := by
      rw [← Equiv.prod_comp (Fin.revPerm (n := n))]
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    _ = laurentQuantumFactorial n := by
      rw [laurentQuantumFactorial_def, ← Fin.prod_univ_eq_prod_range]

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The bounded Artin monomials in the coinvariant module are homogeneous of twice their total
exponent. -/
theorem basisOfSymmetric_artinMonomialBasis_mem_coinvariantGrading_piece (a : ArtinExponent n) :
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

variable (R n) in
/-- The grading of the normalized coinvariant module is the coinvariant grading shifted by
`n.choose 2`; internal grading shifts have the opposite sign to module shifts. -/
theorem normalizedCoinvariantModule_grading :
    (normalizedCoinvariantModule R n).grading =
      (coinvariantGrading R n).shift (n.choose 2 : ℤ) := by
  simp [normalizedCoinvariantModule]

/-- In the normalized coinvariant module the Artin vector of exponent `a` has degree
`2 * ∑ i, a i - n.choose 2`. -/
theorem basisOfSymmetric_artinMonomialBasis_mem_normalizedCoinvariantModule_grading_piece
    (a : ArtinExponent n) :
    basisOfSymmetric (artinMonomialBasis R n) a ∈
      (normalizedCoinvariantModule R n).grading.piece
        (2 * ∑ i : Fin n, (a i : ℤ) - n.choose 2) := by
  rw [GradedModuleCat.mem_shiftObj_piece_iff]
  simpa only [sub_neg_eq_add, sub_add_cancel] using
    basisOfSymmetric_artinMonomialBasis_mem_coinvariantGrading_piece (R := R) a

variable (K : Type*) [Field K] (n : ℕ)

/-- Over a field the normalized coinvariant module `L(n)` is simple. -/
theorem simple_normalizedCoinvariantModule : Simple (normalizedCoinvariantModule K n) :=
  GradedModuleCat.simple_of_isSimpleModule _

/-- The coinvariant module has graded dimension `q^(n.choose 2) [n]!`. -/
@[simp]
theorem smulGradedDimension_coinvariantModule :
    (coinvariantModule K n).smulGradedDimension 1 =
      T (n.choose 2 : ℤ) * laurentQuantumFactorial n := by
  let M := coinvariantModule K n
  have h := M.grading.gradedDimension_eq_sum_basis
    (basisOfSymmetric (artinMonomialBasis K n))
    (fun a ↦ 2 * ∑ i : Fin n, (a i : ℤ))
    (fun a ↦ basisOfSymmetric_artinMonomialBasis_mem_coinvariantGrading_piece a)
    (by
      refine ⟨fun p ↦ inferInstance, M.grading.finite_piece_ne_bot.subset ?_⟩
      intro p hp hbot
      exact hp (by simp [hbot]))
  rw [← sum_T_artinExponent_degree, Finset.mul_sum]
  simp_rw [← T_add, add_sub_cancel]
  ext p
  rw [GradedModuleCat.coeff_smulGradedDimension, one_smul]
  simpa only [coeff_gradedDimension] using congrArg (fun q : ℤ[T;T⁻¹] ↦ q.coeff p) h

/-- The normalized nilHecke coinvariant module has graded dimension the symmetric quantum
factorial, including at zero strands. -/
theorem smulGradedDimension_normalizedCoinvariantModule :
    (normalizedCoinvariantModule K n).smulGradedDimension 1 = laurentQuantumFactorial n := by
  rw [GradedModuleCat.smulGradedDimension_shiftObj, smulGradedDimension_coinvariantModule,
    ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]

end TauCeti.NilHeckeAlgebra
