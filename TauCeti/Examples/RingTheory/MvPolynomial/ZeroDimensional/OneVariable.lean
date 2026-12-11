/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.OneVariable
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.TraceForm
import Mathlib.RingTheory.Trace.Basic
import TauCeti.LinearAlgebra.Charpoly.Trace

/-!
# Multiplicities, characteristic polynomial and real trace form of a cubic quotient

The ideal `(x ^ 2 * (x - 1))` has multiplicity two at zero and one at one. Multiplication by the
variable class has characteristic polynomial `X ^ 2 * (X - 1)` and trace one, in agreement with
Stickelberger's formula. Over the reals the trace form of `1` has Gram matrix
`[[3, 1, 1], [1, 1, 1], [1, 1, 1]]` in the power basis and has type `(2, 0)`.

The signature counts the two distinct real points, while the quotient has dimension three.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorem 1.2 and
  formulas (1.2) and (1.3).
* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS 97, AMS, 2002, §2.3 and
  Theorem 2.8.
-/

public section

namespace TauCeti

open MvPolynomial

section Cubic

variable {R : Type*} [CommRing R]

private theorem uniqueAlgEquiv_X_sq_mul_X_sub_one :
    uniqueAlgEquiv R Unit (X () ^ 2 * (X () - 1)) =
      (Polynomial.X - Polynomial.C 0) ^ 2 * (Polynomial.X - Polynomial.C 1) := by
  rw [map_mul, map_pow, map_sub, map_one]
  simp

private theorem monic_uniqueAlgEquiv_X_sq_mul_X_sub_one :
    (uniqueAlgEquiv R Unit (X () ^ 2 * (X () - 1))).Monic := by
  rw [uniqueAlgEquiv_X_sq_mul_X_sub_one]
  exact ((Polynomial.monic_X_sub_C 0).pow 2).mul (Polynomial.monic_X_sub_C 1)

/-- The cubic quotient is a finite module over the base ring. -/
instance : Module.Finite R
    (MvPolynomial Unit R ⧸ Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit R)}) :=
  (quotientSpanPowerBasisOfMonic _ monic_uniqueAlgEquiv_X_sq_mul_X_sub_one).finite

/-- The cubic quotient is a free module over the base ring. -/
instance : Module.Free R
    (MvPolynomial Unit R ⧸ Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit R)}) :=
  .of_basis (quotientSpanPowerBasisOfMonic _ monic_uniqueAlgEquiv_X_sq_mul_X_sub_one).basis

/-- Multiplication by the variable class in the cubic quotient has characteristic polynomial
`X ^ 2 * (X - 1)`. -/
theorem charpoly_lmul_mk_X_span_X_sq_mul_X_sub_one :
    (Algebra.lmul R (MvPolynomial Unit R ⧸ Ideal.span {X () ^ 2 * (X () - 1)})
        (Ideal.Quotient.mk _ (X ()))).charpoly =
      (Polynomial.X ^ 2 * (Polynomial.X - 1) : Polynomial R) := by
  rw [charpoly_lmul_mk_X_span_singleton_of_monic _ monic_uniqueAlgEquiv_X_sq_mul_X_sub_one,
    uniqueAlgEquiv_X_sq_mul_X_sub_one]
  simp

private theorem natDegree_uniqueAlgEquiv_X_sq_mul_X_sub_one [Nontrivial R] :
    (uniqueAlgEquiv R Unit (X () ^ 2 * (X () - 1))).natDegree = 3 := by
  rw [uniqueAlgEquiv_X_sq_mul_X_sub_one,
    ((Polynomial.monic_X_sub_C (0 : R)).pow 2).natDegree_mul (Polynomial.monic_X_sub_C 1),
    (Polynomial.monic_X_sub_C (0 : R)).natDegree_pow, Polynomial.natDegree_X_sub_C,
    Polynomial.natDegree_X_sub_C]

/-- The cubic quotient has rank three over its base ring. -/
theorem finrank_quotient_span_X_sq_mul_X_sub_one [StrongRankCondition R] :
    Module.finrank R
      (MvPolynomial Unit R ⧸ Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit R)}) = 3 := by
  rw [finrank_quotient_span_singleton_of_monic _ monic_uniqueAlgEquiv_X_sq_mul_X_sub_one,
    natDegree_uniqueAlgEquiv_X_sq_mul_X_sub_one]

/-- Multiplication by the variable class in the cubic quotient has trace one, the sum of the
roots weighted by their multiplicities. -/
theorem trace_mk_X_span_X_sq_mul_X_sub_one :
    Algebra.trace R
      (MvPolynomial Unit R ⧸ Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit R)})
      (Ideal.Quotient.mk _ (X ())) = 1 := by
  nontriviality R
  rw [Algebra.trace_apply, LinearMap.trace_eq_neg_charpoly_nextCoeff,
    charpoly_lmul_mk_X_span_X_sq_mul_X_sub_one, ← Polynomial.C_1,
    (Polynomial.monic_X_pow 2).nextCoeff_mul (Polynomial.monic_X_sub_C 1),
    Polynomial.Monic.nextCoeff_pow Polynomial.monic_X, Polynomial.nextCoeff_X_sub_C]
  have hX : (Polynomial.X : Polynomial R).nextCoeff = 0 := by
    simpa using Polynomial.nextCoeff_X_sub_C (0 : R)
  simp [hX]

end Cubic

section Multiplicities

variable {K : Type*} [Field K]

/-- In the cubic quotient, the point multiplicity is two at zero, one at one, and zero at
every other point. -/
theorem pointMultiplicity_span_X_sq_mul_X_sub_one [DecidableEq K] (a : Unit → K) :
    pointMultiplicity (Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit K)}) a =
      if a () = 0 then 2 else if a () = 1 then 1 else 0 := by
  have hp := monic_uniqueAlgEquiv_X_sq_mul_X_sub_one (R := K)
  rw [uniqueAlgEquiv_X_sq_mul_X_sub_one] at hp
  rw [pointMultiplicity_span_singleton, uniqueAlgEquiv_X_sq_mul_X_sub_one,
    Polynomial.rootMultiplicity_mul hp.ne_zero]
  by_cases h : a () = 0
  · rw [h, Polynomial.rootMultiplicity_X_sub_C_pow, Polynomial.rootMultiplicity_X_sub_C]
    norm_num
  · rw [Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot.def, h]),
      Polynomial.rootMultiplicity_X_sub_C]
    simp [h]

/-- The point zero of the cubic ideal has multiplicity two. -/
theorem pointMultiplicity_span_X_sq_mul_X_sub_one_zero :
    pointMultiplicity (Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit K)}) 0 = 2 := by
  classical
  simp [pointMultiplicity_span_X_sq_mul_X_sub_one]

/-- The point one of the cubic ideal has multiplicity one. -/
theorem pointMultiplicity_span_X_sq_mul_X_sub_one_one :
    pointMultiplicity (Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit K)}) 1 = 1 := by
  classical
  simp [pointMultiplicity_span_X_sq_mul_X_sub_one]

/-- Every point other than zero and one has multiplicity zero for the cubic ideal. -/
theorem pointMultiplicity_span_X_sq_mul_X_sub_one_eq_zero_of_ne {a : Unit → K} (h₀ : a () ≠ 0)
    (h₁ : a () ≠ 1) :
    pointMultiplicity (Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit K)}) a = 0 := by
  classical
  simp [pointMultiplicity_span_X_sq_mul_X_sub_one, h₀, h₁]

end Multiplicities

/-- The basis `1, x, x²` of the real cubic quotient, indexed by `Fin 3`. -/
noncomputable def basisQuotientSpanXSqMulXSubOne :
    Module.Basis (Fin 3) ℝ
      (MvPolynomial Unit ℝ ⧸ Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit ℝ)}) := by
  let pb := quotientSpanPowerBasisOfMonic _ (monic_uniqueAlgEquiv_X_sq_mul_X_sub_one (R := ℝ))
  exact pb.basis.reindex (finCongr ((quotientSpanPowerBasisOfMonic_dim _ _).trans
    natDegree_uniqueAlgEquiv_X_sq_mul_X_sub_one))

/-- The basis vector with index `i` is the `i`th power of the variable class. -/
theorem basisQuotientSpanXSqMulXSubOne_apply (i : Fin 3) :
    basisQuotientSpanXSqMulXSubOne i =
      (Ideal.Quotient.mk
        (Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit ℝ)}) (X ())) ^ (i : ℕ) := by
  rw [basisQuotientSpanXSqMulXSubOne, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    quotientSpanPowerBasisOfMonic_gen]
  rfl

private theorem trace_pow_mk_X_span_X_sq_mul_X_sub_one (n : ℕ) :
    Algebra.trace ℝ
      (MvPolynomial Unit ℝ ⧸ Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit ℝ)})
      ((Ideal.Quotient.mk _ (X ())) ^ n) = if n = 0 then 3 else 1 := by
  let I := Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit ℝ)}
  let x := Ideal.Quotient.mk I (X ())
  have hx : x ^ 3 = x ^ 2 := by
    have hz : Ideal.Quotient.mk I (X () ^ 2 * (X () - 1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [map_mul, map_pow, map_sub, map_one] at hz
    change x ^ 2 * (x - 1) = 0 at hz
    linear_combination hz
  have htrace : Algebra.trace ℝ _ (x ^ 2) = 1 := by
    have hn : (x ^ 2 - x) ^ 2 = 0 := by
      have hx' : x ^ 4 = x ^ 2 := by rw [pow_succ, hx, ← pow_succ, hx]
      linear_combination hx' - 2 * hx
    have ht := (Algebra.isNilpotent_trace_of_isNilpotent (R := ℝ) ⟨2, hn⟩).eq_zero
    rwa [map_sub, sub_eq_zero, trace_mk_X_span_X_sq_mul_X_sub_one] at ht
  have hp (m : ℕ) : x ^ (m + 2) = x ^ 2 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [show m.succ + 2 = (m + 2) + 1 by omega, pow_succ, ih, ← pow_succ, hx]
  change Algebra.trace ℝ _ (x ^ n) = _
  rcases n with _ | _ | n
  · rw [pow_zero, ← map_one (algebraMap ℝ _), Algebra.trace_algebraMap,
      finrank_quotient_span_X_sq_mul_X_sub_one]
    norm_num
  · simp only [Nat.zero_add, pow_one, Nat.one_ne_zero, ite_false]
    exact trace_mk_X_span_X_sq_mul_X_sub_one
  · rw [hp, htrace, ite_eq_right (by omega)]

/-- The Gram matrix of the real trace form of `1` in the basis `1, x, x²`. -/
theorem toMatrix_traceFormOf_span_X_sq_mul_X_sub_one :
    LinearMap.BilinForm.toMatrix basisQuotientSpanXSqMulXSubOne
      ((Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit ℝ)}).traceFormOf 1) =
      !![3, 1, 1; 1, 1, 1; 1, 1, 1] := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, Ideal.traceFormOf_apply, map_one, one_mul,
    basisQuotientSpanXSqMulXSubOne_apply, basisQuotientSpanXSqMulXSubOne_apply,
    ← pow_add, trace_pow_mk_X_span_X_sq_mul_X_sub_one]
  fin_cases i <;> fin_cases j <;> norm_num

private def cubicTraceCoordinates : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun c := ![c 0, c 0 + c 1 + c 2, c 2]
  invFun c := ![c 0, c 1 - c 0 - c 2, c 2]
  left_inv c := by
    ext i
    fin_cases i <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  right_inv c := by
    ext i
    fin_cases i <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  map_add' c d := by
    ext i
    fin_cases i <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' r c := by
    ext i
    fin_cases i <;> simp [mul_add]

private theorem equivalent_traceFormOf_span_X_sq_mul_X_sub_one :
    QuadraticMap.Equivalent
      ((Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit ℝ)}).traceFormOf 1).toQuadraticMap
      (QuadraticMap.weightedSumSquares ℝ (![2, 1, 0] : Fin 3 → ℝ)) := by
  let b := basisQuotientSpanXSqMulXSubOne
  refine ⟨{ toLinearEquiv := b.equivFun.trans cubicTraceCoordinates, map_app' := ?_ }⟩
  intro v
  rw [LinearMap.BilinMap.toQuadraticMap_apply]
  set B := (Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit ℝ)}).traceFormOf 1
  have h i j : B (b i) (b j) = (!![3, 1, 1; 1, 1, 1; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    (LinearMap.BilinForm.toMatrix_apply b B i j).symm.trans
      (congrFun (congrFun toMatrix_traceFormOf_span_X_sq_mul_X_sub_one i) j)
  rw [← B.sum_repr_mul_repr_mul b v v]
  simp [h, Module.Basis.equivFun_apply, cubicTraceCoordinates, Finsupp.sum_fintype,
    Fin.sum_univ_three]
  ring

/-- The real trace form of `1` in the cubic quotient has two positive squares and no negative
squares. The Gram matrix reduces to the diagonal with entries `2, 1, 0`. -/
theorem sigPos_sigNeg_traceFormOf_span_X_sq_mul_X_sub_one :
    sigPos ((Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit ℝ)}).traceFormOf
      1).toQuadraticMap = 2 ∧
    sigNeg ((Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit ℝ)}).traceFormOf
      1).toQuadraticMap = 0 := by
  have h := equivalent_traceFormOf_span_X_sq_mul_X_sub_one
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares h,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares h]
  have hpos : {i : Fin 3 | 0 < (![2, 1, 0] : Fin 3 → ℝ) i} = {0, 1} := by
    ext i
    fin_cases i <;> norm_num
  have hneg : {i : Fin 3 | (![2, 1, 0] : Fin 3 → ℝ) i < 0} = ∅ := by
    ext i
    fin_cases i <;> norm_num
  rw [hpos, hneg, Set.ncard_pair (by decide), Set.ncard_empty]
  exact ⟨rfl, rfl⟩

/-- The real trace form of `1` has signature two, the number of distinct real points,
while the cubic quotient has dimension three. -/
theorem signature_traceFormOf_span_X_sq_mul_X_sub_one :
    (sigPos ((Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit ℝ)}).traceFormOf
        1).toQuadraticMap : ℤ) -
      sigNeg ((Ideal.span {(X () ^ 2 * (X () - 1) : MvPolynomial Unit ℝ)}).traceFormOf
        1).toQuadraticMap = 2 := by
  obtain ⟨hpos, hneg⟩ := sigPos_sigNeg_traceFormOf_span_X_sq_mul_X_sub_one
  rw [hpos, hneg]
  rfl

end TauCeti
