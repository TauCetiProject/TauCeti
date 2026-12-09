/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Upper triangular semi-invariants and dual Weyl modules

The column-degree and elementary-column-operation definition of `TauCeti.dualWeylModule`
agrees with the upper triangular semi-invariant description. A polynomial of shape `μ`
satisfies `f(Y * B) = (∏ i, B i i ^ μ.rowLen i) * f(Y)` for every upper triangular matrix
`B`, over every commutative algebra, exactly when it belongs to the dual Weyl module.
The diagonal entries need not be units, and the coefficient ring can have zero divisors.

The forward implication uses the standard bideterminant basis and the Schur action on
evaluation vectors. The converse tests the identity on a generic column scaling and a
generic elementary column addition. Thus the criterion is an identity of polynomials,
even over finite coefficient rings; testing only matrices over the coefficient ring
would not suffice.
-/

public section

open MvPolynomial Matrix

universe u v

namespace TauCeti.DualWeylModule

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  {N n : ℕ} {μ : YoungDiagram}

/-- A dual Weyl polynomial transforms under right multiplication by an upper triangular
matrix through the character given by its column degrees, over every commutative algebra. -/
theorem aeval_mul_upperTriangular (hμ : μ.colLen 0 ≤ n)
    {f : MvPolynomial (Fin N × Fin n) R}
    (hf : f ∈ dualWeylModule R N fun s : Fin n => μ.rowLen s)
    (Y : Matrix (Fin N) (Fin n) S) {B : Matrix (Fin n) (Fin n) S}
    (hB : B.IsUpperTriangular) :
    aeval (fun p => (Y * B) p.1 p.2) f =
      (∏ i : Fin n, B i i ^ μ.rowLen i) * aeval (fun p => Y p.1 p.2) f := by
  classical
  have hev : evalVector μ hμ (Y * B) =
      (∏ i : Fin n, B i i ^ μ.rowLen i) • evalVector μ hμ Y := by
    rw [← schurMatrix_mulVec_evalVector, evalVector_of_blockTriangular hμ hB,
      mulVec_smul, schurMatrix_mulVec_evalVector, Matrix.mul_one]
  rw [← sum_standardBasis_repr_smul hμ hf]
  simp only [map_sum, map_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hT := congrFun hev T
  simp only [evalVector_apply, Pi.smul_apply, smul_eq_mul] at hT
  have hT' : aeval (fun p => (Y * B) p.1 p.2) (bideterminant R μ hμ (ssytFilling T)) =
      (∏ i : Fin n, B i i ^ μ.rowLen i) *
        aeval (fun p => Y p.1 p.2) (bideterminant R μ hμ (ssytFilling T)) := by
    simpa only [aeval_def, eval₂_eq_eval_map, map_bideterminant] using hT
  simp [hT', Algebra.smul_def, mul_left_comm]

/-- The upper triangular semi-invariance identity over all commutative algebras detects
the elementary column-operation and column-degree conditions, for any degree vector. -/
theorem mem_dualWeylModule_of_forall_aeval_mul_upperTriangular
    {d : Fin n → ℕ} {f : MvPolynomial (Fin N × Fin n) R}
    (hf : ∀ (S : Type u) [CommRing S] [Algebra R S]
      (Y : Matrix (Fin N) (Fin n) S) (B : Matrix (Fin n) (Fin n) S),
      B.IsUpperTriangular → aeval (fun p => (Y * B) p.1 p.2) f =
        (∏ i : Fin n, B i i ^ d i) * aeval (fun p => Y p.1 p.2) f) :
    f ∈ dualWeylModule R N d := by
  classical
  let A := Polynomial (MvPolynomial (Fin N × Fin n) R)
  let Y : Matrix (Fin N) (Fin n) A := fun i j => Polynomial.C (X (i, j))
  have hC : aeval (fun p : Fin N × Fin n => Y p.1 p.2) f = Polynomial.C f := by
    simpa only [aeval_X_left_apply, Polynomial.CAlgHom_apply] using
      (comp_aeval_apply (f := X) (Polynomial.CAlgHom (R := R)
        (A := MvPolynomial (Fin N × Fin n) R)) f).symm
  rw [mem_dualWeylModule]
  constructor
  · intro m hm t
    have h := hf A Y (diagonal fun i => if i = t then Polynomial.X else 1)
      (blockTriangular_diagonal _)
    have hscale : aeval (fun p : Fin N × Fin n =>
        Polynomial.C (X p) * Polynomial.X ^ (if p.2 = t then 1 else 0)) f =
        Polynomial.X ^ d t * Polynomial.C f := by
      simp only [mul_diagonal, diagonal_apply_eq, hC] at h
      simpa only [Y, pow_ite, pow_one, pow_zero, mul_one, ite_pow, one_pow,
        Finset.prod_ite_eq', Finset.mem_univ, ite_true] using h
    rw [mul_comm (Polynomial.X ^ d t) (Polynomial.C f)] at hscale
    have hcomp := congrArg (fun p => p.coeff (d t)) hscale
    rw [coeff_aeval_C_X_mul_X_pow, Polynomial.coeff_C_mul_X_pow] at hcomp
    simp only [ite_true] at hcomp
    have hdeg := weightedHomogeneousComponent_isWeightedHomogeneous
      (w := fun p : Fin N × Fin n => if p.2 = t then 1 else 0) (d t) f
    rw [hcomp] at hdeg
    have hweight := hdeg (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type] using hweight
  · intro s t hst
    have h := hf A Y (transvection s t (Polynomial.X : A))
      (blockTriangular_transvection hst.le _)
    have hentry (p : Fin N × Fin n) :
        (Y * transvection s t (Polynomial.X : A)) p.1 p.2 =
          Polynomial.C (X p) + if p.2 = t then
            Polynomial.X * Polynomial.C (X (p.1, s)) else 0 := by
      by_cases hp : p.2 = t
      · subst hp
        rw [mul_transvection_apply_same]
        simp only [Y, ite_true]
      · rw [mul_transvection_apply_of_ne (hb := hp)]
        simp only [Y, hp, ite_false, add_zero]
    have hdiag (i : Fin n) : transvection s t (Polynomial.X : A) i i = 1 := by
      simp only [transvection, Matrix.add_apply, Matrix.one_apply_eq, single_apply]
      split_ifs with hs
      · exact (hst.ne (hs.1.trans hs.2.symm)).elim
      simp
    simpa only [hentry, hdiag, one_pow, Finset.prod_const_one, hC, one_mul,
      columnOperation_def] using h

/-- Dual Weyl polynomials of shape `μ` are exactly the upper triangular semi-invariants,
with the identity required over all commutative algebras rather than just on `R`-points. -/
theorem mem_dualWeylModule_iff_forall_aeval_mul_upperTriangular (hμ : μ.colLen 0 ≤ n)
    {f : MvPolynomial (Fin N × Fin n) R} :
    f ∈ dualWeylModule R N (fun s : Fin n => μ.rowLen s) ↔
      ∀ (S : Type u) [CommRing S] [Algebra R S]
        (Y : Matrix (Fin N) (Fin n) S) (B : Matrix (Fin n) (Fin n) S),
        B.IsUpperTriangular → aeval (fun p => (Y * B) p.1 p.2) f =
          (∏ i : Fin n, B i i ^ μ.rowLen i) * aeval (fun p => Y p.1 p.2) f := by
  exact ⟨fun hf _ _ _ Y _ hB => aeval_mul_upperTriangular hμ hf Y hB,
    mem_dualWeylModule_of_forall_aeval_mul_upperTriangular⟩

end TauCeti.DualWeylModule
