/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.Topology.Algebra.MvPolynomial.Zariski.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Simultaneous generic ranks of polynomial matrix families

A matrix of multivariate polynomials gives a matrix over the coefficient field at each
parameter. The locus where its rank is at least a prescribed integer is polynomial Zariski
open. Over an infinite field, every nonempty such locus is dense, and the rank at a point over an
extension field is at most the rank at some point over the coefficient field
(`Matrix.exists_rank_map_aeval_le`).

For a matrix of univariate polynomials over a domain, injectivity of multiplication by the matrix
passes to its values at all but finitely many parameters
(`Matrix.eventually_cofinite_mulVec_injective_map_evalRingHom`): a nonzero maximal minor vanishes
only at its finitely many roots.

For finitely many polynomial matrix families, all their individually attained rank maxima
are attained simultaneously on an open dense set. Moreover, one nonzero polynomial has its
entire nonvanishing locus inside this set. Row and column types may depend on the family,
and empty matrix dimensions and empty families are allowed. Applied to minors of powers of
parameter-dependent operators, this is the finite intersection argument underlying generic
graded path ranks.

## References

* A. Zelevinsky, *Multisegment duality, canonical bases and total positivity*, Doc. Math.
  Extra Vol. ICM 1998, III, 409–417, §2.
* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1.
-/

public section

namespace Matrix

open MvPolynomial TauCeti Topology

variable {σ K m n : Type*} [Field K] [Finite m] [Finite n]

/-- The locus of a rank lower bound in a polynomial matrix family is polynomial Zariski open. -/
theorem isOpen_polynomialTopology_le_rank_map_eval (P : Matrix m n (MvPolynomial σ K))
    (r : ℕ) :
    IsOpen[polynomialTopology σ K] {x | r ≤ (P.map (eval x)).rank} := by
  classical
  let := polynomialTopology σ K
  simp_rw [le_rank_iff_exists_det_submatrix_ne_zero]
  simpa only [RingHom.map_det, RingHom.mapMatrix_apply, submatrix_map, Set.ofPred_exists] using
    isOpen_iUnion fun a : Fin r ↪ m ↦ isOpen_iUnion fun b : Fin r ↪ n ↦
      ((P.submatrix a b).det).isOpen_polynomialTopology_eval_ne_zero

omit [Finite n] in
/-- A polynomial matrix family attains its largest rank, over any field. -/
theorem exists_forall_rank_map_eval_le (P : Matrix m n (MvPolynomial σ K)) :
    ∃ x : σ → K, ∀ y : σ → K, (P.map (eval y)).rank ≤ (P.map (eval x)).rank := by
  classical
  let := Fintype.ofFinite m
  let f := fun x : σ → K ↦ (P.map (eval x)).rank
  have hf : (Set.range f).Finite :=
    (Set.finite_Iic (Nat.card m)).subset fun _ ⟨x, hx⟩ ↦
      hx ▸ (by
        simpa only [Set.mem_Iic, Nat.card_eq_fintype_card] using
          (P.map (eval x)).rank_le_card_height)
  obtain ⟨x, hx⟩ := (Set.range_nonempty f).csSup_mem hf
  exact ⟨x, fun y ↦ (le_csSup hf.bddAbove (Set.mem_range_self y)).trans_eq hx.symm⟩

/-- The full maximal-rank locus of a polynomial matrix family is polynomial Zariski open. -/
theorem isOpen_polynomialTopology_forall_rank_map_eval_le
    (P : Matrix m n (MvPolynomial σ K)) :
    IsOpen[polynomialTopology σ K]
      {x | ∀ y : σ → K, (P.map (eval y)).rank ≤ (P.map (eval x)).rank} := by
  obtain ⟨x₀, hx₀⟩ := P.exists_forall_rank_map_eval_le
  have h : {x | ∀ y : σ → K, (P.map (eval y)).rank ≤ (P.map (eval x)).rank} =
      {x | (P.map (eval x₀)).rank ≤ (P.map (eval x)).rank} := by
    ext x
    exact ⟨fun hx ↦ hx x₀, fun hx y ↦ (hx₀ y).trans hx⟩
  rw [h]
  exact P.isOpen_polynomialTopology_le_rank_map_eval _

variable [Infinite K]

/-- Every nonempty rank lower bound locus in a polynomial matrix family is dense in the
polynomial Zariski topology. -/
theorem dense_polynomialTopology_le_rank_map_eval (P : Matrix m n (MvPolynomial σ K))
    {r : ℕ} {x₀ : σ → K} (hx₀ : r ≤ (P.map (eval x₀)).rank) :
    @Dense (σ → K) (polynomialTopology σ K) {x | r ≤ (P.map (eval x)).rank} := by
  let := polynomialTopology σ K
  have := irreducibleSpace_polynomialTopology (σ := σ) (R := K)
  exact (P.isOpen_polynomialTopology_le_rank_map_eval r).dense ⟨x₀, hx₀⟩

/-- **Extending the field does not raise the generic rank.** Over an infinite field `K`, the rank of
a matrix of polynomials at a point with coordinates in an extension field `A` is at most its rank
at some point with coordinates in `K`. -/
theorem exists_rank_map_aeval_le {A : Type*} [Field A] [Algebra K A]
    (P : Matrix m n (MvPolynomial σ K)) (a : σ → A) :
    ∃ x : σ → K, (P.map (aeval a)).rank ≤ (P.map (eval x)).rank := by
  classical
  obtain ⟨r, c, hrc⟩ := le_rank_iff_exists_det_submatrix_ne_zero.1 (P.map (aeval a)).rank.le_refl
  rw [submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det] at hrc
  -- A minor that is nonzero at `a` is a nonzero polynomial, so it is nonzero at a point over `K`.
  obtain ⟨x, hx⟩ : ∃ x, eval x (P.submatrix r c).det ≠ 0 := by
    by_contra! h
    have h0 : (P.submatrix r c).det = 0 := MvPolynomial.funext fun x ↦ by rw [h, map_zero]
    exact hrc (by rw [h0, map_zero])
  exact ⟨x, le_rank_iff_exists_det_submatrix_ne_zero.2
    ⟨r, c, by rwa [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]⟩⟩

omit [Infinite K] in
/-- A polynomial matrix family has a nonzero polynomial whose nonvanishing forces
maximal rank. -/
theorem exists_ne_zero_forall_rank_map_eval_le (P : Matrix m n (MvPolynomial σ K)) :
    ∃ q : MvPolynomial σ K, q ≠ 0 ∧
      ∀ x : σ → K, eval x q ≠ 0 →
        ∀ y : σ → K, (P.map (eval y)).rank ≤ (P.map (eval x)).rank := by
  obtain ⟨x₀, hx₀⟩ := P.exists_forall_rank_map_eval_le
  classical
  obtain ⟨a, b, hab⟩ := le_rank_iff_exists_det_submatrix_ne_zero.mp
    (le_refl (P.map (eval x₀)).rank)
  rw [← (eval x₀).map_det_submatrix] at hab
  refine ⟨(P.submatrix a b).det, ?_, fun x hx y ↦ (hx₀ y).trans ?_⟩
  · intro h
    simp [h] at hab
  · exact le_rank_iff_exists_det_submatrix_ne_zero.mpr
      ⟨a, b, by rwa [← (eval x).map_det_submatrix]⟩

section FiniteFamily

variable {ι : Type*} [Finite ι] {rows cols : ι → Type*}
  [∀ i, Finite (rows i)] [∀ i, Finite (cols i)]

omit [Infinite K] in
/-- One nonzero polynomial forces simultaneous maximal ranks in any finite collection of
polynomial matrix families, including the empty collection. -/
theorem exists_ne_zero_forall_forall_rank_map_eval_le
    (P : ∀ i, Matrix (rows i) (cols i) (MvPolynomial σ K)) :
    ∃ q : MvPolynomial σ K, q ≠ 0 ∧
      ∀ x : σ → K, eval x q ≠ 0 →
        ∀ i y, ((P i).map (eval y)).rank ≤ ((P i).map (eval x)).rank := by
  classical
  let := Fintype.ofFinite ι
  choose q hq hmax using fun i ↦ (P i).exists_ne_zero_forall_rank_map_eval_le
  refine ⟨∏ i, q i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hq i), ?_⟩
  intro x hx i y
  rw [map_prod, Finset.prod_ne_zero_iff] at hx
  exact hmax i x (hx i (Finset.mem_univ i)) y

omit [Infinite K] in
/-- The full simultaneous maximal-rank locus of finitely many polynomial matrix families is
polynomial Zariski open over any field. -/
theorem isOpen_polynomialTopology_forall_forall_rank_map_eval_le
    (P : ∀ i, Matrix (rows i) (cols i) (MvPolynomial σ K)) :
    IsOpen[polynomialTopology σ K]
      {x | ∀ i y, ((P i).map (eval y)).rank ≤ ((P i).map (eval x)).rank} := by
  let := polynomialTopology σ K
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ (P i).isOpen_polynomialTopology_forall_rank_map_eval_le

/-- The full simultaneous maximal-rank locus of finitely many polynomial matrix families over
an infinite field is dense in the polynomial Zariski topology. -/
theorem dense_polynomialTopology_forall_forall_rank_map_eval_le
    (P : ∀ i, Matrix (rows i) (cols i) (MvPolynomial σ K)) :
    @Dense (σ → K) (polynomialTopology σ K)
      {x | ∀ i y, ((P i).map (eval y)).rank ≤ ((P i).map (eval x)).rank} := by
  let := polynomialTopology σ K
  obtain ⟨q, hq, hmax⟩ := exists_ne_zero_forall_forall_rank_map_eval_le P
  exact ((q.dense_polynomialTopology_eval_ne_zero_iff).mpr hq).mono fun x hx ↦ hmax x hx

/-- Finitely many polynomial matrix families attain all their individual largest ranks at
one common parameter. -/
theorem exists_forall_forall_rank_map_eval_le
    (P : ∀ i, Matrix (rows i) (cols i) (MvPolynomial σ K)) :
    ∃ x : σ → K, ∀ i y, ((P i).map (eval y)).rank ≤ ((P i).map (eval x)).rank := by
  let := polynomialTopology σ K
  exact (dense_polynomialTopology_forall_forall_rank_map_eval_le P).nonempty

end FiniteFamily

section Univariate

/-- **Injectivity specializes generically.** If multiplication by a matrix `M` of univariate
polynomials over a domain is injective, then so is multiplication by its value
`M.map (Polynomial.evalRingHom t)` at all but finitely many parameters `t`. -/
theorem eventually_cofinite_mulVec_injective_map_evalRingHom {R l o : Type*} [CommRing R]
    [IsDomain R] [Fintype o] {M : Matrix l o (Polynomial R)} (hM : Function.Injective M.mulVec) :
    ∀ᶠ t in Filter.cofinite, Function.Injective (M.map (Polynomial.evalRingHom t)).mulVec := by
  classical
  -- A nonzero maximal minor of `M` stays nonzero away from its finitely many roots.
  obtain ⟨e, he⟩ := (mulVec_injective_iff.mp hM).exists_det_submatrix_ne_zero_of_col
  refine Filter.eventually_cofinite.2 ((Polynomial.finite_setOfPred_isRoot he).subset fun t ht ↦ ?_)
  by_contra hroot
  refine ht fun v w hvw ↦ ?_
  have hdet : ((M.map (Polynomial.evalRingHom t)).submatrix e id).det ≠ 0 := by
    rwa [← RingHom.map_det_submatrix]
  refine mulVec_injective_iff.mpr (linearIndependent_cols_of_det_ne_zero hdet) ?_
  funext i
  exact congrFun hvw (e i)

end Univariate

end Matrix
