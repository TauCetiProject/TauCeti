/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# The discriminant of a matrix: separability, diagonal matrices and affine families

The discriminant `Matrix.discr` of a matrix is the discriminant of its characteristic polynomial.
Over an integral domain, a diagonal matrix has nonzero discriminant exactly when its diagonal
entries are distinct (`Matrix.discr_diagonal_ne_zero_iff`). The discriminant commutes with ring
maps (`Matrix.discr_map`). A scalar matrix of size at least two has discriminant zero
(`Matrix.discr_scalar`), so a matrix of nonzero discriminant is not scalar
(`Matrix.notMem_range_scalar_of_discr_ne_zero`). Over a field the discriminant is nonzero exactly
when the characteristic polynomial is separable (`Matrix.discr_ne_zero_iff`); for a `2 × 2` matrix
of determinant one this means that the trace is neither `2` nor `-2`
(`Matrix.separable_charpoly_iff_of_det_eq_one_fin_two`).

Let `S` be a commutative `R`-algebra. The entries of an `R`-affine family `x ↦ M + L x` of
matrices over `S` are affine in the parameters, so the discriminant is a polynomial in them with
coefficients in `S`. Every `R`-linear functional `S → R` of it, such as the real part when `S` is
`ℂ` and `R` is `ℝ`, is therefore a polynomial over `R` (`Matrix.exists_eval_eq_linearMap_discr`).
Its zero locus contains the matrices with a repeated characteristic root.

Over a field in which `2 ≠ 0`, the characteristic polynomial of a `2 × 2` matrix is irreducible
exactly when the discriminant is not a square (`Matrix.irreducible_charpoly_fin_two_iff`). Over a
real closed field, these are the matrices which Mathlib calls elliptic, those of negative
discriminant (`Matrix.isElliptic_iff_irreducible_charpoly`).

A real `2 × 2` matrix has no real eigenvalue exactly when its discriminant is negative
(`Matrix.forall_eval_charpoly_ne_zero_iff_discr_neg`); for `[[a, b], [c, d]]` this discriminant is
`(a - d) ^ 2 + 4 b c` (`Matrix.forall_eval_charpoly_ne_zero_iff_fin_two`).

This is the polynomial behind the null-set argument of Anderson, Guionnet and Zeitouni,
*An Introduction to Random Matrices* (2010), proof of Theorem 2.5.2.
-/

public section

namespace Matrix

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι]

/-- Over an integral domain, a diagonal matrix has nonzero discriminant exactly when its diagonal
entries are distinct. -/
theorem discr_diagonal_ne_zero_iff [CommRing R] [IsDomain R] {d : ι → R} :
    (diagonal d).discr ≠ 0 ↔ Function.Injective d := by
  have h := Multiset.discr_prod_X_sub_C_ne_zero_iff (Finset.univ.val.map d)
  rw [Multiset.map_map, Multiset.nodup_map_iff_inj_on Finset.univ.nodup] at h
  rw [discr, charpoly_diagonal, Finset.prod_eq_multiset_prod]
  exact h.trans (by simp [Function.Injective])

/-- **The discriminant of a matrix commutes with ring maps.** -/
theorem discr_map [CommRing R] [CommRing S] (M : Matrix ι ι R) (φ : R →+* S) :
    (M.map φ).discr = φ M.discr := by
  rw [discr, discr, charpoly_map, M.charpoly_monic.discr_map]

/-- A diagonal matrix of size at least two with constant diagonal has discriminant zero. -/
@[simp]
theorem discr_diagonal_const [CommRing R] [Nontrivial ι] (a : R) :
    (diagonal fun _ : ι ↦ a).discr = 0 := by
  have h : ¬(Finset.univ.val.map fun _ : ι ↦ a).Nodup := by
    rw [Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    exact fun h ↦ hij (h i (Finset.mem_univ i) j (Finset.mem_univ j) rfl)
  rw [discr, charpoly_diagonal, Finset.prod_eq_multiset_prod]
  simpa only [Multiset.map_map, Function.comp_def] using
    Multiset.discr_prod_X_sub_C_eq_zero_of_not_nodup h

/-- A scalar matrix of size at least two has discriminant zero. -/
theorem discr_scalar [CommRing R] [Nontrivial ι] (a : R) : (scalar ι a).discr = 0 := by
  rw [scalar_apply, discr_diagonal_const]

/-- A matrix of size at least two with nonzero discriminant is not scalar. -/
theorem notMem_range_scalar_of_discr_ne_zero [CommRing R] [Nontrivial ι] {M : Matrix ι ι R}
    (h : M.discr ≠ 0) : M ∉ Set.range (scalar ι) := by
  rintro ⟨a, rfl⟩
  exact h (discr_scalar a)

/-- Over a field, a matrix has nonzero discriminant exactly when its characteristic polynomial is
separable, that is, when its characteristic roots in an algebraic closure are pairwise
distinct. -/
theorem discr_ne_zero_iff {K : Type*} [Field K] {M : Matrix ι ι K} :
    M.discr ≠ 0 ↔ M.charpoly.Separable :=
  M.charpoly_monic.discr_ne_zero_iff

/-- A `2 × 2` matrix of determinant one over a field has distinct characteristic roots exactly
when its trace is neither `2` nor `-2`. This holds in every characteristic. -/
theorem separable_charpoly_iff_of_det_eq_one_fin_two {K : Type*} [Field K]
    {M : Matrix (Fin 2) (Fin 2) K} (hM : M.det = 1) :
    M.charpoly.Separable ↔ M.trace ≠ 2 ∧ M.trace ≠ -2 := by
  have h : M.discr = (M.trace - 2) * (M.trace + 2) := by
    rw [discr_fin_two, hM]
    ring
  rw [← discr_ne_zero_iff, h, mul_ne_zero_iff, sub_ne_zero, Ne, Ne, add_eq_zero_iff_eq_neg]

variable [CommSemiring R] [CommRing S] [Algebra R S]

/-- Along an `R`-affine family `x ↦ M + L x` of matrices over an `R`-algebra `S`, every
`R`-linear functional of the discriminant is a polynomial over `R` in the parameters. -/
theorem exists_eval_eq_linearMap_discr {κ : Type*} [Finite κ] (M : Matrix ι ι S)
    (L : (κ → R) →ₗ[R] Matrix ι ι S) (f : S →ₗ[R] R) :
    ∃ q : MvPolynomial κ R, ∀ x : κ → R,
      MvPolynomial.eval x q = f (M + L x).discr := by
  classical
  let _ := Fintype.ofFinite κ
  let N : Matrix ι ι (MvPolynomial κ S) := of fun i j ↦ MvPolynomial.C (M i j) +
    ∑ k, MvPolynomial.C (L (fun l ↦ if k = l then 1 else 0) i j) * MvPolynomial.X k
  obtain ⟨q, hq⟩ := MvPolynomial.exists_eval_eq_linearMap f N.charpoly.discr
  refine ⟨q, fun x ↦ ?_⟩
  have hN : N.map (MvPolynomial.eval (algebraMap R S ∘ x)) = M + L x := by
    rw [L.pi_apply_eq_sum_univ x]
    ext i j
    simp only [N, map_apply, of_apply, map_add, map_sum, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Function.comp_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply]
    simp only [Algebra.smul_def, mul_comm]
  rw [← hN, discr_map]
  exact hq x

section Irreducible

open Polynomial

variable {F : Type*} [Field F] {M : Matrix (Fin 2) (Fin 2) F}

/-- In characteristic different from two, the characteristic polynomial of a `2 × 2` matrix is
irreducible exactly when its discriminant is not a square. -/
theorem irreducible_charpoly_fin_two_iff [NeZero (2 : F)] :
    Irreducible M.charpoly ↔ ¬IsSquare M.discr := by
  have hdeg : M.charpoly.degree = 2 := by simp [charpoly_degree_eq_dim]
  have hnat : M.charpoly.natDegree = 2 := natDegree_eq_of_degree_eq_some hdeg
  rw [discr, isSquare_discr_iff_exists_isRoot_of_degree_eq_two hdeg,
    M.charpoly_monic.irreducible_iff_roots_eq_zero_of_degree_le_three hnat.ge (by lia),
    Multiset.eq_zero_iff_forall_notMem, not_exists]
  simp only [mem_roots M.charpoly_monic.ne_zero]

/-- Over a real closed field, a `2 × 2` matrix is elliptic exactly when its characteristic
polynomial is irreducible. -/
theorem isElliptic_iff_irreducible_charpoly {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {M : Matrix (Fin 2) (Fin 2) R} :
    M.IsElliptic ↔ Irreducible M.charpoly := by
  rw [irreducible_charpoly_fin_two_iff, ← IsRealClosed.nonneg_iff_isSquare, not_le, IsElliptic]

end Irreducible

section Real

open Polynomial

/-- A real `2 × 2` matrix has no real eigenvalue exactly when its discriminant
`trace M ^ 2 - 4 det M` is negative. The index type is any type with two elements, as for the
diagonal blocks `toSquareBlock` of a block triangular matrix. -/
theorem forall_eval_charpoly_ne_zero_iff_discr_neg (M : Matrix ι ι ℝ)
    (hι : Fintype.card ι = 2) : (∀ x : ℝ, M.charpoly.eval x ≠ 0) ↔ M.discr < 0 := by
  simp only [M.discr_of_card_eq_two hι, M.charpoly_of_card_eq_two hι, eval_add, eval_sub,
    eval_pow, eval_mul, eval_X, eval_C]
  refine ⟨fun h ↦ not_le.mp fun hd ↦ h ((M.trace + √(M.trace ^ 2 - 4 * M.det)) / 2) ?_,
    fun hd x hx ↦ ?_⟩
  · linear_combination Real.sq_sqrt hd / 4
  · -- `(2 x - trace M) ^ 2 = 4 (x ^ 2 - trace M x + det M) + discr M`.
    nlinarith [sq_nonneg (2 * x - M.trace)]

/-- A real `2 × 2` matrix `[[a, b], [c, d]]` has no real eigenvalue exactly when
`(a - d) ^ 2 + 4 b c < 0`. -/
theorem forall_eval_charpoly_ne_zero_iff_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ x : ℝ, M.charpoly.eval x ≠ 0) ↔ (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 < 0 := by
  have h : (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) =
      (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 := by ring
  rw [forall_eval_charpoly_ne_zero_iff_discr_neg M (Fintype.card_fin 2), discr_fin_two,
    trace_fin_two, det_fin_two, h]

end Real

end Matrix
