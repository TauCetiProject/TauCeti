/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.RingTheory.Polynomial.RootEnumeration
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Block
import TauCeti.Analysis.Polynomial.RealRoots.Irreducible
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import TauCeti.Order.Monotone.FiberCard
import TauCeti.RingTheory.Polynomial.Monic.Roots

/-!
# Real Schur forms

A real square matrix need not be orthogonally similar to an upper triangular one: its nonreal
eigenvalues come in conjugate pairs, which no real triangular matrix carries on its diagonal. The
real substitute is a block upper triangular matrix with diagonal blocks of order one, carrying the
real eigenvalues, and of order two, each carrying a pair of conjugate nonreal eigenvalues. This
file sets up that normal form and proves that every real matrix has one, with the blocks in any
prescribed order. Two facts about real spectra enter.

* A real `2 × 2` matrix has no real eigenvalue exactly when the discriminant of its characteristic
  polynomial is negative; for `[[a, b], [c, d]]` this discriminant is `(a - d) ^ 2 + 4 b c`. This
  criterion, `Matrix.forall_eval_charpoly_ne_zero_iff_discr_neg`, is proved with the other facts
  about matrix discriminants in `TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant`.
* When all eigenvalues of a real matrix are real, the matrix is orthogonally similar to an upper
  triangular matrix with these eigenvalues on the diagonal, in any prescribed order. The spectrum
  is read in `ℂ`: the hypothesis is that `d` enumerates the complex roots of the characteristic
  polynomial with multiplicity (`Polynomial.IsRootEnumeration`).

The predicate `Matrix.IsRealSchurForm T b` says that `T` is in real Schur form for the block map
`b`, which assigns every index to a block: `b` is monotone, `T` is block upper triangular for `b`,
and every block has order one, or order two and no real eigenvalue. A real Schur form is upper
Hessenberg, and its nonzero entries below the diagonal lie in blocks of order two. Its
characteristic polynomial is the product of those of its diagonal blocks, which are irreducible
over `ℝ`; conversely a block upper triangular matrix with monotone blocks and irreducible
characteristic polynomials of the diagonal blocks is in real Schur form.

A real matrix `A` is orthogonally similar to a real Schur form for every way of writing its
characteristic polynomial as an ordered product of monic irreducible polynomials. In terms of
eigenvalues: the spectrum of `A` in `ℂ`, with multiplicity, is split into single real numbers and
pairs of conjugate nonreal numbers, and these are carried by the diagonal blocks in any prescribed
order.

## Main definitions

* `Matrix.IsRealSchurForm T b`: `T` is in real Schur form for the block map `b`.

## Main results

* `Matrix.exists_orthogonal_isUpperTriangular_diag_iff`: **real triangularization.** A real
  matrix `A` has an orthogonal `Q` with `Qᵀ A Q` upper triangular with diagonal `d` exactly when
  `d` enumerates the complex eigenvalues of `A` with multiplicity.
* `Matrix.IsRealSchurForm.charpoly_eq_prod`: the characteristic polynomial of a real Schur form is
  the product of those of its diagonal blocks.
* `Matrix.IsRealSchurForm.isUpperHessenberg`: a real Schur form is upper Hessenberg.
* `Matrix.IsRealSchurForm.card_eq_two_of_apply_ne_zero`: a nonzero entry below the diagonal lies
  in a block of order two.
* `Matrix.isRealSchurForm_iff_irreducible`: a matrix is in real Schur form for `b` exactly when
  `b` is monotone, the matrix is block upper triangular for `b`, and its diagonal blocks have
  irreducible characteristic polynomials.
* `Matrix.exists_orthogonal_isRealSchurForm`: **real Schur form.** Every real square matrix is
  orthogonally similar to a real Schur form.
* `Matrix.exists_orthogonal_isRealSchurForm_charpoly_iff`,
  `Matrix.exists_orthogonal_isRealSchurForm_aroots_iff`: **real Schur form with prescribed block
  order.** The diagonal blocks can be given any characteristic polynomials that are monic and
  irreducible with product the characteristic polynomial of the matrix, or any spectra that are
  single real numbers or pairs of conjugate nonreal numbers with sum the spectrum of the matrix.
* `Matrix.isRealSchurForm_id_iff`: the real Schur forms with blocks of order one only are the upper
  triangular matrices.
* `Matrix.isRealSchurForm_const_iff_discr_neg`: a real `2 × 2` matrix is a real Schur form with a
  single block exactly when its discriminant is negative.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985:
  Theorem 2.3.1 (p. 79) and Theorem 2.3.4 (p. 82).
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997: Theorem 4.3 (p. 147).
-/

public section

open ComplexConjugate Polynomial

namespace Matrix

/-- **Real triangularization.** A real matrix `A` is orthogonally similar to an upper triangular
matrix with diagonal `d` exactly when `d` enumerates the eigenvalues of `A` in `ℂ` with their
algebraic multiplicities. In particular, a real matrix whose eigenvalues are all real is
orthogonally similar to an upper triangular matrix with these eigenvalues on the diagonal, in any
prescribed order. -/
theorem exists_orthogonal_isUpperTriangular_diag_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    (∃ Q ∈ orthogonalGroup ι ℝ, (Qᵀ * A * Q).IsUpperTriangular ∧ (Qᵀ * A * Q).diag = d) ↔
      A.charpoly.IsRootEnumeration fun i ↦ (d i : ℂ) := by
  refine Iff.trans ?_ (A.charpoly_monic.isRootEnumeration_algebraMap_comp_iff
    A.charpoly_natDegree_eq_dim.le (FaithfulSMul.algebraMap_injective ℝ ℂ)).symm
  rw [← exists_unitary_isUpperTriangular_diag_iff]
  simp only [Subtype.exists, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    exists_prop]

section RealSchurForm

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]

/-- `T` is in **real Schur form** for the block map `b : ι → α`, which assigns every index to a
block: `b` is monotone, `T` is block upper triangular for `b`, and every block has one index, or
two indices and a diagonal block `T.toSquareBlock b a` without real eigenvalues. Every `a : α`
is a block, so `b` is onto. -/
structure IsRealSchurForm [Preorder ι] (T : Matrix ι ι ℝ) (b : ι → α) : Prop where
  /-- The blocks are intervals of indices, in increasing order. -/
  monotone : Monotone b
  /-- The entries below the diagonal blocks vanish. -/
  blockTriangular : T.BlockTriangular b
  /-- Every block has order one, or order two and no real eigenvalue. -/
  card_eq_one_or : ∀ a, Fintype.card {i // b i = a} = 1 ∨
    Fintype.card {i // b i = a} = 2 ∧ ∀ x : ℝ, (T.toSquareBlock b a).charpoly.eval x ≠ 0

namespace IsRealSchurForm

variable [Preorder ι] {T : Matrix ι ι ℝ} {b : ι → α}

/-- Every block of a real Schur form has at most two indices. -/
theorem card_le_two (hT : IsRealSchurForm T b) (a : α) : Fintype.card {i // b i = a} ≤ 2 := by
  rcases hT.card_eq_one_or a with h | h <;> omega

/-- Every block of a real Schur form is nonempty. -/
theorem surjective (hT : IsRealSchurForm T b) : Function.Surjective b := by
  intro a
  have : 0 < Fintype.card {i // b i = a} := by rcases hT.card_eq_one_or a with h | h <;> omega
  obtain ⟨⟨i, hi⟩⟩ := Fintype.card_pos_iff.mp this
  exact ⟨i, hi⟩

/-- The characteristic polynomial of a real Schur form is the product of the characteristic
polynomials of its diagonal blocks. -/
theorem charpoly_eq_prod [Fintype α] (hT : IsRealSchurForm T b) :
    T.charpoly = ∏ a, (T.toSquareBlock b a).charpoly :=
  hT.blockTriangular.charpoly_fintype

/-- A nonzero entry of a real Schur form on or below the diagonal lies in a diagonal block. -/
theorem eq_of_apply_ne_zero (hT : IsRealSchurForm T b) {i j : ι} (hji : j ≤ i)
    (h : T i j ≠ 0) : b i = b j :=
  ((hT.monotone hji).lt_or_eq.resolve_left fun hlt ↦ h (hT.blockTriangular hlt)).symm

/-- A nonzero entry of a real Schur form strictly below the diagonal lies in a block of order
two. -/
theorem card_eq_two_of_apply_ne_zero (hT : IsRealSchurForm T b) {i j : ι} (hji : j < i)
    (h : T i j ≠ 0) : Fintype.card {k // b k = b i} = 2 := by
  have hb := hT.eq_of_apply_ne_zero hji.le h
  refine le_antisymm (hT.card_le_two _) (Fintype.one_lt_card_iff.mpr ⟨⟨i, rfl⟩, ⟨j, hb.symm⟩, ?_⟩)
  simpa [Subtype.ext_iff] using hji.ne'

/-- A real Schur form is upper Hessenberg: since its blocks have at most two consecutive indices,
the entries more than one place below the diagonal lie below the diagonal blocks. -/
theorem isUpperHessenberg [SuccOrder ι] (hT : IsRealSchurForm T b) : T.IsUpperHessenberg := by
  refine isUpperHessenberg_iff.mpr fun i j hji ↦ ?_
  by_contra h
  have hj : j < Order.succ j :=
    Order.lt_succ_of_not_isMax (not_isMax_of_lt ((Order.le_succ j).trans_lt hji))
  have hb := hT.eq_of_apply_ne_zero (hj.trans hji).le h
  have hs : b (Order.succ j) = b j :=
    le_antisymm (hb ▸ hT.monotone hji.le) (hT.monotone hj.le)
  -- `j`, `succ j` and `i` are three distinct indices of the block of `j`.
  refine (hT.card_le_two (b j)).not_gt (Fintype.two_lt_card_iff.mpr
    ⟨⟨j, rfl⟩, ⟨Order.succ j, hs⟩, ⟨i, hb⟩, ?_, ?_, ?_⟩) <;>
    simp only [ne_eq, Subtype.mk.injEq]
  · exact hj.ne
  · exact (hj.trans hji).ne
  · exact hji.ne

end IsRealSchurForm

/-- A matrix is in real Schur form for `b` exactly when `b` is monotone, the matrix is block upper
triangular for `b`, and the characteristic polynomials of its diagonal blocks are irreducible. -/
theorem isRealSchurForm_iff_irreducible [Preorder ι] {T : Matrix ι ι ℝ} {b : ι → α} :
    IsRealSchurForm T b ↔ Monotone b ∧ T.BlockTriangular b ∧
      ∀ a, Irreducible (T.toSquareBlock b a).charpoly := by
  have key (a : α) : Irreducible (T.toSquareBlock b a).charpoly ↔
      Fintype.card {i // b i = a} = 1 ∨
        Fintype.card {i // b i = a} = 2 ∧ ∀ x, (T.toSquareBlock b a).charpoly.eval x ≠ 0 := by
    rw [irreducible_iff_natDegree_eq_one_or_natDegree_eq_two_and_forall_eval_ne_zero,
      charpoly_natDegree_eq_dim]
  exact ⟨fun h ↦ ⟨h.monotone, h.blockTriangular, fun a ↦ (key a).2 (h.card_eq_one_or a)⟩,
    fun h ↦ ⟨h.1, h.2.1, fun a ↦ (key a).1 (h.2.2 a)⟩⟩

/-- The real Schur forms whose blocks are the single indices are the upper triangular matrices. -/
@[simp]
theorem isRealSchurForm_id_iff [LinearOrder ι] {T : Matrix ι ι ℝ} :
    IsRealSchurForm T id ↔ T.IsUpperTriangular :=
  ⟨IsRealSchurForm.blockTriangular, fun h ↦ ⟨monotone_id, h, fun _ ↦ .inl (by simp)⟩⟩

/-- A real `2 × 2` matrix is a real Schur form with a single block exactly when its discriminant is
negative, that is, when it has no real eigenvalue. -/
theorem isRealSchurForm_const_iff_discr_neg [Preorder ι] (M : Matrix ι ι ℝ)
    (hι : Fintype.card ι = 2) : IsRealSchurForm M (fun _ ↦ ()) ↔ M.discr < 0 := by
  have hcard : Fintype.card {i // (fun _ : ι ↦ ()) i = ()} = 2 := by simp [hι]
  rw [← forall_eval_charpoly_ne_zero_iff_discr_neg M hι, ← charpoly_toSquareBlock_const M ()]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨monotone_const, fun _ _ h ↦ (lt_irrefl _ h).elim,
    fun _ ↦ .inr ⟨hcard, h⟩⟩⟩
  rcases h.card_eq_one_or () with h1 | h2
  · simp [hι] at h1
  · exact h2.2

end RealSchurForm

section Existence

variable {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α] [LinearOrder α]

/-- **Real Schur form with prescribed characteristic polynomials of the blocks.** A real matrix `A`
is orthogonally similar to a real Schur form whose diagonal block at `a` has characteristic
polynomial `p a` for every `a`, exactly when the `p a` are monic and irreducible and their product
is the characteristic polynomial of `A`. -/
theorem exists_orthogonal_isRealSchurForm_charpoly_iff (A : Matrix ι ι ℝ) (p : α → ℝ[X]) :
    (∃ Q ∈ orthogonalGroup ι ℝ, ∃ b : ι → α, IsRealSchurForm (Qᵀ * A * Q) b ∧
      ∀ a, ((Qᵀ * A * Q).toSquareBlock b a).charpoly = p a) ↔
    (∀ a, (p a).Monic ∧ Irreducible (p a)) ∧ A.charpoly = ∏ a, p a := by
  -- over `ℝ` the unitary group is the orthogonal group and `star Q` is `Qᵀ`
  have key (b : ι → α) :
      (∃ Q ∈ orthogonalGroup ι ℝ, (Qᵀ * A * Q).BlockTriangular b ∧
        ∀ a, ((Qᵀ * A * Q).toSquareBlock b a).charpoly = p a) ↔
      (∀ a, (p a).Monic ∧ (p a).natDegree = Fintype.card {i // b i = a}) ∧
        A.charpoly = ∏ a, p a := by
    simpa only [Subtype.exists, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      exists_prop] using exists_unitary_blockTriangular_charpoly_iff A b p
  constructor
  · rintro ⟨Q, hQ, b, hS, hp⟩
    refine ⟨fun a ↦ hp a ▸ ⟨charpoly_monic _, (isRealSchurForm_iff_irreducible.1 hS).2.2 a⟩, ?_⟩
    exact ((key b).1 ⟨Q, hQ, hS.blockTriangular, hp⟩).2
  · rintro ⟨hp, hA⟩
    have hsum : ∑ a, (p a).natDegree = Fintype.card ι := by
      rw [← A.charpoly_natDegree_eq_dim, hA, natDegree_prod_of_monic _ _ fun a _ ↦ (hp a).1]
    obtain ⟨b, ⟨hb, hcard⟩, -⟩ := TauCeti.existsUnique_monotone_card_fiber hsum
    obtain ⟨Q, hQ, hQT, hQp⟩ := (key b).2
      ⟨fun a ↦ ⟨(hp a).1, by rw [Fintype.card_subtype, hcard]⟩, hA⟩
    exact ⟨Q, hQ, b, isRealSchurForm_iff_irreducible.2
      ⟨hb, hQT, fun a ↦ hQp a ▸ (hp a).2⟩, hQp⟩

/-- **Real Schur form with prescribed block order.** A real matrix `A` is orthogonally similar to a
real Schur form whose diagonal block at `a` has spectrum `s a` for every `a`, exactly when every
`s a` is a single real number or a pair of conjugate nonreal numbers and the `s a` add up to the
spectrum of `A`. Spectra are the multisets of roots in `ℂ` of characteristic polynomials. -/
theorem exists_orthogonal_isRealSchurForm_aroots_iff (A : Matrix ι ι ℝ) (s : α → Multiset ℂ) :
    (∃ Q ∈ orthogonalGroup ι ℝ, ∃ b : ι → α, IsRealSchurForm (Qᵀ * A * Q) b ∧
      ∀ a, ((Qᵀ * A * Q).toSquareBlock b a).charpoly.aroots ℂ = s a) ↔
    (∀ a, (∃ r : ℝ, s a = {(r : ℂ)}) ∨ ∃ z : ℂ, z.im ≠ 0 ∧ s a = {z, conj z}) ∧
      ∑ a, s a = A.charpoly.aroots ℂ := by
  simp_rw [← exists_monic_irreducible_aroots_eq_iff]
  constructor
  · rintro ⟨Q, hQ, b, hS, hs⟩
    obtain ⟨hp, hA⟩ := (exists_orthogonal_isRealSchurForm_charpoly_iff A _).1
      ⟨Q, hQ, b, hS, fun _ ↦ rfl⟩
    refine ⟨fun a ↦ ⟨_, (hp a).1, (hp a).2, hs a⟩, ?_⟩
    rw [hA, aroots_prod _ _ fun a _ ↦ ((hp a).1.map _).ne_zero]
    exact Finset.sum_congr rfl fun a _ ↦ (hs a).symm
  · rintro ⟨h, hsum⟩
    choose p hpm hp hs using h
    have hprod : (∏ a, p a).Monic := monic_prod_of_monic _ _ fun a _ ↦ hpm a
    have hA : A.charpoly = ∏ a, p a := by
      refine A.charpoly_monic.eq_of_aroots_eq (K := ℂ) hprod (IsAlgClosed.splits _)
        (IsAlgClosed.splits _) ?_
      rw [← hsum, aroots_prod _ _ fun a _ ↦ ((hpm a).map _).ne_zero]
      exact Finset.sum_congr rfl fun a _ ↦ (hs a).symm
    obtain ⟨Q, hQ, b, hS, hQp⟩ := (exists_orthogonal_isRealSchurForm_charpoly_iff A p).2
      ⟨fun a ↦ ⟨hpm a, hp a⟩, hA⟩
    exact ⟨Q, hQ, b, hS, fun a ↦ by rw [hQp, hs]⟩

/-- **Real Schur form.** Every real square matrix is orthogonally similar to a real Schur form. The
order of the blocks can be prescribed, see `Matrix.exists_orthogonal_isRealSchurForm_aroots_iff`. -/
theorem exists_orthogonal_isRealSchurForm (A : Matrix ι ι ℝ) :
    ∃ Q ∈ orthogonalGroup ι ℝ, ∃ (k : ℕ) (b : ι → Fin k), IsRealSchurForm (Qᵀ * A * Q) b := by
  classical
  -- the blocks are the irreducible factors of the characteristic polynomial, in some order
  let m := UniqueFactorizationMonoid.normalizedFactors A.charpoly
  obtain ⟨p, hp⟩ := m.exists_map_univ_eq (X := Fin m.card) (by simp)
  have hmem (a : Fin m.card) : (p a).Monic ∧ Irreducible (p a) := by
    have ha : p a ∈ m := hp ▸ Multiset.mem_map_of_mem p (Finset.mem_univ a)
    rw [Polynomial.mem_normalizedFactors_iff A.charpoly_monic.ne_zero] at ha
    exact ⟨ha.2.1, ha.1⟩
  have hprod : A.charpoly = ∏ a, p a := by
    rw [Finset.prod_eq_multiset_prod, hp]
    simpa [A.charpoly_monic.leadingCoeff] using
      (leadingCoeff_mul_prod_normalizedFactors A.charpoly).symm
  obtain ⟨Q, hQ, b, hS, -⟩ :=
    (exists_orthogonal_isRealSchurForm_charpoly_iff A p).2 ⟨hmem, hprod⟩
  exact ⟨Q, hQ, _, b, hS⟩

end Existence

end Matrix
