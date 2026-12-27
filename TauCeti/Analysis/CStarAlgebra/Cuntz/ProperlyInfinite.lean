/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.Cuntz.Projection
public import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit.Basic
public import TauCeti.Analysis.CStarAlgebra.Projection.Infinite
import TauCeti.Algebra.Order.Star.Basic

/-!
# The matrix form `p ⊕ p ≼ p` of proper infiniteness

A projection `p` of a C⋆-algebra `A` is properly infinite exactly when `p ⊕ p ≼ p`, that is, when
`diag(p, p)` is Cuntz subequivalent to `diag(p, 0)` in `M₂(A)` (Rørdam, §4.1). More generally,
for every finite index type `ι` and `i₀ : ι`, write `diag(p, …, p)` for the diagonal embedding of
`p` in `M_ι(A)` (`CStarMatrix.diagonalNonUnitalStarAlgHom`) and `p eᵢ₀ᵢ₀` for its corner
embedding at `i₀` (`CStarMatrix.singleNonUnitalStarAlgHom`). Then:

* a properly infinite projection satisfies `diag(p, …, p) ≼ p eᵢ₀ᵢ₀` for every finite `ι`
  (`TauCeti.IsProperlyInfiniteProjection.cuntzLE_diagonal_single`): any finite number of copies
  of `p` fit under `p`;
* conversely, if `ι` has at least two elements, `diag(p, …, p) ≼ p eᵢ₀ᵢ₀` forces `p` to be
  properly infinite (`TauCeti.isProperlyInfiniteProjection_iff_cuntzLE_diagonal_single`).

For `ι = Fin 2` and `i₀ = 0` this is the statement `p ⊕ p ≼ p ⊕ 0`. Nonzeroness is not part of
either side: `p = 0` is properly infinite and satisfies `0 ⊕ 0 ≼ 0`.

For projections, Cuntz subequivalence is attained by a single compression
(`TauCeti.cuntzLE_iff_exists_star_mul_mul_eq`), so both directions are computations with one
matrix `X`: the entries of `X⋆ (p eᵢ₀ᵢ₀) X` are `(X i₀ j)⋆ p (X i₀ k)`
(`CStarMatrix.star_mul_singleNonUnitalStarAlgHom_mul_apply`). For the forward direction,
place the orthogonal copies `fⱼ` of `p` provided by
`TauCeti.IsProperlyInfiniteProjection.exists_seq` in row `i₀` of `X`. For the converse, two
distinct columns `i₀ ≠ k` of row `i₀` give `v = p X i₀ i₀` and `w = p X i₀ k` with `v⋆v = w⋆w = p`
and `v⋆w = 0`.

## References

* Rørdam, Part I of Rørdam–Størmer, *Classification of Nuclear C*-Algebras. Entropy in Operator
  Algebras*, Encyclopaedia of Mathematical Sciences 126, Springer, 2002, §4.1.
-/

public section

open CStarMatrix

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Finitely many copies of a properly infinite projection fit under it.** If `p` is properly
infinite, then for every finite index type `ι` and `i₀ : ι` the diagonal matrix
`diag(p, …, p)` is Cuntz subequivalent to the corner matrix `p eᵢ₀ᵢ₀` in `M_ι(A)`. -/
theorem IsProperlyInfiniteProjection.cuntzLE_diagonal_single {p : A}
    (h : IsProperlyInfiniteProjection p) (i₀ : ι) :
    CuntzLE
      ⟨diagonalNonUnitalStarAlgHom ℂ ι A p,
        map_nonneg (diagonalNonUnitalStarAlgHom ℂ ι A) h.isStarProjection.nonneg⟩
      ⟨singleNonUnitalStarAlgHom A i₀ p,
        map_nonneg (singleNonUnitalStarAlgHom A i₀) h.isStarProjection.nonneg⟩ := by
  have hp := h.isStarProjection
  obtain ⟨f, hf, hfp, hff⟩ := h.exists_seq
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  -- `X` has the orthogonal copies `f (e j)` of `p` in row `i₀` and zeros elsewhere.
  set X : CStarMatrix ι ι A := ofMatrix (.of fun i j ↦ if i = i₀ then f (e j) else 0)
  have hX (j : ι) : X i₀ j = f (e j) := by simp [X]
  refine (cuntzLE_iff_exists_star_mul_mul_eq (hp.map _) (hp.map _)).2 ⟨X, ?_⟩
  ext j k
  rw [star_mul_singleNonUnitalStarAlgHom_mul_apply, hX, hX, mul_assoc,
    StarOrderedRing.mul_eq_self_of_mul_star_self_le (hfp _) hp.isIdempotentElem.eq,
    diagonalNonUnitalStarAlgHom_apply]
  split_ifs with hjk
  · rw [hjk, hf]
  · have hne : (e j : ℕ) ≠ e k := fun h ↦ hjk (e.injective (Fin.ext h))
    exact ((IsStarPartialIsometry.of_star_mul_self_eq hp (hf _)).star_mul_eq_zero_iff
      (IsStarPartialIsometry.of_star_mul_self_eq hp (hf _))).2 (hff hne)

/-- **The matrix form of proper infiniteness.** Let `ι` be a finite index type with at least two
elements and `i₀ : ι`. A projection `p` is properly infinite if and only if the diagonal matrix
`diag(p, …, p)` is Cuntz subequivalent to the corner matrix `p eᵢ₀ᵢ₀` in `M_ι(A)`. For
`ι = Fin 2` and `i₀ = 0` this is `p ⊕ p ≼ p ⊕ 0`. -/
theorem isProperlyInfiniteProjection_iff_cuntzLE_diagonal_single [Nontrivial ι] {p : A}
    (hp : IsStarProjection p) (i₀ : ι) :
    IsProperlyInfiniteProjection p ↔
      CuntzLE
        ⟨diagonalNonUnitalStarAlgHom ℂ ι A p,
          map_nonneg (diagonalNonUnitalStarAlgHom ℂ ι A) hp.nonneg⟩
        ⟨singleNonUnitalStarAlgHom A i₀ p,
          map_nonneg (singleNonUnitalStarAlgHom A i₀) hp.nonneg⟩ := by
  refine ⟨fun h ↦ h.cuntzLE_diagonal_single i₀, fun h ↦ ?_⟩
  obtain ⟨X, hX⟩ := (cuntzLE_iff_exists_star_mul_mul_eq (hp.map _) (hp.map _)).1 h
  obtain ⟨k, hk⟩ := exists_ne i₀
  have hXe (j l : ι) : star (X i₀ j) * p * X i₀ l = if j = l then p else 0 := by
    rw [← star_mul_singleNonUnitalStarAlgHom_mul_apply, hX, diagonalNonUnitalStarAlgHom_apply]
  have hpp : p * p = p := hp.isIdempotentElem.eq
  -- `v = p X i₀ i₀` and `w = p X i₀ k` are partial isometries with initial projection `p` and
  -- orthogonal final projections under `p`.
  have hstar (j l : ι) : star (p * X i₀ j) * (p * X i₀ l) = if j = l then p else 0 := by
    rw [star_mul, hp.isSelfAdjoint.star_eq, ← hXe, mul_assoc, ← mul_assoc p, hpp, ← mul_assoc]
  have hv : star (p * X i₀ i₀) * (p * X i₀ i₀) = p := by rw [hstar]; simp
  have hw : star (p * X i₀ k) * (p * X i₀ k) = p := by rw [hstar]; simp
  have hvi := IsStarPartialIsometry.of_star_mul_self_eq hp hv
  have hwi := IsStarPartialIsometry.of_star_mul_self_eq hp hw
  have hpv (j : ι) : p * (p * X i₀ j) = p * X i₀ j := by rw [← mul_assoc, hpp]
  exact isProperlyInfiniteProjection_iff.2 ⟨hp, _, _, hv, hw,
    hvi.mul_star_self_le_of_mul_eq_self hp (hpv _), hwi.mul_star_self_le_of_mul_eq_self hp (hpv _),
    (hvi.star_mul_eq_zero_iff hwi).1 (by rw [hstar]; simp [hk.symm])⟩

end TauCeti
