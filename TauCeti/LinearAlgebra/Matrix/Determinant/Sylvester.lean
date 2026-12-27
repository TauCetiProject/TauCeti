/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Data.Matrix.Block

/-!
# Sylvester's determinant identity

For a square matrix `M` on `m ⊕ n` over a commutative ring, the matrix of bordered minors
`Matrix.borderedMinors M` is the `n × n` matrix whose entry `(i, j)` is the determinant of the
submatrix of `M` on the rows `m` and `i` and the columns `m` and `j`. Sylvester's determinant
identity says that, for `n` nonempty,
`det (borderedMinors M) = det M₁₁ ^ (|n| - 1) * det M`.

If `det M₁₁` is a unit, Schur's determinant formula on each bordered submatrix gives
`borderedMinors M = det M₁₁ • schurCompl M`, and the identity follows from
`det M = det M₁₁ * det (schurCompl M)`. The general case follows from the case of the generic
matrix over `ℤ[X_ij]`: its leading block has a nonzero determinant, so the identity holds in the
fraction field, hence over `ℤ[X_ij]`, and then for every `M` by evaluation at the entries of `M`.
For `|m| = 1` and `n = Fin k`, Chiò's condensation `Matrix.mul_det_condensation_eq_pow_mul_det`
follows from it after a multiplication by the corner entry.

## Main definitions

* `Matrix.borderedMinors`: the matrix of bordered minors of a matrix on `m ⊕ n`.

## Main statements

* `Matrix.borderedMinors_map`: the bordered minors commute with a ring homomorphism.
* `Matrix.borderedMinors_eq_smul_schurCompl`: if `det M₁₁` is a unit, then
  `borderedMinors M = det M₁₁ • schurCompl M`.
* `Matrix.det_borderedMinors`: Sylvester's determinant identity.

## References

* R. A. Brualdi, H. Schneider, *Determinantal identities: Gauss, Schur, Cauchy, Sylvester,
  Kronecker, Jacobi, Binet, Laplace, Muir, and Cayley*, Linear Algebra Appl. 52/53 (1983),
  769-791, (5), and (7)-(8), p. 772.
-/

public section

namespace Matrix

variable {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- The matrix of bordered minors of a matrix `M` on `m ⊕ n`: its entry `(i, j)` is the
determinant of the square submatrix of `M` on the rows `m` and `i` and the columns `m` and `j`,
that is the leading block `M₁₁` bordered by row `i` and column `j` of the other blocks. -/
def borderedMinors (M : Matrix (m ⊕ n) (m ⊕ n) R) : Matrix n n R :=
  of fun i j => (M.submatrix (Sum.elim Sum.inl fun _ : Unit => Sum.inr i)
    (Sum.elim Sum.inl fun _ : Unit => Sum.inr j)).det

/-- The entry `(i, j)` of the bordered minors is the determinant of the submatrix of `M` on the
rows `m` and `i` and the columns `m` and `j`. -/
@[simp]
theorem borderedMinors_apply (M : Matrix (m ⊕ n) (m ⊕ n) R) (i j : n) :
    borderedMinors M i j = (M.submatrix (Sum.elim Sum.inl fun _ : Unit => Sum.inr i)
      (Sum.elim Sum.inl fun _ : Unit => Sum.inr j)).det := by
  rw [borderedMinors, of_apply]

/-- With a singleton leading block, the bordered minors are the two-by-two
determinants using the first row and column and one further row and column. -/
theorem borderedMinors_unit_apply (M : Matrix (Unit ⊕ n) (Unit ⊕ n) R) (i j : n) :
    M.borderedMinors i j =
      M (.inl ()) (.inl ()) * M (.inr i) (.inr j) -
        M (.inl ()) (.inr j) * M (.inr i) (.inl ()) := by
  let e : Fin 2 ≃ Unit ⊕ Unit := finTwoEquiv.trans Equiv.boolEquivPUnitSumPUnit
  rw [borderedMinors_apply, ← det_submatrix_equiv_self e, det_fin_two]
  rfl

/-- The bordered minors of the entrywise image of `M` under a ring homomorphism are the images of
the bordered minors of `M`. -/
theorem borderedMinors_map {S : Type*} [CommRing S] (f : R →+* S)
    (M : Matrix (m ⊕ n) (m ⊕ n) R) : borderedMinors (M.map f) = (borderedMinors M).map f := by
  ext i j
  rw [borderedMinors_apply, map_apply, borderedMinors_apply, RingHom.map_det,
    RingHom.mapMatrix_apply, submatrix_map]

/-- If `det M₁₁` is a unit, the entry `(i, j)` of the bordered minors is `det M₁₁` times the
entry `(i, j)` of the Schur complement of `M₁₁`. -/
theorem borderedMinors_eq_smul_schurCompl {M : Matrix (m ⊕ n) (m ⊕ n) R}
    (h : IsUnit M.toBlocks₁₁.det) : borderedMinors M = M.toBlocks₁₁.det • schurCompl M := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, M = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks M).symm⟩
  rw [toBlocks_fromBlocks₁₁] at h
  rw [toBlocks_fromBlocks₁₁, schurCompl_fromBlocks]
  ext i j
  have hsub : (fromBlocks A B C D).submatrix (Sum.elim Sum.inl fun _ : Unit => Sum.inr i)
      (Sum.elim Sum.inl fun _ : Unit => Sum.inr j) = fromBlocks A (B.submatrix id fun _ => j)
        (C.submatrix (fun _ => i) id) (D.submatrix (fun _ : Unit => i) fun _ : Unit => j) := by
    ext (_ | _) (_ | _) <;> simp
  rw [borderedMinors_apply, hsub, det_eq_det_toBlocks₁₁_mul_det_schurCompl (by simpa using h)]
  simp [Matrix.mul_apply]

variable [Fintype n] [DecidableEq n]

/-- Sylvester's identity when `det M₁₁` is a unit. -/
private theorem det_borderedMinors_of_isUnit [Nonempty n] {M : Matrix (m ⊕ n) (m ⊕ n) R}
    (h : IsUnit M.toBlocks₁₁.det) :
    (borderedMinors M).det = M.toBlocks₁₁.det ^ (Fintype.card n - 1) * M.det := by
  rw [borderedMinors_eq_smul_schurCompl h, det_smul, det_eq_det_toBlocks₁₁_mul_det_schurCompl h,
    ← mul_assoc, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos]

/-- The two sides of Sylvester's identity commute with a ring homomorphism. -/
private theorem map_det_borderedMinors_sub {S : Type*} [CommRing S] (f : R →+* S)
    (M : Matrix (m ⊕ n) (m ⊕ n) R) (k : ℕ) :
    f ((borderedMinors M).det - M.toBlocks₁₁.det ^ k * M.det) =
      (borderedMinors (M.map f)).det - (M.map f).toBlocks₁₁.det ^ k * (M.map f).det := by
  simp [RingHom.map_det, borderedMinors_map, toBlocks₁₁_map]

/-- **Sylvester's determinant identity.** Over a commutative ring, for a nonempty index type `n`,
the determinant of the matrix of bordered minors of `M` on `m ⊕ n` is
`det M₁₁ ^ (|n| - 1) * det M`. The leading block `M₁₁` need not be invertible. -/
theorem det_borderedMinors [Nonempty n] (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (borderedMinors M).det = M.toBlocks₁₁.det ^ (Fintype.card n - 1) * M.det := by
  -- The identity for the generic matrix `X` over `S = ℤ[X_ij]`, through the fraction field.
  let S := MvPolynomial ((m ⊕ n) × (m ⊕ n)) ℤ
  let X := mvPolynomialX (m ⊕ n) (m ⊕ n) ℤ
  have hX : X.toBlocks₁₁.det ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval fun p : (m ⊕ n) × (m ⊕ n) =>
      (1 : Matrix (m ⊕ n) (m ⊕ n) ℤ) p.1 p.2) h0
    have hone : (MvPolynomial.eval fun p : (m ⊕ n) × (m ⊕ n) =>
        (1 : Matrix (m ⊕ n) (m ⊕ n) ℤ) p.1 p.2).mapMatrix X.toBlocks₁₁ = 1 := by
      simp only [X]
      rw [RingHom.mapMatrix_apply, ← toBlocks₁₁_map, ← RingHom.mapMatrix_apply,
        mvPolynomialX_mapMatrix_eval, toBlocks₁₁_one]
    rw [RingHom.map_det, hone, det_one, map_zero] at h1
    exact one_ne_zero h1
  have hgen : (borderedMinors X).det - X.toBlocks₁₁.det ^ (Fintype.card n - 1) * X.det = 0 := by
    apply IsFractionRing.injective S (FractionRing S)
    rw [map_det_borderedMinors_sub, map_zero, sub_eq_zero, det_borderedMinors_of_isUnit]
    rw [toBlocks₁₁_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
      map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))]
    exact hX
  -- Evaluate at the entries of `M`.
  have hM := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) fun p => M p.1 p.2) hgen
  rw [map_det_borderedMinors_sub, map_zero, MvPolynomial.coe_eval₂Hom] at hM
  simp only [X] at hM
  rwa [mvPolynomialX_map_eval₂, sub_eq_zero] at hM

end Matrix
