/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Subst
public import TauCeti.RingTheory.MvPolynomial.Block.Subst
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Simultaneous two-sided matrix substitutions on families of variable matrices

Let `R` be a commutative semiring. For a single `N × L` generic variable matrix
`Matrix.mvPolynomialX N L R`, `Matrix.mvPolynomialSubst_eq_linearSubst` bridges the rectangular
two-sided substitution `Matrix.mvPolynomialSubst A B` (`X ↦ A * X * B`) to
`MvPolynomial.linearSubst (A ⊗ₖ Bᵀ)`.

For a family of `N × L` variable matrices indexed by `τ : Φ`, `TauCeti.familyMvPolynomialSubst A B`
is the simultaneous two-sided substitution `X_τ ↦ A τ * X_τ * B τ` on `MvPolynomial (Φ × N × L) R`,
defined via `MvPolynomial.blockLinearForm`.

## Main definitions

* `TauCeti.familyMvPolynomialSubst`: the simultaneous two-sided substitution
  `X_τ ↦ A τ * X_τ * B τ` on `MvPolynomial (Φ × N × L) R`, defined via
  `MvPolynomial.blockLinearForm`.

## Main results

* `Matrix.mvPolynomialSubst_eq_linearSubst`: bridge between `mvPolynomialSubst A B` and
  `MvPolynomial.linearSubst (A ⊗ₖ Bᵀ)`.
* `TauCeti.familyMvPolynomialSubst_eq_aeval_blockLinearForm`, `TauCeti.familyMvPolynomialSubst_X`,
  `TauCeti.mvPolynomialX_map_familyMvPolynomialSubst`, `TauCeti.familyMvPolynomialSubst_one_one`,
  `TauCeti.familyMvPolynomialSubst_rename`, `TauCeti.familyMvPolynomialSubst_comp`,
  `TauCeti.aeval_familyMvPolynomialSubst`: bridges, matrix image, functoriality, and evaluation of
  `familyMvPolynomialSubst`.
* `TauCeti.linearSubst_eq_familyMvPolynomialSubst_transpose`: a linear substitution that acts
  within each block by `X_τ ↦ (A τ)ᵀ * X_τ * (B τ)ᵀ` is `familyMvPolynomialSubst`.
* `TauCeti.familyMvPolynomialSubst_submatrix_X`: the action on an indeterminate when the rows and
  columns are read through bijections.

## Provenance

Adapted from `New.Rows.twoSidedSubst` in
`src/New/OneLift/ComparisonOperator/DeterminantProducts.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open MvPolynomial Finset
open scoped Kronecker

namespace Matrix

/-! ### Bridge to `MvPolynomial.linearSubst` -/

section LinearSubstBridge

variable {R N L : Type*} [CommSemiring R]

/-- The rectangular two-sided matrix substitution `mvPolynomialSubst A B` (`X ↦ A * X * B`) equals
the linear substitution `MvPolynomial.linearSubst (A ⊗ₖ Bᵀ)`. -/
theorem mvPolynomialSubst_eq_linearSubst [Fintype N] [Fintype L]
    (A : Matrix N N R) (B : Matrix L L R) :
    mvPolynomialSubst A B = linearSubst (A ⊗ₖ Bᵀ) := by
  refine algHom_ext fun ⟨p, q⟩ ↦ ?_
  rw [mvPolynomialSubst_X, linearSubst_X, mul_mul_apply_eq_sum_kronecker_transpose]
  simp [mvPolynomialX_apply]

end LinearSubstBridge

end Matrix

/-! ### Families of variable matrices -/

namespace TauCeti

open Matrix

section FamilySubst

variable {R Φ N L : Type*} [CommSemiring R]

/-- The `R`-algebra endomorphism of `MvPolynomial (Φ × N × L) R` substituting
`X_τ ↦ A τ * X_τ * B τ` simultaneously in each block `τ : Φ`, defined via
`MvPolynomial.blockLinearForm`. -/
noncomputable def familyMvPolynomialSubst [Fintype N] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) :
    MvPolynomial (Φ × N × L) R →ₐ[R] MvPolynomial (Φ × N × L) R :=
  aeval (blockLinearForm fun τ p q ↦ (A τ ⊗ₖ (B τ)ᵀ) p q)

/-- Equality bridge identifying `familyMvPolynomialSubst A B` with the block-linear substitution of
`τ ↦ A τ ⊗ₖ (B τ)ᵀ`. -/
theorem familyMvPolynomialSubst_eq_aeval_blockLinearForm [Fintype N] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) :
    familyMvPolynomialSubst A B = aeval (blockLinearForm fun τ p q ↦ (A τ ⊗ₖ (B τ)ᵀ) p q) :=
  (rfl)

/-- Action of `familyMvPolynomialSubst A B` on a single indeterminate `X (τ, p, q)`. -/
@[simp]
theorem familyMvPolynomialSubst_X [Fintype N] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) (τ : Φ) (p : N) (q : L) :
    familyMvPolynomialSubst A B (X (τ, p, q)) =
      ((A τ).map (C (σ := Φ × N × L)) * (mvPolynomialX N L R).map (rename (Prod.mk τ)) *
        (B τ).map C : Matrix N L (MvPolynomial (Φ × N × L) R)) p q := by
  rw [familyMvPolynomialSubst_eq_aeval_blockLinearForm, aeval_X, blockLinearForm_apply,
    mul_mul_apply_eq_sum_kronecker_transpose]
  simp [mvPolynomialX_apply]

/-- Read the rows through `j : n ≃ N` and the columns through `f : q ≃ L`, and let `Y_τ` be the
variable matrix with entries `X (τ, j r, f c)`. For matrices `A τ` on `n` and `B τ` on `q`, the
substitution by their reindexings along `j` and `f` sends `X (τ, j r, f c)` to the entry `(r, c)` of
`A τ * Y_τ * B τ`. -/
theorem familyMvPolynomialSubst_submatrix_X {n q : Type*} [Fintype n] [Fintype q] [Fintype N]
    [Fintype L] (A : Φ → Matrix n n R) (B : Φ → Matrix q q R) (j : n ≃ N) (f : q ≃ L) (τ : Φ)
    (r : n) (c : q) :
    familyMvPolynomialSubst (fun τ ↦ (A τ).submatrix j.symm j.symm)
        (fun τ ↦ (B τ).submatrix f.symm f.symm) (X (τ, j r, f c)) =
      ((A τ).map C * (of fun r c ↦ X (τ, j r, f c)) * (B τ).map C :
        Matrix n q (MvPolynomial (Φ × N × L) R)) r c := by
  have hX : (mvPolynomialX N L R).map (rename (Prod.mk τ)) =
      (of fun r c ↦ (X (τ, j r, f c) : MvPolynomial (Φ × N × L) R)).submatrix j.symm f.symm := by
    ext
    simp [mvPolynomialX_apply]
  rw [familyMvPolynomialSubst_X, hX, ← submatrix_map, ← submatrix_map, submatrix_mul_equiv,
    submatrix_mul_equiv]
  simp

/-- `familyMvPolynomialSubst A B` sends the block-`τ` generic variable matrix to
`A τ * X_τ * B τ`. -/
@[simp]
theorem mvPolynomialX_map_familyMvPolynomialSubst [Fintype N] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) (τ : Φ) :
    (mvPolynomialX N L R).map (⇑(familyMvPolynomialSubst A B) ∘ ⇑(rename (Prod.mk τ))) =
      (A τ).map C * (mvPolynomialX N L R).map (rename (Prod.mk τ)) * (B τ).map C := by
  ext i j
  simp [mvPolynomialX_apply]

/-- Substituting the identity matrices in every block is the identity endomorphism. -/
@[simp]
theorem familyMvPolynomialSubst_one_one [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L] :
    familyMvPolynomialSubst (fun _ : Φ ↦ (1 : Matrix N N R)) (fun _ : Φ ↦ (1 : Matrix L L R)) =
      AlgHom.id R _ := by
  refine algHom_ext fun ⟨τ, p, q⟩ ↦ ?_
  rw [familyMvPolynomialSubst_X, ← RingHom.mapMatrix_apply, map_one, ← RingHom.mapMatrix_apply,
    map_one, Matrix.one_mul, Matrix.mul_one]
  simp [mvPolynomialX_apply]

/-- On polynomials depending only on block `τ`, `familyMvPolynomialSubst A B` agrees with
`mvPolynomialSubst (A τ) (B τ)`. -/
theorem familyMvPolynomialSubst_rename [Fintype N] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) (τ : Φ) (f : MvPolynomial (N × L) R) :
    familyMvPolynomialSubst A B (rename (Prod.mk τ) f) =
      rename (Prod.mk τ) (mvPolynomialSubst (A τ) (B τ) f) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun ⟨p, q⟩ ↦ ?_) f
  simp [Matrix.mul_apply, Finset.sum_mul, map_sum]

/-- Composing simultaneous two-sided substitutions multiplies the left matrices in reverse order
and the right matrices in the same order in each block `τ`. -/
theorem familyMvPolynomialSubst_comp [Fintype N] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R)
    (A' : Φ → Matrix N N R) (B' : Φ → Matrix L L R) :
    (familyMvPolynomialSubst A B).comp (familyMvPolynomialSubst A' B') =
      familyMvPolynomialSubst (fun τ ↦ A' τ * A τ) (fun τ ↦ B τ * B' τ) := by
  refine algHom_ext fun ⟨τ, p, q⟩ ↦ ?_
  have hX : X (R := R) (τ, p, q) = rename (Prod.mk τ) (X (p, q)) := (rename_X _ _).symm
  rw [AlgHom.comp_apply, hX, familyMvPolynomialSubst_rename, familyMvPolynomialSubst_rename,
    familyMvPolynomialSubst_rename]
  exact congrArg (rename (Prod.mk τ))
    (AlgHom.congr_fun (mvPolynomialSubst_comp_mvPolynomialSubst (A τ) (B τ) (A' τ) (B' τ))
      (X (p, q)))

/-- Evaluating `familyMvPolynomialSubst A B f` at a family of matrices `M` over an `R`-algebra `S`
equals evaluating `f` at `τ ↦ A τ * M τ * B τ`. -/
theorem aeval_familyMvPolynomialSubst [Fintype N] [Fintype L] {S : Type*} [CommSemiring S]
    [Algebra R S] (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) (M : Φ → Matrix N L S)
    (f : MvPolynomial (Φ × N × L) R) :
    aeval (fun v : Φ × N × L ↦ M v.1 v.2.1 v.2.2) (familyMvPolynomialSubst A B f) =
      aeval (fun v : Φ × N × L ↦
        ((A v.1).map (algebraMap R S) * M v.1 * (B v.1).map (algebraMap R S))
          v.2.1 v.2.2) f := by
  rw [← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun ⟨τ, p, q⟩ ↦ ?_) f
  have hX : X (R := R) (τ, p, q) = rename (Prod.mk τ) (X (p, q)) := (rename_X _ _).symm
  rw [AlgHom.comp_apply, hX, familyMvPolynomialSubst_rename, aeval_rename, aeval_rename]
  exact aeval_mvPolynomialSubst (A τ) (B τ) (M τ) (X (p, q))

/-- The linear substitution whose matrix is `A τ p' p * B τ q q'` between the variables
`(τ, p, q)` and `(τ, p', q')` of one block, and zero between different blocks, is the simultaneous
two-sided substitution `X_τ ↦ (A τ)ᵀ * X_τ * (B τ)ᵀ`. -/
theorem linearSubst_eq_familyMvPolynomialSubst_transpose [Fintype Φ] [DecidableEq Φ] [Fintype N]
    [Fintype L] (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) :
    linearSubst (of fun c d : Φ × N × L ↦
        if c.1 = d.1 then A c.1 d.2.1 c.2.1 * B c.1 c.2.2 d.2.2 else 0) =
      familyMvPolynomialSubst (fun τ ↦ (A τ)ᵀ) (fun τ ↦ (B τ)ᵀ) := by
  rw [familyMvPolynomialSubst_eq_aeval_blockLinearForm, aeval_blockLinearForm_eq_linearSubst]
  exact congrArg linearSubst (Matrix.ext fun _ _ ↦ by simp [Matrix.kroneckerMap_apply])

end FamilySubst

end TauCeti
