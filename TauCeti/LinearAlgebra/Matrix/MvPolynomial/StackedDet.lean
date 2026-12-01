/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Subst
public import TauCeti.RingTheory.MvPolynomial.Block.Subst

/-!
# Stacked determinants and simultaneous two-sided matrix substitutions

Let `R` be a commutative ring. Given a constant `a × L` matrix `B` and a column selection map
`j : a ⊕ N → L`, the **stacked determinant** `Matrix.stackedDet B j` is the determinant of `B`
stacked over the generic variable matrix `Matrix.mvPolynomialX N L R`, with columns selected by
`j`. When `e : a ⊕ N ≃ L` is a bijection, the rectangular two-sided substitution
`Matrix.mvPolynomialSubst A G` (`X ↦ A * X * G`, bridged to `MvPolynomial.linearSubst (A ⊗ₖ Gᵀ)`
by `Matrix.mvPolynomialSubst_eq_linearSubst`) sends `stackedDet (B * G) e` to
`(A.det * G.det) • stackedDet B e` (`Matrix.mvPolynomialSubst_stackedDet`).

Simultaneous two-sided substitutions `X_τ ↦ A τ * X_τ * B τ` on families of variable matrices
indexed by `τ : Φ` are defined via `MvPolynomial.blockLinearForm`
(`Matrix.familyMvPolynomialSubst`), and products of stacked determinants across blocks transform by
`∏ τ, ((A τ).det * (B τ).det) ^ Fintype.card (ι τ)`
(`Matrix.familyMvPolynomialSubst_stackedDetProd`).

## Main definitions

* `Matrix.stackedDet`: the determinant of a constant matrix `B` stacked over `mvPolynomialX N L R`.
* `Matrix.familyMvPolynomialSubst`: the simultaneous two-sided substitution
  `X_τ ↦ A τ * X_τ * B τ` on `MvPolynomial (Φ × N × L) R`, defined via
  `MvPolynomial.blockLinearForm`.
* `Matrix.stackedDetAt`, `Matrix.stackedDetProd`: a stacked determinant in block `τ` and a product
  of stacked determinants over `τ : Φ` and `k : ι τ`.

## Main results

* `Matrix.mvPolynomialSubst_eq_linearSubst`: bridge between `mvPolynomialSubst A B` and
  `MvPolynomial.linearSubst (A ⊗ₖ Bᵀ)`.
* `Matrix.map_stackedDet`, `Matrix.aeval_stackedDet`, `Matrix.mvPolynomialSubst_stackedDet`:
  coefficient maps, evaluation, and determinant scaling of `stackedDet`.
* `Matrix.familyMvPolynomialSubst_eq_aeval_blockLinearForm`,
  `Matrix.mvPolynomialX_map_familyMvPolynomialSubst`, `Matrix.familyMvPolynomialSubst_one_one`,
  `Matrix.familyMvPolynomialSubst_rename`, `Matrix.familyMvPolynomialSubst_comp`,
  `Matrix.aeval_familyMvPolynomialSubst`: bridges, matrix image, functoriality, and evaluation of
  `familyMvPolynomialSubst`.
* `Matrix.map_stackedDetAt`, `Matrix.aeval_stackedDetAt`,
  `Matrix.familyMvPolynomialSubst_stackedDetAt`, `Matrix.map_stackedDetProd`,
  `Matrix.aeval_stackedDetProd`, `Matrix.familyMvPolynomialSubst_stackedDetProd`:
  coefficient maps, evaluation, and determinant scaling for families and products of stacked
  determinants.

## Provenance

Adapted from `New.Rows.stackedDet` in `src/New/OneLift/ComparisonOperator/ExchangeData.lean` and
`New.Rows.twoSidedSubst`, `New.Rows.stackedDetProd`, `New.Rows.twoSidedSubst_stackedDetProd` in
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
  rw [mvPolynomialSubst_X, linearSubst_X, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.map_apply, mvPolynomialX_apply, Finset.sum_mul,
    kroneckerMap_apply, transpose_apply, map_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end LinearSubstBridge

/-! ### Single-matrix stacked determinant -/

section SingleMatrixDet

variable {R N L a : Type*} [CommRing R]

/-- The determinant of the square matrix formed by the columns `j` of the constant matrix `B`
(rows `a`) stacked over the variable matrix `Matrix.mvPolynomialX N L R` (rows `N`), both with
columns `L`. -/
noncomputable def stackedDet [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    (B : Matrix a L R) (j : a ⊕ N → L) : MvPolynomial (N × L) R :=
  (((B.map C).fromRows (mvPolynomialX N L R)).submatrix id j).det

/-- Unfolding lemma for `Matrix.stackedDet`. -/
theorem stackedDet_def [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    (B : Matrix a L R) (j : a ⊕ N → L) :
    stackedDet B j = (((B.map C).fromRows (mvPolynomialX N L R)).submatrix id j).det :=
  (rfl)

/-- Mapping coefficients of `stackedDet B j` along a ring homomorphism `f : R →+* S` maps the
constant matrix `B` entrywise by `f`. -/
theorem map_stackedDet [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    {S : Type*} [CommRing S] (f : R →+* S) (B : Matrix a L R) (j : a ⊕ N → L) :
    MvPolynomial.map f (stackedDet B j) = stackedDet (B.map f) j := by
  rw [stackedDet_def, stackedDet_def, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map,
    fromRows_map, Matrix.map_map]
  congr 3
  · ext i k
    simp
  · ext i k
    simp [mvPolynomialX_apply]

/-- Evaluating `stackedDet B j` at a matrix `M` over an `R`-algebra `S` gives the determinant of
`B` stacked over `M` with columns selected by `j`. -/
theorem aeval_stackedDet [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    {S : Type*} [CommRing S] [Algebra R S]
    (B : Matrix a L R) (j : a ⊕ N → L) (M : Matrix N L S) :
    aeval (Function.uncurry M) (stackedDet B j) =
      (((B.map (algebraMap R S)).fromRows M).submatrix id j).det := by
  rw [stackedDet_def, AlgHom.map_det, AlgHom.mapMatrix_apply, ← submatrix_map, fromRows_map,
    Matrix.map_map]
  congr 2
  congr 1
  · exact Matrix.ext fun i k ↦ by simp
  · convert mvPolynomialX_map_eval₂ (algebraMap R S) M using 2
    exact funext fun p ↦ aeval_def (Function.uncurry M) p

/-- Matrix factorization underlying `mvPolynomialSubst_stackedDet`: applying `mvPolynomialSubst A G`
entrywise to `(B * G; X)` (with columns ordered by `e`) produces
`diag(1, A) * (B; X) * (G.submatrix e e)`. -/
private theorem map_mvPolynomialSubst_stackedMatrix [Fintype a] [Fintype N] [Fintype L]
    [DecidableEq a]
    (e : a ⊕ N ≃ L) (B : Matrix a L R) (A : Matrix N N R) (G : Matrix L L R) :
    ((((B * G).map C).fromRows (mvPolynomialX N L R)).submatrix id e).map
        (mvPolynomialSubst A G) =
      (fromBlocks 1 0 0 A).map C *
        ((((B.map C).fromRows (mvPolynomialX N L R)).submatrix id e) *
          (G.submatrix e e).map C) := by
  have hBG : ((B * G).map (C (σ := N × L))).map (mvPolynomialSubst A G) = (B * G).map C :=
    Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, algHom_C, algebraMap_eq]
  rw [← submatrix_map, fromRows_map, hBG, mvPolynomialX_map_mvPolynomialSubst, Matrix.map_mul]
  have hmul : (B.map (C (σ := N × L)) * G.map C).fromRows
      (A.map (C (σ := N × L)) * mvPolynomialX N L R * G.map C) =
      ((fromBlocks (1 : Matrix a a R) 0 0 A).map C *
        (B.map C).fromRows (mvPolynomialX N L R)) * G.map C := by
    rw [fromBlocks_map, fromBlocks_mul_fromRows, ← fromRows_mul]
    simp [← RingHom.mapMatrix_apply]
  rw [hmul, ← submatrix_map, ← submatrix_mul_equiv _ _ id e e,
    ← submatrix_mul_equiv _ _ id (Equiv.refl _) e]
  simp [Matrix.mul_assoc]

/-- Substituting `X ↦ A * X * G` sends `stackedDet (B * G) e` to
`(A.det * G.det) • stackedDet B e`. -/
@[simp]
theorem mvPolynomialSubst_stackedDet [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L]
    (e : a ⊕ N ≃ L) (B : Matrix a L R) (A : Matrix N N R) (G : Matrix L L R) :
    mvPolynomialSubst A G (stackedDet (B * G) e) =
      (A.det * G.det) • stackedDet B e := by
  rw [stackedDet_def, AlgHom.map_det, AlgHom.mapMatrix_apply, map_mvPolynomialSubst_stackedMatrix]
  simp only [det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_fromBlocks_zero₂₁,
    det_one, one_mul, det_submatrix_equiv_self, smul_eq_C_mul, map_mul, stackedDet_def]
  ring

end SingleMatrixDet

/-! ### Families of variable matrices -/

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
    Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.map_apply, mvPolynomialX_apply, rename_X, Finset.sum_mul,
    kroneckerMap_apply, transpose_apply, map_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `familyMvPolynomialSubst A B` sends the block-`τ` generic variable matrix to
`A τ * X_τ * B τ`. -/
theorem mvPolynomialX_map_familyMvPolynomialSubst [Fintype N] [Fintype L]
    (A : Φ → Matrix N N R) (B : Φ → Matrix L L R) (τ : Φ) :
    ((mvPolynomialX N L R).map (rename (Prod.mk τ))).map (familyMvPolynomialSubst A B) =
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

end FamilySubst

/-! ### Products of stacked determinants -/

section FamilyDet

variable {R Φ N L a : Type*} [CommRing R]

/-- The stacked determinant of a constant matrix `B` over the `τ`-th variable matrix `X_τ`. -/
noncomputable def stackedDetAt [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    (τ : Φ) (B : Matrix a L R) (j : a ⊕ N → L) : MvPolynomial (Φ × N × L) R :=
  rename (Prod.mk τ) (stackedDet B j)

/-- Unfolding lemma for `Matrix.stackedDetAt`. -/
theorem stackedDetAt_def [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    (τ : Φ) (B : Matrix a L R) (j : a ⊕ N → L) :
    stackedDetAt τ B j = rename (Prod.mk τ) (stackedDet B j) :=
  (rfl)

/-- `stackedDetAt τ B j` is the determinant of `B` stacked over
`(mvPolynomialX N L R).map (rename (Prod.mk τ))`. -/
theorem stackedDetAt_eq_det [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    (τ : Φ) (B : Matrix a L R) (j : a ⊕ N → L) :
    stackedDetAt τ B j =
      (((B.map C).fromRows ((mvPolynomialX N L R).map (rename (Prod.mk τ)))).submatrix id j).det :=
  by
  rw [stackedDetAt_def, stackedDet_def, AlgHom.map_det, AlgHom.mapMatrix_apply, ← submatrix_map,
    fromRows_map, Matrix.map_map]
  congr 2
  congr 1
  exact Matrix.ext fun i k ↦ rename_C (Prod.mk τ) (B i k)

/-- Mapping coefficients of `stackedDetAt τ B j` along a ring homomorphism `f : R →+* S` maps the
constant matrix `B` entrywise by `f`. -/
theorem map_stackedDetAt [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    {S : Type*} [CommRing S] (f : R →+* S) (τ : Φ) (B : Matrix a L R) (j : a ⊕ N → L) :
    MvPolynomial.map f (stackedDetAt τ B j) = stackedDetAt τ (B.map f) j := by
  rw [stackedDetAt_def, stackedDetAt_def, map_rename, map_stackedDet]

/-- Evaluating `stackedDetAt τ B j` at a family of matrices `M` over an `R`-algebra `S` gives the
determinant of `B` stacked over `M τ` with columns selected by `j`. -/
theorem aeval_stackedDetAt [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    {S : Type*} [CommRing S] [Algebra R S]
    (τ : Φ) (B : Matrix a L R) (j : a ⊕ N → L) (M : Φ → Matrix N L S) :
    aeval (fun v : Φ × N × L ↦ M v.1 v.2.1 v.2.2) (stackedDetAt τ B j) =
      (((B.map (algebraMap R S)).fromRows (M τ)).submatrix id j).det := by
  rw [stackedDetAt_def, aeval_rename]
  exact aeval_stackedDet B j (M τ)

/-- Substituting `X_τ ↦ A τ * X_τ * G τ` sends `stackedDetAt τ (B * G τ) e` to
`((A τ).det * (G τ).det) • stackedDetAt τ B e`. -/
@[simp]
theorem familyMvPolynomialSubst_stackedDetAt [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L]
    (e : a ⊕ N ≃ L) (τ : Φ) (B : Matrix a L R)
    (A : Φ → Matrix N N R) (G : Φ → Matrix L L R) :
    familyMvPolynomialSubst A G (stackedDetAt τ (B * G τ) e) =
      ((A τ).det * (G τ).det) • stackedDetAt τ B e := by
  rw [stackedDetAt_def, familyMvPolynomialSubst_rename, mvPolynomialSubst_stackedDet, map_smul,
    ← stackedDetAt_def]

/-- The product over `τ : Φ` and `k : ι τ` of the stacked determinants of `M τ k` over `X_τ`. -/
noncomputable def stackedDetProd [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype Φ] {ι : Φ → Type*} [∀ τ : Φ, Fintype (ι τ)]
    (j : a ⊕ N → L) (M : (τ : Φ) → ι τ → Matrix a L R) : MvPolynomial (Φ × N × L) R :=
  ∏ τ : Φ, ∏ k : ι τ, stackedDetAt τ (M τ k) j

/-- Unfolding lemma for `Matrix.stackedDetProd`. -/
theorem stackedDetProd_def [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype Φ] {ι : Φ → Type*} [∀ τ : Φ, Fintype (ι τ)]
    (j : a ⊕ N → L) (M : (τ : Φ) → ι τ → Matrix a L R) :
    stackedDetProd j M = ∏ τ : Φ, ∏ k : ι τ, stackedDetAt τ (M τ k) j :=
  (rfl)

/-- Mapping coefficients of `stackedDetProd j M` along a ring homomorphism `f : R →+* S` maps each
constant matrix `M τ k` entrywise by `f`. -/
theorem map_stackedDetProd [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype Φ] {ι : Φ → Type*} [∀ τ : Φ, Fintype (ι τ)]
    {S : Type*} [CommRing S] (f : R →+* S)
    (j : a ⊕ N → L) (M : (τ : Φ) → ι τ → Matrix a L R) :
    MvPolynomial.map f (stackedDetProd j M) = stackedDetProd j fun τ k ↦ (M τ k).map f := by
  simp only [stackedDetProd_def, map_prod, map_stackedDetAt]

/-- Evaluating `stackedDetProd j M` at a family of matrices `Y` over an `R`-algebra `S` gives the
product of the stacked determinants of `M τ k` over `Y τ` with columns selected by `j`. -/
theorem aeval_stackedDetProd [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype Φ] {ι : Φ → Type*} [∀ τ : Φ, Fintype (ι τ)]
    {S : Type*} [CommRing S] [Algebra R S]
    (j : a ⊕ N → L) (M : (τ : Φ) → ι τ → Matrix a L R) (Y : Φ → Matrix N L S) :
    aeval (fun v : Φ × N × L ↦ Y v.1 v.2.1 v.2.2) (stackedDetProd j M) =
      ∏ τ : Φ, ∏ k : ι τ,
        ((((M τ k).map (algebraMap R S)).fromRows (Y τ)).submatrix id j).det := by
  simp only [stackedDetProd_def, map_prod, aeval_stackedDetAt]

/-- Substituting `X_τ ↦ A τ * X_τ * G τ` sends the product of stacked determinants for
`M τ k * G τ` to `(∏ τ, ((A τ).det * (G τ).det) ^ Fintype.card (ι τ)) • stackedDetProd e M`. -/
@[simp]
theorem familyMvPolynomialSubst_stackedDetProd [Fintype a] [DecidableEq a] [Fintype N]
    [DecidableEq N] [Fintype L] [DecidableEq L] [Fintype Φ] {ι : Φ → Type*}
    [∀ τ : Φ, Fintype (ι τ)] (e : a ⊕ N ≃ L) (M : (τ : Φ) → ι τ → Matrix a L R)
    (A : Φ → Matrix N N R) (G : Φ → Matrix L L R) :
    familyMvPolynomialSubst A G (stackedDetProd e fun τ k ↦ M τ k * G τ) =
      (∏ τ : Φ, ((A τ).det * (G τ).det) ^ Fintype.card (ι τ)) • stackedDetProd e M := by
  simp only [stackedDetProd_def, map_prod, familyMvPolynomialSubst_stackedDetAt, Finset.prod_smul,
    Finset.prod_const, Finset.card_univ]

end FamilyDet

end Matrix
