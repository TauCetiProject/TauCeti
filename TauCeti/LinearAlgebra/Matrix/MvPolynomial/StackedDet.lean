/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.FamilySubst
import TauCeti.LinearAlgebra.Matrix.Determinant.Block.FixedColumns

/-!
# Stacked determinants under two-sided matrix substitutions

Let `R` be a commutative ring. Given a constant `a × L` matrix `B` and a column selection map
`j : a ⊕ N → L`, the **stacked determinant** `Matrix.stackedDet B j` is the determinant of `B`
stacked over the generic variable matrix `Matrix.mvPolynomialX N L R`, with columns selected by
`j`. When `e : a ⊕ N ≃ L` is a bijection, the rectangular two-sided substitution
`Matrix.mvPolynomialSubst A G` (`X ↦ A * X * G`) sends `stackedDet (B * G) e` to
`(A.det * G.det) • stackedDet B e` (`Matrix.mvPolynomialSubst_stackedDet`).

Across a family of variable matrices indexed by `τ : Φ`, for `e : a ⊕ N ≃ L` and
`M : (τ : Φ) → ι τ → Matrix a L R`, `TauCeti.familyMvPolynomialSubst A G` sends
`TauCeti.stackedDetProd e (fun τ k ↦ M τ k * G τ)` to
`(∏ τ, ((A τ).det * (G τ).det) ^ Fintype.card (ι τ)) • TauCeti.stackedDetProd e M`
(`TauCeti.familyMvPolynomialSubst_stackedDetProd`).

## Main definitions

* `Matrix.stackedDet`: the determinant of a constant matrix `B` stacked over `mvPolynomialX N L R`.
* `TauCeti.stackedDetAt`, `TauCeti.stackedDetProd`: a stacked determinant in block `τ` and a
  product of stacked determinants over `τ : Φ` and `k : ι τ`.

## Main results

* `Matrix.map_stackedDet`, `Matrix.aeval_stackedDet`, `Matrix.mvPolynomialSubst_stackedDet`:
  coefficient maps, evaluation, and determinant scaling of `stackedDet`.
* `TauCeti.map_stackedDetAt`, `TauCeti.aeval_stackedDetAt`,
  `TauCeti.familyMvPolynomialSubst_stackedDetAt`, `TauCeti.map_stackedDetProd`,
  `TauCeti.aeval_stackedDetProd`, `TauCeti.familyMvPolynomialSubst_stackedDetProd`:
  coefficient maps, evaluation, and determinant scaling for families and products of stacked
  determinants.
* `TauCeti.exists_aeval_stackedDetAt_eq_mul_det`: over a field, evaluating the stacked determinant
  of `B` at a fixed family of matrices gives `γ * det (B * Z)`, with `γ` and `Z` independent of `B`.

## Provenance

Adapted from `New.Rows.stackedDet` in `src/New/OneLift/ComparisonOperator/ExchangeData.lean` and
`New.Rows.stackedDetProd`, `New.Rows.twoSidedSubst_stackedDetProd` in
`src/New/OneLift/ComparisonOperator/DeterminantProducts.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).

`TauCeti.exists_aeval_stackedDetAt_eq_mul_det` is adapted from `New.Rows.exists_eval_stackedDet_eq`
in `src/New/Determinant/Exchange/ExplicitMatching.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from `grh-lean`. There the columns are ordered by a bijection.
-/

public section

open MvPolynomial Finset

namespace Matrix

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

/-- Applying any ring homomorphism `φ` to `stackedDet B j` pushes `φ` inside the stacked matrix
determinant. -/
private theorem ringHom_stackedDet [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    {S F : Type*} [CommRing S] [FunLike F (MvPolynomial (N × L) R) S]
    [RingHomClass F (MvPolynomial (N × L) R) S] (φ : F)
    (B : Matrix a L R) (j : a ⊕ N → L) :
    φ (stackedDet B j) =
      (((B.map (⇑φ ∘ ⇑C)).fromRows ((mvPolynomialX N L R).map φ)).submatrix id j).det := by
  rw [stackedDet_def, ← RingHom.coe_coe φ, RingHom.map_det, RingHom.mapMatrix_apply,
    ← submatrix_map, fromRows_map, Matrix.map_map, RingHom.coe_coe]

/-- Mapping coefficients of `stackedDet B j` along a ring homomorphism `f : R →+* S` maps the
constant matrix `B` entrywise by `f`. -/
theorem map_stackedDet [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    {S : Type*} [CommRing S] (f : R →+* S) (B : Matrix a L R) (j : a ⊕ N → L) :
    MvPolynomial.map f (stackedDet B j) = stackedDet (B.map f) j := by
  have hC : ⇑(MvPolynomial.map f) ∘ ⇑(C (σ := N × L)) = ⇑C ∘ ⇑f := funext (map_C f)
  have hX : (mvPolynomialX N L R).map (MvPolynomial.map f) = mvPolynomialX N L S :=
    Matrix.ext fun _ _ ↦ by simp [mvPolynomialX_apply]
  rw [ringHom_stackedDet (MvPolynomial.map f), stackedDet_def, Matrix.map_map, hC, hX]

/-- Evaluating `stackedDet B j` at a matrix `M` over an `R`-algebra `S` gives the determinant of
`B` stacked over `M` with columns selected by `j`. -/
theorem aeval_stackedDet [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    {S : Type*} [CommRing S] [Algebra R S]
    (B : Matrix a L R) (j : a ⊕ N → L) (M : Matrix N L S) :
    aeval (Function.uncurry M) (stackedDet B j) =
      (((B.map (algebraMap R S)).fromRows M).submatrix id j).det := by
  have hC : ⇑(aeval (Function.uncurry M)) ∘ ⇑(C (σ := N × L)) = ⇑(algebraMap R S) :=
    funext (aeval_C _)
  have hX : (mvPolynomialX N L R).map (aeval (Function.uncurry M)) = M :=
    Matrix.ext fun _ _ ↦ by simp [mvPolynomialX_apply, Function.uncurry]
  rw [ringHom_stackedDet (aeval (Function.uncurry M)), hC, hX]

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
  rw [← submatrix_map, fromRows_map, map_map_C_mvPolynomialSubst A G (B * G),
    mvPolynomialX_map_mvPolynomialSubst, Matrix.map_mul]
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

end Matrix

/-! ### Products of stacked determinants -/

namespace TauCeti

open Matrix

section FamilyDet

variable {R Φ N L a : Type*} [CommRing R]

/-- The stacked determinant of a constant matrix `B` over the `τ`-th variable matrix `X_τ`. -/
noncomputable def stackedDetAt [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    (τ : Φ) (B : Matrix a L R) (j : a ⊕ N → L) : MvPolynomial (Φ × N × L) R :=
  rename (Prod.mk τ) (stackedDet B j)

/-- Unfolding lemma for `TauCeti.stackedDetAt`. -/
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
  have hC : ⇑(rename (R := R) (Prod.mk τ)) ∘ ⇑(C (σ := N × L)) = ⇑C :=
    funext (rename_C (Prod.mk τ))
  rw [stackedDetAt_def, ringHom_stackedDet (rename (Prod.mk τ)), hC]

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

/-- The values at a fixed family `Y` of matrices over a field `K` of the stacked determinants of all
matrices `B` over `X_τ` are `γ * det (B * Z)`, for one scalar `γ` and one matrix `Z` over `K`
independent of `B`. The entries of `B` lie in a commutative ring `R` of which `K` is an algebra. -/
theorem exists_aeval_stackedDetAt_eq_mul_det {K : Type*} [Field K] [Algebra R K] [Fintype a]
    [DecidableEq a] [Fintype N] [DecidableEq N] [Fintype L] (τ : Φ) (j : a ⊕ N → L)
    (Y : Φ → Matrix N L K) :
    ∃ (γ : K) (Z : Matrix L a K), ∀ B : Matrix a L R,
      aeval (fun v : Φ × N × L ↦ Y v.1 v.2.1 v.2.2) (stackedDetAt τ B j) =
        γ * (B.map (algebraMap R K) * Z).det := by
  obtain ⟨γ, Z, h⟩ := exists_det_fromRows_submatrix_eq_mul_det j (Y τ)
  exact ⟨γ, Z, fun B ↦ by rw [aeval_stackedDetAt, h]⟩

/-- The product over `τ : Φ` and `k : ι τ` of the stacked determinants of `M τ k` over `X_τ`. -/
noncomputable def stackedDetProd [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype Φ] {ι : Φ → Type*} [∀ τ : Φ, Fintype (ι τ)]
    (j : a ⊕ N → L) (M : (τ : Φ) → ι τ → Matrix a L R) : MvPolynomial (Φ × N × L) R :=
  ∏ τ : Φ, ∏ k : ι τ, stackedDetAt τ (M τ k) j

/-- Unfolding lemma for `TauCeti.stackedDetProd`. -/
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

end TauCeti
