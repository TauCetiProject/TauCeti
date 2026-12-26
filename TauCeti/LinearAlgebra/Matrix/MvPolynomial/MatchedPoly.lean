/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.StackedDet
public import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.FamilySubst
import TauCeti.Data.Matrix.Mul

/-!
# Matched determinant polynomials

Let `R` be a commutative ring and consider polynomials in a family of variable matrices
`X_τ = (X (τ, r, c))`, indexed by `τ : Φ`, with rows `N` and columns `L`. For row and column maps
`j : m ⊕ l → N` and `f : p ⊕ l → L`, and `p × m` matrices `η τ k` over `R` with `k : ι τ`, the
**matched polynomial** is
`∏ τ, det (y⁻_τ) ^ (card (ι τ) + card N - 2 * card l) * ∏ τ, ∏ k, det (η τ k * y_τ)`,
where `y⁻_τ` is the `l × l` minor of `X_τ` in the rows `j ∘ inr` and columns `f ∘ inr`, and
`y_τ` is the `m × p` block of `X_τ` in the rows `j ∘ inl` and columns `f ∘ inl`. The subtraction
in the exponent is truncated; it is exact when `2 * card l ≤ card N`.

This is the determinant data matched with `TauCeti.stackedDetProd` on the other side of an
exchange identity between products of determinants.

## Main definitions and results

* `TauCeti.variableMinor`: the minor `Matrix.mvPolynomialMinor` renamed into the block `X_τ`.
* `TauCeti.variableMinor_eq_det`: the minor as a determinant of variables.
* `TauCeti.rename_variableMinor`: renaming the blocks, rows and columns of the variables of a minor
  gives the minor in the renamed block, rows and columns.
* `TauCeti.variableMinor_ne_zero_iff`: over a nontrivial ring, a minor is nonzero exactly when
  its row and column maps are injective.
* `TauCeti.familyMvPolynomialSubst_variableMinor_id`,
  `TauCeti.familyMvPolynomialSubst_prod_variableMinor_pow`: substituting `X_σ ↦ A σ * X_σ * B σ`
  in every block multiplies the determinant of the block `τ` by `det (A τ) * det (B τ)`, and a
  product of powers of these full minors by the matching product of powers of these scalars.
* `Matrix.mvPolynomialSubst_one_mvPolynomialMinor`,
  `TauCeti.familyMvPolynomialSubst_one_variableMinor`: substituting `X ↦ X * B` multiplies a minor
  in the columns `c` by the minor of `B` on `c`, when the columns `c` of `B` vanish off `c`.
* `TauCeti.pairedDetProd`: the product `∏ τ, ∏ k, det (η τ k * y_τ)`, the second factor of the
  matched polynomial.
* `TauCeti.matchedPoly`: the matched determinant polynomial.
* `TauCeti.map_variableMinor`, `TauCeti.aeval_variableMinor`, `TauCeti.map_pairedDetProd`,
  `TauCeti.aeval_pairedDetProd`, `TauCeti.map_matchedPoly`, `TauCeti.aeval_matchedPoly`:
  coefficient maps and evaluation.
* `TauCeti.matchedPoly_smul`: scaling every `η τ k` by `w` multiplies `matchedPoly` by
  `∏ τ, (w ^ card p) ^ card (ι τ)`.
* `TauCeti.map_matchedPoly_of_map_blocks`: the image of `matchedPoly` under an endomorphism that
  fixes the variables of the minors `y⁻_τ` and sends each block `y_τ` to `K τ * y_τ * H τ`.
* `TauCeti.familyMvPolynomialSubst_matchedPoly`: the substitution
  `X_τ ↦ diag (K τ, 1) * X_τ * diag (H τ, 1)` sends `matchedPoly j f η` to
  `(∏ τ, det (H τ) ^ card (ι τ)) • matchedPoly j f (η * K)`.
  `TauCeti.familyMvPolynomialSubst_one_right_matchedPoly` and
  `TauCeti.familyMvPolynomialSubst_one_left_matchedPoly` are the cases `H = 1` and `K = 1`, where
  the column map `f`, respectively the row map `j`, may be arbitrary.
* `TauCeti.stackedDetAt_submatrix_one`: the stacked determinant of the standard frame `(1 0)`, the
  matrix of some rows of the identity, over `X_τ` is a minor of `X_τ`.
  `TauCeti.stackedDetProd_submatrix_one` is the product of these over all `τ` and `k : ι τ`.

## Attribution

Adapted from `New.Rows.variableMinor`, `New.Rows.variableMinor_ne_zero` in
`grh/src/Lib/General/LinearAlgebra/MatrixPolynomials.lean`, `New.pairedDetProd` in
`grh/src/Lib/GLn/SchurModule/GramMatrix.lean`, and `New.Rows.matchedPoly`,
`New.Rows.matchedPoly_smul`, `New.Rows.stackedDet_standardFrame` and the
substitution step of `New.Rows.realPairWeil_matchedPoly` (the source of
`TauCeti.familyMvPolynomialSubst_matchedPoly`, separated there from the Weil representation) in
`grh/src/New/Determinant/Exchange/ExplicitMatching.lean` of
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
The substitution in full minors is the determinant step of `New.Rows.detKernel_stdEmbFin_mul` in
`src/New/OneLift/HeckeValues/PeriodAtOne.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
The substitution in a minor of some columns, `TauCeti.familyMvPolynomialSubst_one_variableMinor`,
is adapted from `New.Rows.linSubst_variableMinor` in `src/Lib/SiegelWeil/Reproduction.lean` of the
same repository at the same commit.
-/

public section

open MvPolynomial Matrix Finset Fintype Sum

namespace Matrix

variable {R m n t : Type*} [CommRing R] [Fintype m] [Fintype n] [Fintype t] [DecidableEq t]

/-- **Right substitution in a minor whose columns `B` preserves.** If every column `c b` of `B`
vanishes off the rows `c`, substituting `X * B` for the generic matrix multiplies the minor in the
rows `i` and the columns `c` by the minor of `B` in the rows and the columns `c`. -/
theorem mvPolynomialSubst_one_mvPolynomialMinor [DecidableEq m] (B : Matrix n n R) (i : t → m)
    (c : t → n) (hB : ∀ k b, k ∉ Set.range c → B k (c b) = 0) :
    mvPolynomialSubst 1 B (mvPolynomialMinor R i c) =
      (B.submatrix c c).det • mvPolynomialMinor R i c := by
  by_cases hc : c.Injective
  swap
  · rw [mvPolynomialMinor_eq_zero_of_not_injective_right i hc, map_zero, smul_zero]
  have h_mul : (mvPolynomialX m n R * B.map C).submatrix i c =
      (mvPolynomialX m n R).submatrix i c * (B.submatrix c c).map C := by
    rw [submatrix_mul_of_injective_right _ _ i c c hc fun k b hk ↦
      by_contra fun h ↦ hk (by simp [hB k b h]), submatrix_map]
  rw [mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det, AlgHom.mapMatrix_apply, ← submatrix_map,
    mvPolynomialX_map_mvPolynomialSubst, Matrix.map_one C (map_zero C) (map_one C), Matrix.one_mul,
    h_mul, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, smul_eq_C_mul, mul_comm]

end Matrix

namespace TauCeti

variable {R Φ N L l m p : Type*} [CommRing R]

/-- The minor `det (X (τ, i a, i' b))` of the variable matrix in block `τ` in the rows `i` and
columns `i'`: the generic minor `Matrix.mvPolynomialMinor R i i'` renamed into block `τ`. -/
noncomputable def variableMinor [Fintype l] [DecidableEq l] (τ : Φ) (i : l → N) (i' : l → L) :
    MvPolynomial (Φ × N × L) R :=
  rename (Prod.mk τ) (mvPolynomialMinor R i i')

/-- Unfolding lemma for `TauCeti.variableMinor`. -/
theorem variableMinor_def [Fintype l] [DecidableEq l] (τ : Φ) (i : l → N) (i' : l → L) :
    (variableMinor τ i i' : MvPolynomial (Φ × N × L) R) =
      rename (Prod.mk τ) (mvPolynomialMinor R i i') := (rfl)

/-- `variableMinor τ i i'` is the determinant of the matrix of variables `X (τ, i a, i' b)`. -/
theorem variableMinor_eq_det [Fintype l] [DecidableEq l] (τ : Φ) (i : l → N) (i' : l → L) :
    (variableMinor τ i i' : MvPolynomial (Φ × N × L) R) =
      (of fun a b ↦ X (τ, i a, i' b)).det := by
  rw [variableMinor_def, mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det]
  congr 1
  ext
  simp [mvPolynomialX_apply]

/-- Renaming the blocks by `g`, the rows by `r` and the columns by `c` sends the minor of block `τ`
in the rows `i` and columns `i'` to the minor of block `g τ` in the rows `r ∘ i` and columns
`c ∘ i'`. -/
@[simp]
theorem rename_variableMinor {Φ' N' L' : Type*} [Fintype l] [DecidableEq l] (g : Φ → Φ')
    (r : N → N') (c : L → L') (τ : Φ) (i : l → N) (i' : l → L) :
    rename (Prod.map g (Prod.map r c)) (variableMinor τ i i' : MvPolynomial (Φ × N × L) R) =
      variableMinor (g τ) (r ∘ i) (c ∘ i') := by
  rw [variableMinor_eq_det, variableMinor_eq_det, AlgHom.map_det]
  congr 1
  ext
  simp

/-- A minor of one variable block is nonzero over a nontrivial ring exactly when the row and column
lists have no repetitions. Renaming the variables into the block preserves nonvanishing. -/
theorem variableMinor_ne_zero_iff [Nontrivial R] [Fintype l] [DecidableEq l] (τ : Φ)
    {i : l → N} {i' : l → L} :
    (variableMinor τ i i' : MvPolynomial (Φ × N × L) R) ≠ 0 ↔ i.Injective ∧ i'.Injective := by
  rw [variableMinor_def, map_ne_zero_iff _ (rename_injective _ (Prod.mk_right_injective τ)),
    mvPolynomialMinor_ne_zero_iff]

/-- Over a nontrivial ring, a minor of the variable matrix with injective row map `i` and
injective column map `i'` is a nonzero polynomial. -/
theorem variableMinor_ne_zero [Nontrivial R] [Fintype l] [DecidableEq l] (τ : Φ) {i : l → N}
    {i' : l → L} (hi : i.Injective) (hi' : i'.Injective) :
    (variableMinor τ i i' : MvPolynomial (Φ × N × L) R) ≠ 0 :=
  (variableMinor_ne_zero_iff τ).2 ⟨hi, hi'⟩

/-- Mapping coefficients of `variableMinor τ i i'` along `φ` gives the same minor over `S`. -/
@[simp]
theorem map_variableMinor [Fintype l] [DecidableEq l] {S : Type*} [CommRing S] (φ : R →+* S)
    (τ : Φ) (i : l → N) (i' : l → L) :
    MvPolynomial.map φ (variableMinor τ i i') = variableMinor τ i i' := by
  rw [variableMinor_def, variableMinor_def, map_rename, map_mvPolynomialMinor]

/-- Evaluating `variableMinor τ i i'` at a family of matrices `Y` over an `R`-algebra `S` gives
the minor of `Y τ` in the rows `i` and the columns `i'`. -/
theorem aeval_variableMinor [Fintype l] [DecidableEq l] {S : Type*} [CommRing S] [Algebra R S]
    (τ : Φ) (i : l → N) (i' : l → L) (Y : Φ → Matrix N L S) :
    aeval (fun v : Φ × N × L ↦ Y v.1 v.2.1 v.2.2)
      (variableMinor τ i i' : MvPolynomial (Φ × N × L) R) =
      ((Y τ).submatrix i i').det := by
  rw [variableMinor_def, aeval_rename]
  exact aeval_mvPolynomialMinor R (Y τ) i i'

/-- **Two-sided substitution in a full minor**: substituting `X_σ ↦ A σ * X_σ * B σ` in every
block multiplies the determinant of the block `τ` by `det (A τ) * det (B τ)`. -/
@[simp]
theorem familyMvPolynomialSubst_variableMinor_id [Fintype N] [DecidableEq N]
    (A B : Φ → Matrix N N R) (τ : Φ) :
    familyMvPolynomialSubst A B (variableMinor τ id id : MvPolynomial (Φ × N × N) R) =
      ((A τ).det * (B τ).det) • variableMinor τ id id := by
  rw [variableMinor_def, familyMvPolynomialSubst_rename, mvPolynomialMinor_eq_det_submatrix,
    submatrix_id_id, AlgHom.map_det, AlgHom.mapMatrix_apply,
    mvPolynomialX_map_mvPolynomialSubst, det_mul, det_mul]
  -- The outer factors are the constants `det (A τ)` and `det (B τ)`.
  simp only [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_mul, rename_C, smul_eq_C_mul]
  ring

/-- **Two-sided substitution in a product of full minors**: substituting `X_σ ↦ A σ * X_σ * B σ`
in every block multiplies `∏ τ, det (X_τ) ^ c τ` by `∏ τ, (det (A τ) * det (B τ)) ^ c τ`. -/
theorem familyMvPolynomialSubst_prod_variableMinor_pow [Fintype Φ] [Fintype N] [DecidableEq N]
    (A B : Φ → Matrix N N R) (c : Φ → ℕ) :
    familyMvPolynomialSubst A B (∏ τ, (variableMinor τ id id : MvPolynomial (Φ × N × N) R) ^ c τ) =
      (∏ τ, ((A τ).det * (B τ).det) ^ c τ) • ∏ τ, variableMinor τ id id ^ c τ := by
  simp only [map_prod, map_pow, familyMvPolynomialSubst_variableMinor_id, smul_eq_C_mul, mul_pow,
    Finset.prod_mul_distrib, map_mul]

/-- **Right substitution in a minor whose columns `B τ` preserves.** If every column `c b` of
`B τ` vanishes off the rows `c`, substituting `X_σ ↦ X_σ * B σ` in every block multiplies the
minor of the block `τ` in the rows `i` and the columns `c` by the minor of `B τ` in the rows and
the columns `c`. -/
theorem familyMvPolynomialSubst_one_variableMinor [Fintype N] [DecidableEq N] [Fintype L]
    [Fintype l] [DecidableEq l] (B : Φ → Matrix L L R) (τ : Φ) (i : l → N) (c : l → L)
    (hB : ∀ k b, k ∉ Set.range c → B τ k (c b) = 0) :
    familyMvPolynomialSubst 1 B (variableMinor τ i c : MvPolynomial (Φ × N × L) R) =
      ((B τ).submatrix c c).det • variableMinor τ i c := by
  rw [variableMinor_def, familyMvPolynomialSubst_rename, Pi.one_apply,
    mvPolynomialSubst_one_mvPolynomialMinor (B τ) i c hB, map_smul]

section Paired

variable [Fintype m] [Fintype p] [DecidableEq p] [Fintype Φ] {ι : Φ → Type*} [∀ τ, Fintype (ι τ)]

/-- The paired determinant product `∏ τ, ∏ k, det (η τ k * y_τ)`, where `y_τ` is the `m × p`
block of the variable matrix in block `τ` in the rows `i` and the columns `i'`. -/
noncomputable def pairedDetProd (i : m → N) (i' : p → L) (η : (τ : Φ) → ι τ → Matrix p m R) :
    MvPolynomial (Φ × N × L) R :=
  ∏ τ : Φ, ∏ k : ι τ, ((η τ k).map C * of fun a b ↦ X (τ, i a, i' b)).det

/-- Unfolding lemma for `TauCeti.pairedDetProd`. -/
theorem pairedDetProd_def (i : m → N) (i' : p → L) (η : (τ : Φ) → ι τ → Matrix p m R) :
    pairedDetProd i i' η =
      ∏ τ : Φ, ∏ k : ι τ, ((η τ k).map C * of fun a b ↦ X (τ, i a, i' b)).det :=
  (rfl)

/-- Mapping coefficients of `pairedDetProd i i' η` along a ring homomorphism `φ` maps each matrix
`η τ k` entrywise by `φ`. -/
@[simp]
theorem map_pairedDetProd {S : Type*} [CommRing S] (φ : R →+* S) (i : m → N) (i' : p → L)
    (η : (τ : Φ) → ι τ → Matrix p m R) :
    MvPolynomial.map φ (pairedDetProd i i' η) = pairedDetProd i i' fun τ k ↦ (η τ k).map φ := by
  have hX (τ : Φ) : (of fun a b ↦ (X (τ, i a, i' b) : MvPolynomial _ R)).map
      (MvPolynomial.map φ) = of fun a b ↦ X (τ, i a, i' b) := by ext; simp
  simp only [pairedDetProd_def, map_prod, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.map_mul, hX, Matrix.map_map, Function.comp_def, map_C]

/-- Evaluating `pairedDetProd i i' η` at a family of matrices `Y` over an `R`-algebra `S` gives
`∏ τ, ∏ k, det (η τ k * Y_τ)`, with `Y_τ` the submatrix of `Y τ` in the rows `i` and the
columns `i'`. -/
theorem aeval_pairedDetProd {S : Type*} [CommRing S] [Algebra R S] (i : m → N) (i' : p → L)
    (η : (τ : Φ) → ι τ → Matrix p m R) (Y : Φ → Matrix N L S) :
    aeval (fun v : Φ × N × L ↦ Y v.1 v.2.1 v.2.2) (pairedDetProd i i' η) =
      ∏ τ : Φ, ∏ k : ι τ, ((η τ k).map (algebraMap R S) * (Y τ).submatrix i i').det := by
  have hX (τ : Φ) : (of fun a b ↦ (X (τ, i a, i' b) : MvPolynomial _ R)).map
      (aeval fun v ↦ Y v.1 v.2.1 v.2.2) = (Y τ).submatrix i i' := by ext; simp
  simp only [pairedDetProd_def, map_prod, AlgHom.map_det, AlgHom.mapMatrix_apply,
    Matrix.map_mul, hX, Matrix.map_map, Function.comp_def, aeval_C]

end Paired

section Matched

variable [Fintype N] [Fintype l] [DecidableEq l] [Fintype m] [Fintype p] [DecidableEq p]
  [Fintype Φ] {ι : Φ → Type*} [∀ τ, Fintype (ι τ)] (j : m ⊕ l → N) (f : p ⊕ l → L)
  (η : (τ : Φ) → ι τ → Matrix p m R)

/-- The matched polynomial
`∏ τ, det (y⁻_τ) ^ (card (ι τ) + card N - 2 * card l) * ∏ τ, ∏ k, det (η τ k * y_τ)`, where
`y⁻_τ` is the minor of the variable matrix in block `τ` in the rows `j ∘ inr` and columns
`f ∘ inr`, and `y_τ` is its `m × p` block in the rows `j ∘ inl` and columns `f ∘ inl`. The
subtraction in the exponent is truncated; it is exact when `2 * card l ≤ card N`. -/
noncomputable def matchedPoly : MvPolynomial (Φ × N × L) R :=
  (∏ τ : Φ, variableMinor τ (j ∘ inr) (f ∘ inr) ^ (card (ι τ) + card N - 2 * card l)) *
    pairedDetProd (j ∘ inl) (f ∘ inl) η

/-- Unfolding lemma for `TauCeti.matchedPoly`. -/
theorem matchedPoly_def :
    matchedPoly j f η =
      (∏ τ : Φ, variableMinor τ (j ∘ inr) (f ∘ inr) ^ (card (ι τ) + card N - 2 * card l)) *
        ∏ τ : Φ, ∏ k : ι τ, ((η τ k).map C * of fun a b ↦ X (τ, j (inl a), f (inl b))).det :=
  (rfl)

/-- The matched polynomial is the product of the powers of the minors `det (y⁻_τ)` with the
paired determinant product of the blocks `y_τ`. -/
theorem matchedPoly_eq_mul_pairedDetProd :
    matchedPoly j f η =
      (∏ τ : Φ, variableMinor τ (j ∘ inr) (f ∘ inr) ^ (card (ι τ) + card N - 2 * card l)) *
        pairedDetProd (j ∘ inl) (f ∘ inl) η :=
  (rfl)

/-- Mapping coefficients of `matchedPoly j f η` along a ring homomorphism `φ` maps each matrix
`η τ k` entrywise by `φ`. -/
@[simp]
theorem map_matchedPoly {S : Type*} [CommRing S] (φ : R →+* S) :
    MvPolynomial.map φ (matchedPoly j f η) = matchedPoly j f fun τ k ↦ (η τ k).map φ := by
  simp only [matchedPoly_eq_mul_pairedDetProd, map_mul, map_prod, map_pow, map_variableMinor,
    map_pairedDetProd]

/-- Evaluating `matchedPoly j f η` at a family of matrices `Y` over an `R`-algebra `S` replaces
each variable matrix `X_τ` by `Y τ`. -/
theorem aeval_matchedPoly {S : Type*} [CommRing S] [Algebra R S] (Y : Φ → Matrix N L S) :
    aeval (fun v : Φ × N × L ↦ Y v.1 v.2.1 v.2.2) (matchedPoly j f η) =
      (∏ τ : Φ, ((Y τ).submatrix (j ∘ inr) (f ∘ inr)).det ^ (card (ι τ) + card N - 2 * card l)) *
        ∏ τ : Φ, ∏ k : ι τ,
          ((η τ k).map (algebraMap R S) * (Y τ).submatrix (j ∘ inl) (f ∘ inl)).det := by
  rw [matchedPoly_eq_mul_pairedDetProd, map_mul, aeval_pairedDetProd]
  simp only [map_prod, map_pow, aeval_variableMinor]

/-- Scaling every matrix `η τ k` by `w` multiplies `matchedPoly j f η` by
`∏ τ, (w ^ card p) ^ card (ι τ)`, as each factor depending on `η` is a `p × p` determinant. -/
theorem matchedPoly_smul (w : R) :
    matchedPoly j f (fun τ k ↦ w • η τ k) =
      (∏ τ : Φ, (w ^ card p) ^ card (ι τ)) • matchedPoly j f η := by
  simp only [matchedPoly_def, smul_eq_C_mul, map_prod, map_pow, smul_eq_mul, C_mul, implies_true,
    Matrix.map_smul, smul_mul, det_smul_of_tower, prod_mul_distrib, prod_const, card_univ]
  ring

end Matched

/-! ### Block diagonal substitutions and the standard frame -/

section Subst

variable [Fintype N] [Fintype L] [Fintype l] [DecidableEq l] [Fintype m] [Fintype p]
  [DecidableEq p] [Fintype Φ] {ι : Φ → Type*} [∀ τ, Fintype (ι τ)]

omit [Fintype L] in
/-- If an endomorphism `S` fixes the variables of the minors `y⁻_τ` and sends each block `y_τ` to
`K τ * y_τ * H τ`, then it sends `matchedPoly j f η` to `matchedPoly j f (η * K)`, times
`∏ τ, det (H τ) ^ card (ι τ)`. -/
theorem map_matchedPoly_of_map_blocks (j : m ⊕ l → N) (f : p ⊕ l → L)
    (η : (τ : Φ) → ι τ → Matrix p m R) (K : Φ → Matrix m m R) (H : Φ → Matrix p p R)
    (S : MvPolynomial (Φ × N × L) R →ₐ[R] MvPolynomial (Φ × N × L) R)
    (hNeg : ∀ τ, (of fun a b ↦ (X (τ, j (inr a), f (inr b)) : MvPolynomial _ R)).map S =
      of fun a b ↦ X (τ, j (inr a), f (inr b)))
    (hPos : ∀ τ, (of fun a b ↦ (X (τ, j (inl a), f (inl b)) : MvPolynomial _ R)).map S =
      (K τ).map C * (of fun a b ↦ X (τ, j (inl a), f (inl b))) * (H τ).map C) :
    S (matchedPoly j f η) =
      (∏ τ : Φ, (H τ).det ^ card (ι τ)) • matchedPoly j f fun τ k ↦ η τ k * K τ := by
  have hC : (fun x ↦ S (C x)) = C := funext fun x ↦ algHom_C S x
  have hDet (τ : Φ) (k : ι τ) : S ((η τ k).map C * of fun a b ↦ X (τ, j (inl a), f (inl b))).det =
      C (H τ).det * ((η τ k * K τ).map C * of fun a b ↦ X (τ, j (inl a), f (inl b))).det := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply]
    simp only [Matrix.map_mul, hPos, Matrix.map_map, Function.comp_def, hC, ← Matrix.mul_assoc,
      Matrix.det_mul, RingHom.map_det, RingHom.mapMatrix_apply]
    ring
  simp only [matchedPoly_def, map_mul, map_prod, map_pow, variableMinor_eq_det, AlgHom.map_det,
    AlgHom.mapMatrix_apply, Function.comp_apply, hNeg, hDet, prod_mul_distrib, prod_const,
    card_univ, smul_eq_C_mul]
  ring

/-- The substitution `X_τ ↦ diag (K τ, 1) * X_τ * diag (H τ, 1)`, block diagonal for the splittings
`j` of the rows and `f` of the columns, fixes the minor `y⁻_τ` and sends the block `y_τ` to
`K τ * y_τ * H τ`. So it sends `matchedPoly j f η` to `matchedPoly j f (η * K)`, times
`∏ τ, det (H τ) ^ card (ι τ)`. -/
@[simp]
theorem familyMvPolynomialSubst_matchedPoly (j : m ⊕ l ≃ N) (f : p ⊕ l ≃ L)
    (η : (τ : Φ) → ι τ → Matrix p m R) (K : Φ → Matrix m m R) (H : Φ → Matrix p p R) :
    familyMvPolynomialSubst (fun τ ↦ (fromBlocks (K τ) 0 0 1).submatrix j.symm j.symm)
        (fun τ ↦ (fromBlocks (H τ) 0 0 1).submatrix f.symm f.symm) (matchedPoly j f η) =
      (∏ τ : Φ, (H τ).det ^ card (ι τ)) • matchedPoly j f fun τ k ↦ η τ k * K τ := by
  refine map_matchedPoly_of_map_blocks j f η K H _ (fun τ ↦ ?_) fun τ ↦ ?_
  all_goals
    ext a b
    simp only [map_apply, of_apply, familyMvPolynomialSubst_submatrix_X]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- The substitution `X_τ ↦ diag (K τ, 1) * X_τ`, block diagonal for the splitting `j` of the rows,
sends `matchedPoly j f η` to `matchedPoly j f (η * K)`. The column map `f` is arbitrary. -/
@[simp]
theorem familyMvPolynomialSubst_one_right_matchedPoly [DecidableEq L] (j : m ⊕ l ≃ N)
    (f : p ⊕ l → L) (η : (τ : Φ) → ι τ → Matrix p m R) (K : Φ → Matrix m m R) :
    familyMvPolynomialSubst (fun τ ↦ (fromBlocks (K τ) 0 0 1).submatrix j.symm j.symm)
        (fun _ ↦ 1) (matchedPoly j f η) = matchedPoly j f fun τ k ↦ η τ k * K τ := by
  refine (map_matchedPoly_of_map_blocks j f η K (fun _ ↦ 1) _ (fun τ ↦ ?_) fun τ ↦ ?_).trans
    (by simp)
  all_goals
    ext a b
    simp [Matrix.mul_apply, ← j.sum_comp, mvPolynomialX_apply, Matrix.one_apply, apply_ite C]

/-- The substitution `X_τ ↦ X_τ * diag (H τ, 1)`, block diagonal for the splitting `f` of the
columns, multiplies `matchedPoly j f η` by `∏ τ, det (H τ) ^ card (ι τ)`. The row map `j` is
arbitrary. -/
@[simp]
theorem familyMvPolynomialSubst_one_left_matchedPoly [DecidableEq N]
    (j : m ⊕ l → N) (f : p ⊕ l ≃ L) (η : (τ : Φ) → ι τ → Matrix p m R) (H : Φ → Matrix p p R) :
    familyMvPolynomialSubst (fun _ ↦ 1)
        (fun τ ↦ (fromBlocks (H τ) 0 0 1).submatrix f.symm f.symm) (matchedPoly j f η) =
      (∏ τ : Φ, (H τ).det ^ card (ι τ)) • matchedPoly j f η := by
  classical
  refine (map_matchedPoly_of_map_blocks j f η (fun _ ↦ 1) H _ (fun τ ↦ ?_) fun τ ↦ ?_).trans
    (by simp)
  all_goals
    ext a b
    simp [Matrix.mul_apply, ← f.sum_comp, mvPolynomialX_apply, Matrix.one_apply, apply_ite C]

end Subst

/-- The stacked determinant of the standard frame `(1 0)`, the rows `e ∘ inl` of the identity, over
`X_τ` is the minor of `X_τ` in all rows and the columns `e ∘ inr`. -/
@[simp]
theorem stackedDetAt_submatrix_one [DecidableEq L] [Fintype N] [DecidableEq N] [Fintype p]
    [DecidableEq p] (e : p ⊕ N ↪ L) (τ : Φ) :
    stackedDetAt τ ((1 : Matrix L L R).submatrix (e ∘ inl) id) e =
      variableMinor τ id (e ∘ inr) := by
  rw [stackedDetAt_def, stackedDet_submatrix_one, variableMinor_def]

/-- The product of the stacked determinants of the standard frame `(1 0)`, with `card (ι τ)` factors
at `τ`, is the product of the powers `card (ι τ)` of the minors of `X_τ` in all rows and the columns
`e ∘ inr`. -/
@[simp]
theorem stackedDetProd_submatrix_one [DecidableEq L] [Fintype N] [DecidableEq N] [Fintype p]
    [DecidableEq p] [Fintype Φ] {ι : Φ → Type*} [∀ τ, Fintype (ι τ)] (e : p ⊕ N ↪ L) :
    stackedDetProd e (fun τ (_ : ι τ) ↦ (1 : Matrix L L R).submatrix (e ∘ inl) id) =
      ∏ τ, variableMinor τ id (e ∘ inr) ^ card (ι τ) := by
  simp only [stackedDetProd_def, stackedDetAt_submatrix_one, prod_const, card_univ]

end TauCeti
