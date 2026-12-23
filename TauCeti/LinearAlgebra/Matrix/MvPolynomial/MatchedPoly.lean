/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.FamilySubst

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
* `TauCeti.variableMinor_ne_zero`: over a nontrivial ring, a minor with injective row and column
  maps is nonzero.
* `TauCeti.familyMvPolynomialSubst_variableMinor_id`,
  `TauCeti.familyMvPolynomialSubst_prod_variableMinor_pow`: substituting `X_σ ↦ A σ * X_σ * B σ`
  in every block multiplies the determinant of the block `τ` by `det (A τ) * det (B τ)`, and a
  product of powers of these full minors by the matching product of powers of these scalars.
* `Matrix.mvPolynomialSubst_one_mvPolynomialMinor`,
  `TauCeti.familyMvPolynomialSubst_one_variableMinor`: substituting `X ↦ X * B` multiplies a minor
  in the columns `c` by the minor of `B` on `c`, when the columns `c` of `B` vanish off `c`.
* `Matrix.det_map_mul_eq_sum_smul`: for `Y` invertible, `det (A * Z)` is a combination of the
  determinants `det (Y|_r * Z)` over the choices `r` of rows of `Y`.
* `TauCeti.matchedPoly`: the matched determinant polynomial.
* `TauCeti.map_variableMinor`, `TauCeti.aeval_variableMinor`, `TauCeti.map_matchedPoly`,
  `TauCeti.aeval_matchedPoly`: coefficient maps and evaluation.
* `TauCeti.matchedPoly_smul`: scaling every `η τ k` by `w` multiplies `matchedPoly` by
  `∏ τ, (w ^ card p) ^ card (ι τ)`.

## Attribution

Adapted from `New.Rows.variableMinor`, `New.Rows.variableMinor_ne_zero` in
`grh/src/Lib/General/LinearAlgebra/MatrixPolynomials.lean`, `New.pairedDetProd` in
`grh/src/Lib/GLn/SchurModule/GramMatrix.lean`, and `New.Rows.matchedPoly`,
`New.Rows.matchedPoly_smul` in `grh/src/New/Determinant/Exchange/ExplicitMatching.lean` of
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
The substitution in full minors is the determinant step of `New.Rows.detKernel_stdEmbFin_mul` in
`src/New/OneLift/HeckeValues/PeriodAtOne.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
The substitution in a minor of some columns, `TauCeti.familyMvPolynomialSubst_one_variableMinor`,
is adapted from `New.Rows.linSubst_variableMinor`, and the expansion
`Matrix.det_map_mul_eq_sum_smul` from the proof of `New.Rows.realPairWeil_mem_span_pairedDetProd`,
both in `src/Lib/SiegelWeil/Reproduction.lean` of the same repository at the same commit.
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
    refine Matrix.ext fun a b ↦ ?_
    simp only [submatrix_apply, Matrix.mul_apply, map_apply]
    exact (Fintype.sum_of_injective c hc _ _ (fun k hk ↦ by simp [hB k b hk]) fun _ ↦ rfl).symm
  rw [mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det, AlgHom.mapMatrix_apply, ← submatrix_map,
    mvPolynomialX_map_mvPolynomialSubst, Matrix.map_one C (map_zero C) (map_one C), Matrix.one_mul,
    h_mul, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, smul_eq_C_mul, mul_comm]

/-- **Expanding a determinant along an invertible matrix.** For `Y` invertible, the determinant
of `A * Z`, with `A` over `R` and `Z` over an `R`-algebra, is the combination of the determinants
of `Y|_r * Z` over the choices `r` of rows of `Y`, with the coefficients
`∏ a, (A * Y⁻¹) a (r a)`. -/
theorem det_map_mul_eq_sum_smul {S l m : Type*} [CommRing S] [Algebra R S] [Fintype l]
    [DecidableEq l] [Fintype m] [DecidableEq m] (A : Matrix l m R) {Y : Matrix m m R}
    (hY : IsUnit Y) (Z : Matrix m l S) :
    (A.map (algebraMap R S) * Z).det = ∑ r : l → m, (∏ a, (A * Y⁻¹) a (r a)) •
      ((Y.submatrix r id).map (algebraMap R S) * Z).det := by
  set M := A * Y⁻¹
  have hA : A = M * Y := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det Y).1 hY), Matrix.mul_one]
  -- The rows of `A * Z` are the combinations with coefficients `M` of the rows of `Y * Z`.
  have h_rows : A.map (algebraMap R S) * Z =
      of fun a ↦ ∑ k, M a k • (Y.map (algebraMap R S) * Z) k := by
    ext a b
    simp only [hA, Matrix.map_mul, Matrix.mul_assoc, of_apply, Finset.sum_apply, Pi.smul_apply,
      Matrix.mul_apply (M := M.map _), map_apply]
    simp only [Algebra.smul_def]
  rw [h_rows]
  refine ((detRowAlternating (R := S) (n := l)).toMultilinearMap.map_sum
    fun a k ↦ M a k • (Y.map (algebraMap R S) * Z) k).trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  refine (((detRowAlternating (R := S) (n := l)).toMultilinearMap.restrictScalars R).map_smul_univ
    (fun a ↦ M a (r a)) fun a ↦ (Y.map (algebraMap R S) * Z) (r a)).trans
      (congrArg _ (congrArg det (Matrix.ext fun a b ↦ ?_)))
  simp [Matrix.mul_apply]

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

/-- Over a nontrivial ring, a minor of the variable matrix with injective row map `i` and
injective column map `i'` is a nonzero polynomial. -/
theorem variableMinor_ne_zero [Nontrivial R] [Fintype l] [DecidableEq l] (τ : Φ) {i : l → N}
    {i' : l → L} (hi : i.Injective) (hi' : i'.Injective) :
    (variableMinor τ i i' : MvPolynomial (Φ × N × L) R) ≠ 0 := by
  rw [variableMinor_def, map_ne_zero_iff _ (rename_injective _ (Prod.mk_right_injective τ))]
  exact mvPolynomialMinor_ne_zero hi hi'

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
    ∏ τ : Φ, ∏ k : ι τ, ((η τ k).map C * of fun a b ↦ X (τ, j (inl a), f (inl b))).det

/-- Unfolding lemma for `TauCeti.matchedPoly`. -/
theorem matchedPoly_def :
    matchedPoly j f η =
      (∏ τ : Φ, variableMinor τ (j ∘ inr) (f ∘ inr) ^ (card (ι τ) + card N - 2 * card l)) *
        ∏ τ : Φ, ∏ k : ι τ, ((η τ k).map C * of fun a b ↦ X (τ, j (inl a), f (inl b))).det :=
  (rfl)

/-- Mapping coefficients of `matchedPoly j f η` along a ring homomorphism `φ` maps each matrix
`η τ k` entrywise by `φ`. -/
@[simp]
theorem map_matchedPoly {S : Type*} [CommRing S] (φ : R →+* S) :
    MvPolynomial.map φ (matchedPoly j f η) = matchedPoly j f fun τ k ↦ (η τ k).map φ := by
  have hX (τ : Φ) : (of fun a b ↦ (X (τ, j (inl a), f (inl b)) : MvPolynomial _ R)).map
      (MvPolynomial.map φ) = of fun a b ↦ X (τ, j (inl a), f (inl b)) := by ext; simp
  simp only [matchedPoly_def, map_mul, map_prod, map_pow, map_variableMinor, RingHom.map_det,
    RingHom.mapMatrix_apply, Matrix.map_mul, hX, Matrix.map_map, Function.comp_def, map_C]

/-- Evaluating `matchedPoly j f η` at a family of matrices `Y` over an `R`-algebra `S` replaces
each variable matrix `X_τ` by `Y τ`. -/
theorem aeval_matchedPoly {S : Type*} [CommRing S] [Algebra R S] (Y : Φ → Matrix N L S) :
    aeval (fun v : Φ × N × L ↦ Y v.1 v.2.1 v.2.2) (matchedPoly j f η) =
      (∏ τ : Φ, ((Y τ).submatrix (j ∘ inr) (f ∘ inr)).det ^ (card (ι τ) + card N - 2 * card l)) *
        ∏ τ : Φ, ∏ k : ι τ,
          ((η τ k).map (algebraMap R S) * (Y τ).submatrix (j ∘ inl) (f ∘ inl)).det := by
  have hX (τ : Φ) : (of fun a b ↦ (X (τ, j (inl a), f (inl b)) : MvPolynomial _ R)).map
      (aeval fun v ↦ Y v.1 v.2.1 v.2.2) = (Y τ).submatrix (j ∘ inl) (f ∘ inl) := by ext; simp
  simp only [matchedPoly_def, map_mul, map_prod, map_pow, aeval_variableMinor, AlgHom.map_det,
    AlgHom.mapMatrix_apply, Matrix.map_mul, hX, Matrix.map_map, Function.comp_def, aeval_C]

/-- Scaling every matrix `η τ k` by `w` multiplies `matchedPoly j f η` by
`∏ τ, (w ^ card p) ^ card (ι τ)`, as each factor depending on `η` is a `p × p` determinant. -/
theorem matchedPoly_smul (w : R) :
    matchedPoly j f (fun τ k ↦ w • η τ k) =
      (∏ τ : Φ, (w ^ card p) ^ card (ι τ)) • matchedPoly j f η := by
  simp only [matchedPoly_def, smul_eq_C_mul, map_prod, map_pow, smul_eq_mul, C_mul, implies_true,
    Matrix.map_smul, smul_mul, det_smul_of_tower, prod_mul_distrib, prod_const, card_univ]
  ring

end Matched

end TauCeti
