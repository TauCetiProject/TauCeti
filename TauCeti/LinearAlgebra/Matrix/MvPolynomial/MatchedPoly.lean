/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal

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
-/

public section

open MvPolynomial Matrix Finset Fintype Sum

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
  have h : (mvPolynomialX N L R).submatrix i i' =
      (mvPolynomialX l l R).map (rename (Prod.map i i')) := by ext; simp [mvPolynomialX_apply]
  rw [variableMinor_def, map_ne_zero_iff _ (rename_injective _ (Prod.mk_right_injective τ)),
    mvPolynomialMinor_eq_det_submatrix, h, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det,
    map_ne_zero_iff _ (rename_injective _ (hi.prodMap hi'))]
  exact det_mvPolynomialX_ne_zero l R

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
