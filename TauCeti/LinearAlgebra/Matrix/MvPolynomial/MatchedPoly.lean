/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Matched determinant polynomials

Let `R` be a commutative ring and consider polynomials in a family of variable matrices
`X_τ = (X (τ, r, c))`, indexed by `τ : Φ`, with rows `N` and columns `L`. For row and column maps
`j : m ⊕ l → N` and `f : p ⊕ l → L`, and `p × m` matrices `η τ k` over `R` with `k : ι τ`, the
**matched polynomial** is
`∏ τ, det (y⁻_τ) ^ (card (ι τ) + card N - 2 * card l) * ∏ τ, ∏ k, det (η τ k * y_τ)`,
where `y⁻_τ` is the `l × l` minor of `X_τ` in the rows `j ∘ inr` and columns `f ∘ inr`, and
`y_τ` is the `m × p` block of `X_τ` in the rows `j ∘ inl` and columns `f ∘ inl`. The subtraction
in the exponent is truncated.

## Main definitions and results

* `TauCeti.variableMinor`: the minor of the variable matrix `X_τ` in given rows and columns.
* `TauCeti.variableMinor_ne_zero`: over a nontrivial ring, a minor with injective row and column
  maps is nonzero.
* `TauCeti.matchedPoly`: the matched determinant polynomial.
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

/-- The minor `det (X (τ, i a, i' b))`, with `a b : l`, of the variable matrix in block `τ`,
taken in the rows `i` and the columns `i'`. -/
noncomputable def variableMinor [Fintype l] [DecidableEq l] (τ : Φ) (i : l → N) (i' : l → L) :
    MvPolynomial (Φ × N × L) R :=
  (of fun a b : l ↦ (X (τ, i a, i' b) : MvPolynomial (Φ × N × L) R)).det

/-- Unfolding lemma for `TauCeti.variableMinor`. -/
theorem variableMinor_def [Fintype l] [DecidableEq l] (τ : Φ) (i : l → N) (i' : l → L) :
    (variableMinor τ i i' : MvPolynomial (Φ × N × L) R) =
      (of fun a b : l ↦ (X (τ, i a, i' b) : MvPolynomial (Φ × N × L) R)).det :=
  (rfl)

/-- Over a nontrivial ring, a minor of the variable matrix with injective row map `i` and
injective column map `i'` is a nonzero polynomial. -/
theorem variableMinor_ne_zero [Nontrivial R] [Fintype l] [DecidableEq l] (τ : Φ) {i : l → N}
    {i' : l → L} (hi : i.Injective) (hi' : i'.Injective) :
    (variableMinor τ i i' : MvPolynomial (Φ × N × L) R) ≠ 0 := by
  let g : l × l → Φ × N × L := fun x ↦ (τ, x.map i i')
  have hg : g.Injective := (Prod.mk_right_injective τ).comp (hi.prodMap hi')
  have h : (variableMinor τ i i' : MvPolynomial (Φ × N × L) R) =
      rename g (mvPolynomialX l l R).det := by
    simp [det_apply, variableMinor_def, g]
  rw [h, map_ne_zero_iff _ (rename_injective g hg)]
  exact det_mvPolynomialX_ne_zero l R

/-- The matched polynomial
`∏ τ, det (y⁻_τ) ^ (card (ι τ) + card N - 2 * card l) * ∏ τ, ∏ k, det (η τ k * y_τ)`, where
`y⁻_τ` is the minor of the variable matrix in block `τ` in the rows `j ∘ inr` and columns
`f ∘ inr`, and `y_τ` is its `m × p` block in the rows `j ∘ inl` and columns `f ∘ inl`. The
subtraction in the exponent is truncated. -/
noncomputable def matchedPoly [Fintype N] [Fintype l] [DecidableEq l] [Fintype m] [Fintype p]
    [DecidableEq p] [Fintype Φ] {ι : Φ → Type*} [∀ τ, Fintype (ι τ)] (j : m ⊕ l → N)
    (f : p ⊕ l → L) (η : (τ : Φ) → ι τ → Matrix p m R) : MvPolynomial (Φ × N × L) R :=
  (∏ τ : Φ, variableMinor τ (j ∘ inr) (f ∘ inr) ^ (card (ι τ) + card N - 2 * card l)) *
    ∏ τ : Φ, ∏ k : ι τ, ((η τ k).map C * of fun a b ↦ X (τ, j (inl a), f (inl b))).det

/-- Unfolding lemma for `TauCeti.matchedPoly`. -/
theorem matchedPoly_def [Fintype N] [Fintype l] [DecidableEq l] [Fintype m] [Fintype p]
    [DecidableEq p] [Fintype Φ] {ι : Φ → Type*} [∀ τ, Fintype (ι τ)] (j : m ⊕ l → N)
    (f : p ⊕ l → L) (η : (τ : Φ) → ι τ → Matrix p m R) :
    matchedPoly j f η =
      (∏ τ : Φ, variableMinor τ (j ∘ inr) (f ∘ inr) ^ (card (ι τ) + card N - 2 * card l)) *
        ∏ τ : Φ, ∏ k : ι τ, ((η τ k).map C * of fun a b ↦ X (τ, j (inl a), f (inl b))).det :=
  (rfl)

/-- Scaling every matrix `η τ k` by `w` multiplies `matchedPoly j f η` by
`∏ τ, (w ^ card p) ^ card (ι τ)`, as each factor depending on `η` is a `p × p` determinant. -/
theorem matchedPoly_smul [Fintype N] [Fintype l] [DecidableEq l] [Fintype m] [Fintype p]
    [DecidableEq p] [Fintype Φ] {ι : Φ → Type*} [∀ τ, Fintype (ι τ)] (j : m ⊕ l → N)
    (f : p ⊕ l → L) (η : (τ : Φ) → ι τ → Matrix p m R) (w : R) :
    matchedPoly j f (fun τ k ↦ w • η τ k) =
      (∏ τ : Φ, (w ^ card p) ^ card (ι τ)) • matchedPoly j f η := by
  simp only [matchedPoly_def, smul_eq_C_mul, map_prod, map_pow]
  simp [Matrix.map_smul, ← C_mul', prod_mul_distrib, prod_const]
  ring

end TauCeti
