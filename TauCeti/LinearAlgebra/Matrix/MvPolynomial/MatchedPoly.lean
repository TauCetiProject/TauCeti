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
* `TauCeti.familyMvPolynomialSubst_X_fromBlocks`, `TauCeti.familyMvPolynomialSubst_matchedPoly`:
  the substitution `X_τ ↦ diag (K τ, 1) * X_τ * diag (H τ, 1)` sends `matchedPoly j f η` to
  `(∏ τ, det (H τ) ^ card (ι τ)) • matchedPoly j f (η * K)`.
* `TauCeti.standardFrameMatrix`: the standard frame `(1 0)`; by
  `TauCeti.stackedDetAt_standardFrameMatrix` its stacked determinant over `X_τ` is a minor of `X_τ`.

## Attribution

Adapted from `New.Rows.variableMinor`, `New.Rows.variableMinor_ne_zero` in
`grh/src/Lib/General/LinearAlgebra/MatrixPolynomials.lean`, `New.pairedDetProd` in
`grh/src/Lib/GLn/SchurModule/GramMatrix.lean`, and `New.Rows.matchedPoly`,
`New.Rows.matchedPoly_smul`, `New.Rows.standardFrame`, `New.Rows.stackedDet_standardFrame` and the
substitution step of `New.Rows.realPairWeil_matchedPoly` (the source of
`TauCeti.familyMvPolynomialSubst_matchedPoly`, separated there from the Weil representation) in
`grh/src/New/Determinant/Exchange/ExplicitMatching.lean` of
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

/-! ### Block diagonal substitutions and the standard frame -/

section Subst

variable [Fintype N] [Fintype L]

/-- Let `A_τ` be `diag (K τ, 1)` in the rows split by `j` and `B_τ` be `diag (H τ, 1)` in the
columns split by `f`. The substitution `X_τ ↦ A_τ * X_τ * B_τ` sends the variable `X (τ, j r, f c)`
to the entry `(r, c)` of `diag (K τ, 1) * Y_τ * diag (H τ, 1)`, where `Y_τ` is the variable matrix
with rows and columns read through `j` and `f`. -/
theorem familyMvPolynomialSubst_X_fromBlocks {S : Type*} [CommSemiring S] [Fintype l]
    [DecidableEq l] [Fintype m] [Fintype p]
    (j : m ⊕ l ≃ N) (f : p ⊕ l ≃ L) (K : Φ → Matrix m m S) (H : Φ → Matrix p p S) (τ : Φ)
    (r : m ⊕ l) (c : p ⊕ l) :
    familyMvPolynomialSubst (fun τ ↦ (fromBlocks (K τ) 0 0 1).submatrix j.symm j.symm)
        (fun τ ↦ (fromBlocks (H τ) 0 0 1).submatrix f.symm f.symm) (X (τ, j r, f c)) =
      (fromBlocks ((K τ).map C) 0 0 1 * (of fun r c ↦ X (τ, j r, f c)) *
        fromBlocks ((H τ).map C) 0 0 1 : Matrix (m ⊕ l) (p ⊕ l) (MvPolynomial (Φ × N × L) S))
        r c := by
  -- Reindexing `diag (K τ, 1)` along `j.symm` and back along `j` gives it again, with `C` applied.
  have hA : (((fromBlocks (K τ) 0 0 1).submatrix j.symm j.symm).map
      (C (σ := Φ × N × L))).submatrix j j = fromBlocks ((K τ).map C) 0 0 1 := by
    rw [submatrix_map, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id, fromBlocks_map,
      Matrix.map_zero _ (map_zero C), Matrix.map_zero _ (map_zero C),
      Matrix.map_one _ (map_zero C) (map_one C)]
  have hB : (((fromBlocks (H τ) 0 0 1).submatrix f.symm f.symm).map
      (C (σ := Φ × N × L))).submatrix f f = fromBlocks ((H τ).map C) 0 0 1 := by
    rw [submatrix_map, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id, fromBlocks_map,
      Matrix.map_zero _ (map_zero C), Matrix.map_zero _ (map_zero C),
      Matrix.map_one _ (map_zero C) (map_one C)]
  have hX : ((mvPolynomialX N L S).map (rename (Prod.mk τ))).submatrix j f =
      of fun r c ↦ (X (τ, j r, f c) : MvPolynomial (Φ × N × L) S) := by
    ext
    simp [mvPolynomialX_apply]
  have hM : ((((fromBlocks (K τ) 0 0 1).submatrix j.symm j.symm : Matrix N N S).map C *
      (mvPolynomialX N L S).map (rename (Prod.mk τ)) *
      ((fromBlocks (H τ) 0 0 1).submatrix f.symm f.symm : Matrix L L S).map C :
        Matrix N L (MvPolynomial (Φ × N × L) S))).submatrix ⇑j ⇑f =
      fromBlocks ((K τ).map C) 0 0 1 * (of fun r c ↦ X (τ, j r, f c)) *
        fromBlocks ((H τ).map C) 0 0 1 := by
    rw [← submatrix_mul_equiv _ _ j f f, ← submatrix_mul_equiv _ _ j j f, hA, hB, hX]
  rw [familyMvPolynomialSubst_X]
  exact congrFun (congrFun hM r) c

variable [Fintype l] [DecidableEq l] [Fintype m] [Fintype p] [DecidableEq p] [Fintype Φ]
  {ι : Φ → Type*} [∀ τ, Fintype (ι τ)]

/-- The substitution `X_τ ↦ diag (K τ, 1) * X_τ * diag (H τ, 1)`, block diagonal for the splittings
`j` of the rows and `f` of the columns, fixes the minor `y⁻_τ` and sends the block `y_τ` to
`K τ * y_τ * H τ`. So it sends `matchedPoly j f η` to `matchedPoly j f (η * K)`, times
`∏ τ, det (H τ) ^ card (ι τ)`. -/
theorem familyMvPolynomialSubst_matchedPoly (j : m ⊕ l ≃ N) (f : p ⊕ l ≃ L)
    (η : (τ : Φ) → ι τ → Matrix p m R) (K : Φ → Matrix m m R) (H : Φ → Matrix p p R) :
    familyMvPolynomialSubst (fun τ ↦ (fromBlocks (K τ) 0 0 1).submatrix j.symm j.symm)
        (fun τ ↦ (fromBlocks (H τ) 0 0 1).submatrix f.symm f.symm) (matchedPoly j f η) =
      (∏ τ : Φ, (H τ).det ^ card (ι τ)) • matchedPoly j f fun τ k ↦ η τ k * K τ := by
  set S := familyMvPolynomialSubst (fun τ ↦ (fromBlocks (K τ) 0 0 1).submatrix j.symm j.symm)
    (fun τ ↦ (fromBlocks (H τ) 0 0 1).submatrix f.symm f.symm) with hS
  -- The minor `y⁻_τ` is the determinant of the block of variables in the rows and columns `inr`.
  have hMinor (τ : Φ) : (variableMinor τ (j ∘ inr) (f ∘ inr) : MvPolynomial (Φ × N × L) R) =
      (of fun a b ↦ (X (τ, j (inr a), f (inr b)) : MvPolynomial (Φ × N × L) R)).det := by
    rw [variableMinor_def, mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det]
    congr 1
    ext
    simp [mvPolynomialX_apply]
  -- `S` fixes the variables of `y⁻_τ` and sends `y_τ` to `K τ * y_τ * H τ`.
  have hNeg (τ : Φ) : (of fun a b ↦ (X (τ, j (inr a), f (inr b)) : MvPolynomial _ R)).map S =
      of fun a b ↦ X (τ, j (inr a), f (inr b)) := by
    ext a b
    simp only [map_apply, of_apply, hS, familyMvPolynomialSubst_X_fromBlocks]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hPos (τ : Φ) : (of fun a b ↦ (X (τ, j (inl a), f (inl b)) : MvPolynomial _ R)).map S =
      (K τ).map C * (of fun a b ↦ X (τ, j (inl a), f (inl b))) * (H τ).map C := by
    ext a b
    simp only [map_apply, of_apply, hS, familyMvPolynomialSubst_X_fromBlocks]
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hC : (fun x ↦ S (C x)) = C := funext fun x ↦ algHom_C S x
  have hDet (τ : Φ) (k : ι τ) : S ((η τ k).map C * of fun a b ↦ X (τ, j (inl a), f (inl b))).det =
      C (H τ).det * ((η τ k * K τ).map C * of fun a b ↦ X (τ, j (inl a), f (inl b))).det := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply]
    simp only [Matrix.map_mul, hPos, Matrix.map_map, Function.comp_def, hC, ← Matrix.mul_assoc,
      Matrix.det_mul, RingHom.map_det, RingHom.mapMatrix_apply]
    ring
  simp only [matchedPoly_def, map_mul, map_prod, map_pow, hMinor, AlgHom.map_det,
    AlgHom.mapMatrix_apply, hNeg, hDet, prod_mul_distrib, prod_const, card_univ, smul_eq_C_mul]
  ring

end Subst

section Frame

variable [DecidableEq L]

omit [CommRing R] in
/-- The standard frame `(1 0)` for an embedding `e : p ⊕ N ↪ L`: the `p × L` matrix whose row `k`
is the standard basis vector at `e (inl k)`. -/
noncomputable def standardFrameMatrix [Zero R] [One R] (e : p ⊕ N ↪ L) : Matrix p L R :=
  (1 : Matrix L L R).submatrix (e ∘ inl) id

omit [CommRing R] in
/-- The entry `(k, c)` of the standard frame is `1` if `c = e (inl k)` and `0` otherwise. -/
@[simp]
theorem standardFrameMatrix_apply [Zero R] [One R] (e : p ⊕ N ↪ L) (k : p) (c : L) :
    (standardFrameMatrix e : Matrix p L R) k c = if e (inl k) = c then 1 else 0 :=
  Matrix.one_apply

/-- The stacked determinant of the standard frame `(1 0)` over `X_τ` is the minor of `X_τ` in all
rows and the columns `e ∘ inr`. -/
theorem stackedDetAt_standardFrameMatrix [Fintype N] [DecidableEq N] [Fintype p] [DecidableEq p]
    (e : p ⊕ N ↪ L) (τ : Φ) :
    (stackedDetAt τ (standardFrameMatrix e) e : MvPolynomial (Φ × N × L) R) =
      variableMinor τ id (e ∘ inr) := by
  rw [stackedDetAt_eq_det, variableMinor_def, mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det]
  -- After reordering the columns by `e`, the frame contributes the identity block.
  trans (fromBlocks (1 : Matrix p p (MvPolynomial (Φ × N × L) R)) 0
    (of fun i k ↦ X (τ, i, e (inl k))) (of fun i k ↦ X (τ, i, e (inr k)))).det
  · congr 1
    ext (i | i) (k | k) <;> simp [Matrix.one_apply, apply_ite C, mvPolynomialX_apply]
  · rw [det_fromBlocks_zero₁₂, det_one, one_mul]
    congr 1
    ext
    simp [mvPolynomialX_apply]

end Frame

end TauCeti
