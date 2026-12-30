/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Kronecker
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.LinearAlgebra.Matrix.Kronecker.LeftInverse
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication.Gram

/-!
# Multi-place weights and squared norms of products of bideterminant combinations

Fix a finite set of places `Φ`, numbers of letters `N τ` and of columns `n τ`, and polynomials in
the variables `Σ τ, Fin (N τ) × Fin (n τ)`. For a multi-place weight `κ : Φ → YoungDiagram`, the
*polynomial of a vector* `ξ` indexed by families `T` of semistandard tableaux of shapes `κ τ` is
`P_κ(ξ) := ∑ T, (G_κ *ᵥ ξ) T • ∏ τ, b_{T τ}`, where `G_κ = prodGramMatrix ℂ N κ` is the
multi-place Gram matrix and `b_{T τ}` is the standard bideterminant of `T τ` in the variables of
the place `τ`; the squared norm of `ξ` for the invariant form of `κ` is
`‖ξ‖²_κ := (star ξ ⬝ᵥ G_κ *ᵥ ξ).re`.

* `TauCeti.DualWeylModule.HasWeightNormSqLe N n κ F b`: `F` has weight `κ` and squared norm at
  most `b`, i.e. `F = P_κ(ξ)` for a vector `ξ` with `‖ξ‖²_κ ≤ b`.
* `TauCeti.DualWeylModule.HasWeightNormSqLe.one`: the constant `1` has weight `0` (the empty
  diagram at every place) and squared norm at most `1`.
* `TauCeti.DualWeylModule.HasWeightNormSqLe.mul` and
  `TauCeti.DualWeylModule.HasWeightNormSqLe.prod`: under products, and under finite products,
  the weights add row by row and the bounds multiply.

The products are handled by the multi-place multiplication matrix
`TauCeti.DualWeylModule.prodMulMatrix`, the Kronecker product over the places of the one-place
multiplication matrices `TauCeti.DualWeylModule.mulMatrix`:

* `TauCeti.DualWeylModule.sum_vecMul_prodMulMatrix_smul_prod_rename_bideterminant`: it expands
  products of multi-place bideterminant combinations;
* `TauCeti.DualWeylModule.prodMulMatrix_map`: it commutes with base change, so its entries are
  integers;
* `TauCeti.DualWeylModule.conjTranspose_prodMulMatrix`: hence its conjugate transpose is its
  transpose;
* `transpose_prodMulMatrix_mul_prodGramMatrix_kronecker_prodGramMatrix_mul_prodMulMatrix`:
  it is an isometry for the multi-place Gram matrices;
* `TauCeti.DualWeylModule.re_star_dotProduct_prodGramMatrix_mulVec_le_mul_of_vecMul_eq`: hence
  the squared norm is submultiplicative;
* `TauCeti.DualWeylModule.exists_mul_prodMulMatrix_eq_one`: when the output shapes are the
  row-wise sums of the input shapes at each place, it has a left inverse over every commutative
  ring, in particular over `ℤ`.

## Provenance

Ported from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/OneLift/ComparisonOperator/LineCoordinates.lean`
(`New.HasWeightNormSqLe`, `New.HasWeightNormSqLe.nonneg`, `New.HasWeightNormSqLe.one`,
`New.HasWeightNormSqLe.mul`, `New.HasWeightNormSqLe.prod`), with the submultiplicativity
`New.weylNormSq_le_mul_of_toPoly_eq` of `grh/src/Lib/GLn/SchurModule/GramMatrix.lean`, formulated in
the multi-place semistandard-tableau model of `TauCeti.DualWeylModule`: weights are Young diagrams
at each place and add row by row.
-/

public section

open MvPolynomial Matrix Finset
open scoped Kronecker ComplexOrder

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ]
variable {N n : Φ → ℕ} {μ μ' ν : Φ → YoungDiagram}

/-! ### The multi-place multiplication matrix -/

variable (R N) in
/-- The **multi-place multiplication matrix**. If at every place `τ` the rows of `ν τ` are those
of `μ τ` and `μ' τ` added up, it is the Kronecker product over the places of the one-place
multiplication matrices `mulMatrix R (N τ) (h τ)`, after splitting families of pairs of tableaux
into pairs of families. Its entry at a pair `(p, q)` of families of tableaux of shapes `μ` and `μ'`
and at a family `U` of shape `ν` is the product over the places of the entries
`mulMatrix R (N τ) (h τ) (p τ, q τ) (U τ)` (`prodMulMatrix_apply`). -/
noncomputable def prodMulMatrix (h : ∀ τ i, (ν τ).rowLen i = (μ τ).rowLen i + (μ' τ).rowLen i) :
    Matrix ((∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ' τ)))
      (∀ τ, BoundedSSYT (N τ) (ν τ)) R :=
  (kroneckerPi fun τ ↦ mulMatrix R (N τ) (h τ)).submatrix
    (Equiv.arrowProdEquivProdArrow Φ _ _).symm id

variable (h : ∀ τ i, (ν τ).rowLen i = (μ τ).rowLen i + (μ' τ).rowLen i)

/-- Defining formula for `prodMulMatrix`. -/
theorem prodMulMatrix_def : prodMulMatrix R N h =
    (kroneckerPi fun τ ↦ mulMatrix R (N τ) (h τ)).submatrix
      (Equiv.arrowProdEquivProdArrow Φ _ _).symm id :=
  (rfl)

@[simp]
theorem prodMulMatrix_apply (p : (∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ' τ)))
    (U : ∀ τ, BoundedSSYT (N τ) (ν τ)) :
    prodMulMatrix R N h p U = ∏ τ, mulMatrix R (N τ) (h τ) (p.1 τ, p.2 τ) (U τ) := by
  rw [prodMulMatrix_def, submatrix_apply, kroneckerPi_apply]
  -- `(arrowProdEquivProdArrow Φ _ _).symm p τ` is `(p.1 τ, p.2 τ)` by definition.
  rfl

/-- Base change of `prodMulMatrix` along any ring homomorphism `φ : R →+* S`. In particular its
entries are integers: it is the image of the multi-place multiplication matrix over `ℤ`. -/
@[simp]
theorem prodMulMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) :
    (prodMulMatrix R N h).map φ = prodMulMatrix S N h := by
  simp only [prodMulMatrix_def, ← submatrix_map, map_kroneckerPi, mulMatrix_map]

/-- The multi-place multiplication matrix has integer entries, so its conjugate transpose equals
its transpose over every commutative star ring. -/
@[simp]
theorem conjTranspose_prodMulMatrix [StarRing R] :
    (prodMulMatrix R N h)ᴴ = (prodMulMatrix R N h)ᵀ := by
  simp only [prodMulMatrix_def, conjTranspose_submatrix, transpose_submatrix,
    conjTranspose_kroneckerPi, transpose_kroneckerPi, conjTranspose_mulMatrix]

/-- **The multi-place multiplication matrix is a Gram isometry.** Over every commutative ring,
`Cᵀ * ((G_μ ⊗ₖ G_{μ'}) * C) = G_ν` for `C = prodMulMatrix R N h` and the multi-place Gram matrices
`G = prodGramMatrix`. -/
theorem transpose_prodMulMatrix_mul_prodGramMatrix_kronecker_prodGramMatrix_mul_prodMulMatrix
    [DecidableEq Φ] :
    (prodMulMatrix R N h)ᵀ * ((prodGramMatrix R N μ ⊗ₖ prodGramMatrix R N μ') *
      prodMulMatrix R N h) = prodGramMatrix R N ν := by
  -- Write everything as reindexed Kronecker products over the places and cancel the reindexing.
  simp only [prodMulMatrix_def, prodGramMatrix_def, kroneckerPi_kronecker_kroneckerPi,
    transpose_submatrix, transpose_kroneckerPi, submatrix_mul_equiv, submatrix_id_id]
  -- Multiply the Kronecker products factorwise and apply the one-place isometry at each place.
  rw [← kroneckerPi_mul, ← kroneckerPi_mul]
  simp only [transpose_mulMatrix_mul_gramMatrix_kronecker_gramMatrix_mul_mulMatrix]

/-- If the rows of `ν τ` are the sums of those of `μ τ` and `μ' τ` at each of finitely many places
`τ`, the multi-place multiplication matrix has a left inverse over every commutative ring.
Over `ℤ` this splits the inclusion of the Weyl lattice of shape `ν` into the tensor product of
those of shapes `μ` and `μ'`. -/
theorem exists_mul_prodMulMatrix_eq_one [DecidableEq Φ]
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (ν τ))] :
    ∃ L : Matrix (∀ τ, BoundedSSYT (N τ) (ν τ))
        ((∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ' τ))) R,
      L * prodMulMatrix R N h = 1 := by
  rw [prodMulMatrix_def]
  exact exists_mul_kroneckerPi_submatrix_eq_one (Equiv.arrowProdEquivProdArrow Φ _ _).symm
    fun τ ↦ exists_mul_mulMatrix_eq_one (R := R) (N := N τ) (h τ)

/-- **Multiplication of multi-place bideterminant combinations.** Over every commutative ring,
multiplying the combinations of products of standard bideterminants with coefficients `a`
(shape `μ`) and `b` (shape `μ'`) produces the combination of shape `ν` with coordinates
`(a ⊗ b) ᵥ* prodMulMatrix R N h`. -/
theorem sum_vecMul_prodMulMatrix_smul_prod_rename_bideterminant [DecidableEq Φ]
    (hν : ∀ τ, (ν τ).colLen 0 ≤ n τ) (a : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R)
    (b : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → R) :
    ∑ U, ((fun p ↦ a p.1 * b p.2) ᵥ* prodMulMatrix R N h) U •
        ∏ τ, rename (Sigma.mk τ) (bideterminant R (ν τ) (hν τ) (ssytFilling (U τ))) =
      (∑ p, a p • ∏ τ, rename (Sigma.mk τ) (bideterminant R (μ τ)
          ((YoungDiagram.colLen_le_of_rowLen_eq_add_left (h τ) 0).trans (hν τ))
          (ssytFilling (p τ)))) *
        (∑ q, b q • ∏ τ, rename (Sigma.mk τ) (bideterminant R (μ' τ)
          ((YoungDiagram.colLen_le_of_rowLen_eq_add_right (h τ) 0).trans (hν τ))
          (ssytFilling (q τ)))) := by
  -- Expand the product of two basic products place by place, then extend bilinearly.
  have key (p : (∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ' τ))) :
      (∏ τ, rename (Sigma.mk τ) (bideterminant R (μ τ)
          ((YoungDiagram.colLen_le_of_rowLen_eq_add_left (h τ) 0).trans (hν τ))
          (ssytFilling (p.1 τ)))) *
        ∏ τ, rename (Sigma.mk τ) (bideterminant R (μ' τ)
          ((YoungDiagram.colLen_le_of_rowLen_eq_add_right (h τ) 0).trans (hν τ))
          (ssytFilling (p.2 τ))) =
      ∑ U, prodMulMatrix R N h p U •
        ∏ τ, rename (Sigma.mk τ) (bideterminant R (ν τ) (hν τ) (ssytFilling (U τ))) := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [← map_mul]
    rw [Fintype.prod_congr _ _ fun τ ↦ congrArg (rename (Sigma.mk τ))
      (bideterminant_mul_bideterminant_eq_sum (R := R) (h τ) (hν τ) (p.1 τ, p.2 τ))]
    simp only [map_sum, smul_eq_C_mul, map_mul, rename_C, Fintype.prod_sum,
      Finset.prod_mul_distrib, prodMulMatrix_apply, map_prod]
  exact Matrix.sum_vecMul_smul_eq_sum_smul_mul_sum_smul key a b

/-- **Submultiplicativity of the multi-place Gram norm (coordinate form).** Over `ℂ`, if the
coordinate vectors `ξ, η, ζ` satisfy `(G_μ *ᵥ ξ ⊗ G_{μ'} *ᵥ η) ᵥ* C = G_ν *ᵥ ζ` for the
multi-place multiplication matrix `C`, then
`(star ζ ⬝ᵥ G_ν *ᵥ ζ).re ≤ (star ξ ⬝ᵥ G_μ *ᵥ ξ).re * (star η ⬝ᵥ G_{μ'} *ᵥ η).re`. -/
theorem re_star_dotProduct_prodGramMatrix_mulVec_le_mul_of_vecMul_eq [DecidableEq Φ]
    (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) (η : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ)
    (ζ : (∀ τ, BoundedSSYT (N τ) (ν τ)) → ℂ)
    (hcoord : (fun p ↦ (prodGramMatrix ℂ N μ *ᵥ ξ) p.1 * (prodGramMatrix ℂ N μ' *ᵥ η) p.2) ᵥ*
        prodMulMatrix ℂ N h = prodGramMatrix ℂ N ν *ᵥ ζ) :
    (star ζ ⬝ᵥ prodGramMatrix ℂ N ν *ᵥ ζ).re ≤
      (star ξ ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ ξ).re * (star η ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ η).re := by
  -- The multiplication matrix `C` is real, so `Cᴴ = Cᵀ`; the isometry
  -- `Cᵀ * (G_μ ⊗ₖ G_{μ'}) * C = G_ν` then makes `C ζ` a projection of `ξ ⊗ η` for the positive
  -- semidefinite form `G_μ ⊗ₖ G_{μ'}`.
  have hG : (prodMulMatrix ℂ N h)ᴴ * (prodGramMatrix ℂ N μ ⊗ₖ prodGramMatrix ℂ N μ') *
      prodMulMatrix ℂ N h = prodGramMatrix ℂ N ν := by
    rw [conjTranspose_prodMulMatrix, Matrix.mul_assoc,
      transpose_prodMulMatrix_mul_prodGramMatrix_kronecker_prodGramMatrix_mul_prodMulMatrix]
  exact (posDef_prodGramMatrix_complex μ).posSemidef
    |>.re_star_dotProduct_mulVec_le_mul_of_conjTranspose_mul_kronecker_mul_eq
      (posDef_prodGramMatrix_complex μ').posSemidef hG
      (by rw [conjTranspose_prodMulMatrix, mulVec_transpose, hcoord])

/-! ### Weight and squared norm of a polynomial -/

variable [DecidableEq Φ]

variable (N n) in
/-- **`F` has weight `κ` and squared norm at most `b`.** The polynomial `F` in the matrix variables
`Σ τ, Fin (N τ) × Fin (n τ)` is the polynomial `∑ T, (G_κ *ᵥ ξ) T • ∏ τ, b_{T τ}` of a vector `ξ`
of the weight `κ`, whose squared norm `(star ξ ⬝ᵥ G_κ *ᵥ ξ).re` for the invariant form of `κ`
(the multi-place Gram matrix `G_κ = prodGramMatrix ℂ N κ`) is at most `b`. The shapes must fit
into the columns: `(κ τ).colLen 0 ≤ n τ`. -/
def HasWeightNormSqLe (κ : Φ → YoungDiagram) (F : MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) ℂ)
    (b : ℝ) : Prop :=
  ∃ (hκ : ∀ τ, (κ τ).colLen 0 ≤ n τ) (ξ : (∀ τ, BoundedSSYT (N τ) (κ τ)) → ℂ),
    ∑ T, (prodGramMatrix ℂ N κ *ᵥ ξ) T •
        ∏ τ, rename (Sigma.mk τ) (bideterminant ℂ (κ τ) (hκ τ) (ssytFilling (T τ))) = F ∧
      (star ξ ⬝ᵥ prodGramMatrix ℂ N κ *ᵥ ξ).re ≤ b

variable {κ κ' : Φ → YoungDiagram} {F G : MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) ℂ}
  {b c : ℝ}

theorem hasWeightNormSqLe_iff : HasWeightNormSqLe N n κ F b ↔
    ∃ (hκ : ∀ τ, (κ τ).colLen 0 ≤ n τ) (ξ : (∀ τ, BoundedSSYT (N τ) (κ τ)) → ℂ),
      ∑ T, (prodGramMatrix ℂ N κ *ᵥ ξ) T •
          ∏ τ, rename (Sigma.mk τ) (bideterminant ℂ (κ τ) (hκ τ) (ssytFilling (T τ))) = F ∧
        (star ξ ⬝ᵥ prodGramMatrix ℂ N κ *ᵥ ξ).re ≤ b :=
  Iff.rfl

namespace HasWeightNormSqLe

/-- A bound on the squared norm is nonnegative. -/
theorem nonneg (hF : HasWeightNormSqLe N n κ F b) : 0 ≤ b := by
  obtain ⟨-, ξ, -, hξ⟩ := hF
  exact (Complex.nonneg_iff.mp
    ((posDef_prodGramMatrix_complex κ).posSemidef.dotProduct_mulVec_nonneg ξ)).1.trans hξ

/-- A bound on the squared norm may be weakened. -/
theorem mono (hF : HasWeightNormSqLe N n κ F b) (hbc : b ≤ c) : HasWeightNormSqLe N n κ F c := by
  obtain ⟨hκ, ξ, hF, hξ⟩ := hF
  exact ⟨hκ, ξ, hF, hξ.trans hbc⟩

/-- **The constant `1` has weight `0` and squared norm at most `1`.** -/
theorem one : HasWeightNormSqLe N n (fun _ ↦ ⊥) 1 1 := by
  refine ⟨fun _ ↦ by simp [YoungDiagram.colLen_bot], fun _ ↦ 1, ?_, ?_⟩
  · simp [bideterminant_eq_one_of_colLen_eq_zero, YoungDiagram.colLen_bot]
  · simp [dotProduct]

/-- **Under products the weights add and the bounds multiply.** If `F` has weight `κ` and squared
norm at most `b`, and `G` has weight `κ'` and squared norm at most `c`, then `F * G` has the
row-wise sum `ν` of `κ` and `κ'` as weight and squared norm at most `b * c`. -/
theorem mul (h : ∀ τ i, (ν τ).rowLen i = (κ τ).rowLen i + (κ' τ).rowLen i)
    (hF : HasWeightNormSqLe N n κ F b) (hG : HasWeightNormSqLe N n κ' G c) :
    HasWeightNormSqLe N n ν (F * G) (b * c) := by
  classical
  have hb := hF.nonneg
  obtain ⟨hκ, ξ, rfl, hξ⟩ := hF
  obtain ⟨hκ', η, rfl, hη⟩ := hG
  have hν (τ : Φ) : (ν τ).colLen 0 ≤ n τ := YoungDiagram.rowLen_eq_zero_iff.mp <| by
    rw [h τ, YoungDiagram.rowLen_eq_zero_iff.mpr (hκ τ),
      YoungDiagram.rowLen_eq_zero_iff.mpr (hκ' τ)]
  -- The coordinates of `F * G`, divided by the invertible Gram matrix of `ν`.
  obtain ⟨ζ, hζ⟩ := mulVec_surjective_iff_isUnit.mpr (posDef_prodGramMatrix_complex ν).isUnit
    ((fun p ↦ (prodGramMatrix ℂ N κ *ᵥ ξ) p.1 * (prodGramMatrix ℂ N κ' *ᵥ η) p.2) ᵥ*
      prodMulMatrix ℂ N h)
  refine ⟨hν, ζ, ?_, ?_⟩
  · rw [hζ]
    exact sum_vecMul_prodMulMatrix_smul_prod_rename_bideterminant h hν _ _
  · refine (re_star_dotProduct_prodGramMatrix_mulVec_le_mul_of_vecMul_eq h ξ η _ hζ.symm).trans ?_
    exact mul_le_mul hξ hη (Complex.nonneg_iff.mp
      ((posDef_prodGramMatrix_complex κ').posSemidef.dotProduct_mulVec_nonneg η)).1 hb

/-- **Under finite products the weights add and the bounds multiply.** If each `F i` has weight
`κ i` and squared norm at most `b i`, then `∏ i ∈ s, F i` has the row-wise sum `ν` of the weights
as weight and squared norm at most `∏ i ∈ s, b i`. -/
theorem prod {ι : Type*} {s : Finset ι} {κ : ι → Φ → YoungDiagram}
    {F : ι → MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) ℂ} {b : ι → ℝ}
    (h : ∀ τ j, (ν τ).rowLen j = ∑ i ∈ s, (κ i τ).rowLen j)
    (hF : ∀ i ∈ s, HasWeightNormSqLe N n (κ i) (F i) (b i)) :
    HasWeightNormSqLe N n ν (∏ i ∈ s, F i) (∏ i ∈ s, b i) := by
  induction s using Finset.cons_induction generalizing ν with
  | empty =>
    obtain rfl : ν = fun _ ↦ ⊥ := funext fun τ ↦
      YoungDiagram.rowLen_injective (funext fun j ↦ by simp [h, YoungDiagram.rowLen_bot])
    simpa using one
  | cons i s hi ih =>
    choose ν' hν' using fun τ ↦ YoungDiagram.exists_rowLen_eq (n := (ν τ).colLen 0)
      (g := fun j ↦ ∑ k ∈ s, (κ k τ).rowLen j)
      (fun _ _ hab ↦ Finset.sum_le_sum fun k _ ↦ (κ k τ).rowLen_anti _ _ hab) (by
        have := h τ ((ν τ).colLen 0)
        rw [YoungDiagram.rowLen_eq_zero_iff.mpr le_rfl, Finset.sum_cons] at this
        omega)
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (hF i (Finset.mem_cons_self i s)).mul (fun τ j ↦ by rw [h, Finset.sum_cons, hν'])
      (ih hν' fun k hk ↦ hF k (Finset.mem_cons_of_mem hk))

end HasWeightNormSqLe

end TauCeti.DualWeylModule
