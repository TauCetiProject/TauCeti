/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication.Basic
import Mathlib.Analysis.Complex.Basic
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Norm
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
* `TauCeti.DualWeylModule.transpose_prodMulMatrix_mul_prodGramMatrix_kronecker_mul_prodMulMatrix`:
  it is an isometry for the multi-place Gram matrices;
* `TauCeti.DualWeylModule.re_star_dotProduct_prodGramMatrix_mulVec_le_mul_of_vecMul_eq`: hence
  the squared norm is submultiplicative.

## Provenance

Ported from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), file `src/New/OneLift/ComparisonOperator/LineCoordinates.lean` (`New.HasWeightNormSqLe`,
`New.HasWeightNormSqLe.nonneg`, `New.HasWeightNormSqLe.one`, `New.HasWeightNormSqLe.mul`,
`New.HasWeightNormSqLe.prod`), with the submultiplicativity `New.weylNormSq_le_mul_of_toPoly_eq` of
`src/Lib/GLn/SchurModule/GramMatrix.lean`, formulated in the multi-place semistandard-tableau model
of `TauCeti.DualWeylModule`: weights are Young diagrams at each place and add row by row.
-/

public section

open MvPolynomial Matrix Finset
open scoped Kronecker ComplexOrder

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ]
variable {N n : Φ → ℕ} {μ μ' ν : Φ → YoungDiagram}

/-! ### The multi-place multiplication matrix -/

/-- The Kronecker product of two Kronecker products over `Φ` is the Kronecker product over `Φ` of
the placewise Kronecker products, after splitting families of pairs into pairs of families. -/
private theorem kroneckerPi_kronecker_kroneckerPi {a b c d : Φ → Type*}
    (A : ∀ τ, Matrix (a τ) (b τ) R) (B : ∀ τ, Matrix (c τ) (d τ) R) :
    kroneckerPi A ⊗ₖ kroneckerPi B = (kroneckerPi fun τ ↦ A τ ⊗ₖ B τ).submatrix
      (Equiv.arrowProdEquivProdArrow Φ a c).symm (Equiv.arrowProdEquivProdArrow Φ b d).symm := by
  ext ⟨p, q⟩ ⟨r, s⟩
  simp [kroneckerPi_apply, Finset.prod_mul_distrib]

variable (R N) in
/-- The **multi-place multiplication matrix**. If at every place `τ` the rows of `ν τ` are those
of `μ τ` and `μ' τ` added up, its entry at a pair `(p, q)` of families of tableaux of shapes `μ`
and `μ'` and at a family `U` of shape `ν` is the product over the places of the entries
`mulMatrix R (N τ) (h τ) (p τ, q τ) (U τ)` of the one-place multiplication matrices. -/
noncomputable def prodMulMatrix (h : ∀ τ i, (ν τ).rowLen i = (μ τ).rowLen i + (μ' τ).rowLen i) :
    Matrix ((∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ' τ)))
      (∀ τ, BoundedSSYT (N τ) (ν τ)) R :=
  Matrix.of fun p U ↦ ∏ τ, mulMatrix R (N τ) (h τ) (p.1 τ, p.2 τ) (U τ)

variable (h : ∀ τ i, (ν τ).rowLen i = (μ τ).rowLen i + (μ' τ).rowLen i)

theorem prodMulMatrix_apply (p : (∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ' τ)))
    (U : ∀ τ, BoundedSSYT (N τ) (ν τ)) :
    prodMulMatrix R N h p U = ∏ τ, mulMatrix R (N τ) (h τ) (p.1 τ, p.2 τ) (U τ) :=
  (rfl)

/-- The multi-place multiplication matrix is the Kronecker product of the one-place ones, after
splitting families of pairs of tableaux into pairs of families. -/
theorem prodMulMatrix_eq_submatrix : prodMulMatrix R N h =
    (kroneckerPi fun τ ↦ mulMatrix R (N τ) (h τ)).submatrix
      (Equiv.arrowProdEquivProdArrow Φ _ _).symm id := by
  ext p U
  simp [prodMulMatrix_apply, kroneckerPi_apply]

/-- **The multi-place multiplication matrix is a Gram isometry.** Over every commutative ring,
`Cᵀ * ((G_μ ⊗ₖ G_{μ'}) * C) = G_ν` for `C = prodMulMatrix R N h` and the multi-place Gram matrices
`G = prodGramMatrix`. -/
theorem transpose_prodMulMatrix_mul_prodGramMatrix_kronecker_mul_prodMulMatrix [DecidableEq Φ] :
    (prodMulMatrix R N h)ᵀ * ((prodGramMatrix R N μ ⊗ₖ prodGramMatrix R N μ') *
      prodMulMatrix R N h) = prodGramMatrix R N ν := by
  rw [prodMulMatrix_eq_submatrix, prodGramMatrix_def, prodGramMatrix_def,
    kroneckerPi_kronecker_kroneckerPi, transpose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, submatrix_id_id, transpose_kroneckerPi, ← kroneckerPi_mul,
    ← kroneckerPi_mul, prodGramMatrix_def]
  simp only [transpose_mulMatrix_mul_gramMatrix_kronecker_gramMatrix_mul_mulMatrix]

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
  rw [Finset.sum_mul_sum]
  calc _ = ∑ p : (∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ' τ)),
        (a p.1 * b p.2) • ∑ U, prodMulMatrix R N h p U •
          ∏ τ, rename (Sigma.mk τ) (bideterminant R (ν τ) (hν τ) (ssytFilling (U τ))) := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [← Finset.sum_smul]
        simp only [vecMul, dotProduct]
    _ = _ := by
        simp_rw [← key, ← smul_mul_smul_comm]
        exact Fintype.sum_prod_type _

/-- The multi-place Gram pairing of a vector with itself is a nonnegative complex number. -/
theorem star_dotProduct_prodGramMatrix_mulVec_nonneg [DecidableEq Φ]
    (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    0 ≤ star ξ ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ ξ := by
  rw [prodGramMatrix_def, kroneckerPi_gramMatrix_eq_conjTranspose_mul, ← mulVec_mulVec,
    dotProduct_mulVec, ← star_mulVec]
  exact dotProduct_star_self_nonneg _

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
  let E := (kroneckerPi fun τ ↦ tensorEmbedding ℂ (N τ) (μ τ)) ⊗ₖ
    kroneckerPi fun τ ↦ tensorEmbedding ℂ (N τ) (μ' τ)
  let v : (∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ :=
    fun p ↦ ξ p.1 * η p.2
  have hBE : prodGramMatrix ℂ N μ ⊗ₖ prodGramMatrix ℂ N μ' = Eᴴ * E := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, prodGramMatrix_def,
      prodGramMatrix_def, kroneckerPi_gramMatrix_eq_conjTranspose_mul,
      kroneckerPi_gramMatrix_eq_conjTranspose_mul]
  have hE (x y : (∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ) :
      star (E *ᵥ x) ⬝ᵥ (E *ᵥ y) =
        star x ⬝ᵥ (prodGramMatrix ℂ N μ ⊗ₖ prodGramMatrix ℂ N μ') *ᵥ y := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← hBE]
  have hBv : (prodGramMatrix ℂ N μ ⊗ₖ prodGramMatrix ℂ N μ') *ᵥ v =
      fun p ↦ (prodGramMatrix ℂ N μ *ᵥ ξ) p.1 * (prodGramMatrix ℂ N μ' *ᵥ η) p.2 :=
    Matrix.kronecker_mulVec_mul _ _ ξ η
  have hCt : (prodMulMatrix ℂ N h)ᴴ = (prodMulMatrix ℂ N h)ᵀ := by
    rw [prodMulMatrix_eq_submatrix, conjTranspose_submatrix, transpose_submatrix,
      conjTranspose_kroneckerPi, transpose_kroneckerPi]
    simp only [conjTranspose_mulMatrix]
  let u := E *ᵥ (prodMulMatrix ℂ N h *ᵥ ζ)
  let v' := E *ᵥ v
  have huu : star u ⬝ᵥ u = star ζ ⬝ᵥ prodGramMatrix ℂ N ν *ᵥ ζ := by
    rw [hE, star_mulVec, ← dotProduct_mulVec, hCt, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc (prodMulMatrix ℂ N h)ᵀ,
      transpose_prodMulMatrix_mul_prodGramMatrix_kronecker_mul_prodMulMatrix h]
  have huv : star u ⬝ᵥ v' = star ζ ⬝ᵥ prodGramMatrix ℂ N ν *ᵥ ζ := by
    rw [hE, hBv, star_mulVec, ← dotProduct_mulVec, hCt, ← vecMul_transpose,
      transpose_transpose, hcoord]
  have hvv : (star v' ⬝ᵥ v').re =
      (star ξ ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ ξ).re * (star η ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ η).re := by
    have hstar : star v = fun p ↦ star ξ p.1 * star η p.2 := funext fun _ ↦ star_mul' _ _
    have h1 : star v' ⬝ᵥ v' =
        (star ξ ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ ξ) * (star η ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ η) := by
      rw [hE, hBv, hstar, Matrix.mul_dotProduct_mul]
    have him := (Complex.nonneg_iff.mp (star_dotProduct_prodGramMatrix_mulVec_nonneg ξ)).2
    rw [h1, Complex.mul_re, ← him, zero_mul, sub_zero]
  have hnonneg : 0 ≤ (star (v' - u) ⬝ᵥ (v' - u)).re :=
    (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (v' - u))).1
  have hvu : (star v' ⬝ᵥ u).re = (star u ⬝ᵥ v').re := by
    rw [← Complex.conj_re, ← Complex.star_def, star_dotProduct, star_star, dotProduct_comm]
  rw [← hvv, ← huu]
  exact sub_nonneg.mp <| hnonneg.trans_eq <| by
    simp only [star_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re, hvu, huv, huu]; ring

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

namespace HasWeightNormSqLe

variable {κ κ' : Φ → YoungDiagram} {F G : MvPolynomial (Σ τ, Fin (N τ) × Fin (n τ)) ℂ}
  {b c : ℝ}

/-- A bound on the squared norm is nonnegative. -/
theorem nonneg (hF : HasWeightNormSqLe N n κ F b) : 0 ≤ b := by
  obtain ⟨-, ξ, -, hξ⟩ := hF
  exact (Complex.nonneg_iff.mp (star_dotProduct_prodGramMatrix_mulVec_nonneg ξ)).1.trans hξ

/-- There is exactly one semistandard tableau of the empty shape. -/
private theorem subsingleton_boundedSSYT_bot (M : ℕ) : Subsingleton (BoundedSSYT M ⊥) :=
  ⟨fun T T' ↦ Subtype.ext <| SemistandardYoungTableau.ext fun i j ↦ by
    rw [T.val.zeros (YoungDiagram.notMem_bot _), T'.val.zeros (YoungDiagram.notMem_bot _)]⟩

private noncomputable instance (M : ℕ) : Unique (BoundedSSYT M ⊥) :=
  @Unique.mk' _ ⟨BoundedSSYT.highestWeight ⊥ (by simp [YoungDiagram.colLen_bot])⟩
    (subsingleton_boundedSSYT_bot M)

/-- The bideterminant of the empty shape is `1`. -/
private theorem bideterminant_bot {M m : ℕ} (hm : (⊥ : YoungDiagram).colLen 0 ≤ m)
    (T : ∀ i j : ℕ, (i, j) ∈ (⊥ : YoungDiagram) → Fin M) :
    bideterminant ℂ ⊥ hm T = 1 := by
  rw [bideterminant_eq_prod_range ℂ ⊥ hm T (K := 0) (by simp [YoungDiagram.rowLen_bot]),
    Finset.prod_range_zero]

/-- The Gram matrix of the empty shape is the `1 × 1` identity matrix. -/
private theorem gramMatrix_bot (M : ℕ) : gramMatrix ℂ M ⊥ = 1 := by
  ext T U
  rw [Unique.eq_default T, Unique.eq_default U, one_apply_eq]
  have hm : (⊥ : YoungDiagram).colLen 0 ≤ 0 := by simp [YoungDiagram.colLen_bot]
  have hk := weylKernel_eq_dotProduct_gramMatrix_mulVec (R := ℂ) (N := M) hm 0 0
  simpa [weylKernel_def, YoungDiagram.rowLen_bot, evalVector_apply, bideterminant_bot,
    dotProduct, mulVec] using hk.symm

/-- **The constant `1` has weight `0` and squared norm at most `1`.** -/
theorem one : HasWeightNormSqLe N n (fun _ ↦ ⊥) 1 1 := by
  have hG : prodGramMatrix ℂ N (fun _ ↦ (⊥ : YoungDiagram)) = 1 := by
    rw [prodGramMatrix_def]
    simp only [gramMatrix_bot, kroneckerPi_one]
  refine ⟨fun _ ↦ by simp [YoungDiagram.colLen_bot], fun _ ↦ 1, ?_, ?_⟩
  · simp [hG, bideterminant_bot]
  · simp [hG, dotProduct]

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
  set v := (fun p ↦ (prodGramMatrix ℂ N κ *ᵥ ξ) p.1 * (prodGramMatrix ℂ N κ' *ᵥ η) p.2) ᵥ*
    prodMulMatrix ℂ N h
  have hdet : IsUnit (prodGramMatrix ℂ N ν).det :=
    (posDef_prodGramMatrix_complex ν).isUnit.map (detMonoidHom)
  have hζ : prodGramMatrix ℂ N ν *ᵥ ((prodGramMatrix ℂ N ν)⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  refine ⟨hν, (prodGramMatrix ℂ N ν)⁻¹ *ᵥ v, ?_, ?_⟩
  · rw [hζ]
    exact sum_vecMul_prodMulMatrix_smul_prod_rename_bideterminant h hν _ _
  · refine (re_star_dotProduct_prodGramMatrix_mulVec_le_mul_of_vecMul_eq h ξ η _ hζ.symm).trans ?_
    exact mul_le_mul hξ hη (Complex.nonneg_iff.mp
      (star_dotProduct_prodGramMatrix_mulVec_nonneg η)).1 hb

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
