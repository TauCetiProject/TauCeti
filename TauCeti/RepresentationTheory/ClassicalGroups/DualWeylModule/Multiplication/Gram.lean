/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Gram isometry and norm submultiplicativity for the multiplication matrix

When `ν` is the row-wise sum of Young diagrams `μ` and `μ'`
(`∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i`), write
`P_κ(w) := ∑ U, (gramMatrix ℂ N κ *ᵥ w) U • bideterminant ℂ κ hκ (ssytFilling U)` for the
bideterminant combination with coefficients `G_κ *ᵥ w`, and
`‖w‖²_G := (star w ⬝ᵥ gramMatrix ℂ N κ *ᵥ w).re` for the squared Gram norm. This file proves:

* `TauCeti.DualWeylModule.transpose_mulMatrix_mul_gramMatrix_kronecker_gramMatrix_mul_mulMatrix`:
  over every commutative ring `R`, the multiplication matrix `C = mulMatrix R N h` is an isometry
  for the Gram matrices: `Cᵀ * ((G_μ ⊗ₖ G_{μ'}) * C) = G_ν`.
* `TauCeti.DualWeylModule.re_star_dotProduct_gramMatrix_mulVec_le_mul_of_mulVec_eq` and
  `TauCeti.DualWeylModule.re_star_dotProduct_gramMatrix_mulVec_le_mul_of_sum_bideterminant_eq`:
  over `ℂ`, if vectors `ξ, η, ζ` satisfy `(G_μ *ᵥ ξ ⊗ G_{μ'} *ᵥ η) ᵥ* C = G_ν *ᵥ ζ`
  (equivalently `P_ν(ζ) = P_μ(ξ) * P_{μ'}(η)`), then `‖ζ‖²_G ≤ ‖ξ‖²_G * ‖η‖²_G`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), file `src/Lib/GLn/SchurModule/GramMatrix.lean` (`New.GL.comulMatrix_isometry` and
`New.weylNormSq_le_mul_of_toPoly_eq`), formulated in the single-group semistandard-tableau model
`TauCeti.DualWeylModule` and extended to arbitrary commutative rings for the Gram isometry.
-/

public section

open MvPolynomial Matrix Finset
open scoped Kronecker ComplexOrder

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {N n : ℕ} {μ μ' ν : YoungDiagram}

/-- **The multiplication matrix is a Gram isometry.** Over every commutative ring `R`,
`Cᵀ * ((G_μ ⊗ₖ G_{μ'}) * C) = G_ν` for `C = mulMatrix R N h`. -/
theorem transpose_mulMatrix_mul_gramMatrix_kronecker_gramMatrix_mul_mulMatrix
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) :
    (mulMatrix R N h)ᵀ * ((gramMatrix R N μ ⊗ₖ gramMatrix R N μ') * mulMatrix R N h) =
      gramMatrix R N ν := by
  have hInt : (mulMatrix ℤ N h)ᵀ * ((gramMatrix ℤ N μ ⊗ₖ gramMatrix ℤ N μ') * mulMatrix ℤ N h) =
      gramMatrix ℤ N ν := by
    refine ((gramMatrix_eq_iff (R := ℤ) (N := N) (μ := ν) le_rfl).mpr fun x y ↦ ?_).symm
    have hμ := YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0
    have hμ' := YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0
    rw [weylKernel_eq_mul_of_rowLen_eq_add h le_rfl x y,
      weylKernel_eq_dotProduct_gramMatrix_mulVec hμ x y,
      weylKernel_eq_dotProduct_gramMatrix_mulVec hμ' x y,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (evalVector ν le_rfl x),
      vecMul_transpose, mulMatrix_mulVec_evalVector h le_rfl x,
      mulMatrix_mulVec_evalVector h le_rfl y]
    simp only [dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hkron : (gramMatrix ℤ N μ ⊗ₖ gramMatrix ℤ N μ').map (Int.castRingHom R) =
      gramMatrix R N μ ⊗ₖ gramMatrix R N μ' := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [← gramMatrix_map (Int.castRingHom R)]
  have hmap := congrArg (Matrix.map · (Int.castRingHom R)) hInt
  simpa only [Matrix.map_mul, transpose_map, hkron, mulMatrix_map, gramMatrix_map] using hmap

/-- **Submultiplicativity of the Weyl Gram norm (coordinate form).** Over `ℂ`, if the coordinate
vectors `ξ, η, ζ` satisfy `(G_μ *ᵥ ξ ⊗ G_{μ'} *ᵥ η) ᵥ* C = G_ν *ᵥ ζ`, then
`(star ζ ⬝ᵥ G_ν *ᵥ ζ).re ≤ (star ξ ⬝ᵥ G_μ *ᵥ ξ).re * (star η ⬝ᵥ G_{μ'} *ᵥ η).re`. -/
theorem re_star_dotProduct_gramMatrix_mulVec_le_mul_of_mulVec_eq
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    (ξ : BoundedSSYT N μ → ℂ) (η : BoundedSSYT N μ' → ℂ) (ζ : BoundedSSYT N ν → ℂ)
    (hcoord : (fun p : BoundedSSYT N μ × BoundedSSYT N μ' ↦
        (gramMatrix ℂ N μ *ᵥ ξ) p.fst * (gramMatrix ℂ N μ' *ᵥ η) p.snd) ᵥ* mulMatrix ℂ N h =
      gramMatrix ℂ N ν *ᵥ ζ) :
    (star ζ ⬝ᵥ gramMatrix ℂ N ν *ᵥ ζ).re ≤
      (star ξ ⬝ᵥ gramMatrix ℂ N μ *ᵥ ξ).re * (star η ⬝ᵥ gramMatrix ℂ N μ' *ᵥ η).re := by
  let C := mulMatrix ℂ N h
  let E := tensorEmbedding ℂ N μ ⊗ₖ tensorEmbedding ℂ N μ'
  let v : BoundedSSYT N μ × BoundedSSYT N μ' → ℂ := fun p ↦ ξ p.fst * η p.snd
  have hBE : gramMatrix ℂ N μ ⊗ₖ gramMatrix ℂ N μ' = Eᴴ * E := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, conjTranspose_tensorEmbedding,
      conjTranspose_tensorEmbedding, ← gramMatrix_def, ← gramMatrix_def]
  have hE (x y : BoundedSSYT N μ × BoundedSSYT N μ' → ℂ) :
      star (E *ᵥ x) ⬝ᵥ (E *ᵥ y) = star x ⬝ᵥ (gramMatrix ℂ N μ ⊗ₖ gramMatrix ℂ N μ') *ᵥ y := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← hBE]
  have hBv : (gramMatrix ℂ N μ ⊗ₖ gramMatrix ℂ N μ') *ᵥ v =
      fun p ↦ (gramMatrix ℂ N μ *ᵥ ξ) p.fst * (gramMatrix ℂ N μ' *ᵥ η) p.snd := by
    ext ⟨i, j⟩
    simp only [v, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  let u := E *ᵥ (C *ᵥ ζ)
  let v' := E *ᵥ v
  have huu : star u ⬝ᵥ u = star ζ ⬝ᵥ gramMatrix ℂ N ν *ᵥ ζ := by
    rw [hE, star_mulVec, ← dotProduct_mulVec, conjTranspose_mulMatrix, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc Cᵀ,
      transpose_mulMatrix_mul_gramMatrix_kronecker_gramMatrix_mul_mulMatrix h]
  have huv : star u ⬝ᵥ v' = star ζ ⬝ᵥ gramMatrix ℂ N ν *ᵥ ζ := by
    rw [hE, hBv, star_mulVec, ← dotProduct_mulVec, conjTranspose_mulMatrix, ← vecMul_transpose,
      transpose_transpose, hcoord]
  have hvv : (star v' ⬝ᵥ v').re =
      (star ξ ⬝ᵥ gramMatrix ℂ N μ *ᵥ ξ).re * (star η ⬝ᵥ gramMatrix ℂ N μ' *ᵥ η).re := by
    have h1 : star v' ⬝ᵥ v' =
        (star ξ ⬝ᵥ gramMatrix ℂ N μ *ᵥ ξ) * (star η ⬝ᵥ gramMatrix ℂ N μ' *ᵥ η) := by
      rw [hE, hBv]
      simp only [v, dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, star_dotProduct_gramMatrix_mulVec_eq_sum_normSq ξ,
      star_dotProduct_gramMatrix_mulVec_eq_sum_normSq η]
    simp [Complex.mul_re]
  have hnonneg : 0 ≤ (star (v' - u) ⬝ᵥ (v' - u)).re :=
    (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (v' - u))).left
  have hvu : (star v' ⬝ᵥ u).re = (star u ⬝ᵥ v').re := by
    rw [← Complex.conj_re, ← Complex.star_def, star_dotProduct, star_star, dotProduct_comm]
  rw [← hvv, ← huu]
  exact sub_nonneg.mp <| hnonneg.trans_eq <| by
    simp only [star_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re, hvu, huv, huu]; ring

/-- **Submultiplicativity of the Weyl Gram norm (polynomial form).** Over `ℂ`, if the bideterminant
combinations with coefficients `G_ν *ᵥ ζ` and `(G_μ *ᵥ ξ) * (G_{μ'} *ᵥ η)` are equal, then
`(star ζ ⬝ᵥ G_ν *ᵥ ζ).re ≤ (star ξ ⬝ᵥ G_μ *ᵥ ξ).re * (star η ⬝ᵥ G_{μ'} *ᵥ η).re`. -/
theorem re_star_dotProduct_gramMatrix_mulVec_le_mul_of_sum_bideterminant_eq
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) (hν : ν.colLen 0 ≤ n)
    (ξ : BoundedSSYT N μ → ℂ) (η : BoundedSSYT N μ' → ℂ) (ζ : BoundedSSYT N ν → ℂ)
    (hpoly : ∑ U, (gramMatrix ℂ N ν *ᵥ ζ) U • bideterminant ℂ ν hν (ssytFilling U) =
      (∑ p, (gramMatrix ℂ N μ *ᵥ ξ) p •
          bideterminant ℂ μ ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hν)
            (ssytFilling p)) *
        (∑ q, (gramMatrix ℂ N μ' *ᵥ η) q •
          bideterminant ℂ μ' ((YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0).trans hν)
            (ssytFilling q))) :
    (star ζ ⬝ᵥ gramMatrix ℂ N ν *ᵥ ζ).re ≤
      (star ξ ⬝ᵥ gramMatrix ℂ N μ *ᵥ ξ).re * (star η ⬝ᵥ gramMatrix ℂ N μ' *ᵥ η).re := by
  refine re_star_dotProduct_gramMatrix_mulVec_le_mul_of_mulVec_eq h ξ η ζ ?_
  have hsum : ∑ U, ((fun p : BoundedSSYT N μ × BoundedSSYT N μ' ↦
        (gramMatrix ℂ N μ *ᵥ ξ) p.fst * (gramMatrix ℂ N μ' *ᵥ η) p.snd) ᵥ* mulMatrix ℂ N h) U •
        bideterminant ℂ ν hν (ssytFilling U) =
      ∑ U, (gramMatrix ℂ N ν *ᵥ ζ) U • bideterminant ℂ ν hν (ssytFilling U) := by
    rw [hpoly, Finset.sum_mul_sum]
    calc _ = ∑ p : BoundedSSYT N μ × BoundedSSYT N μ',
            ((gramMatrix ℂ N μ *ᵥ ξ) p.fst * (gramMatrix ℂ N μ' *ᵥ η) p.snd) •
              ∑ U, mulMatrix ℂ N h p U • bideterminant ℂ ν hν (ssytFilling U) := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [← Finset.sum_smul]
          simp only [vecMul, dotProduct]
      _ = ∑ i, ∑ j, (gramMatrix ℂ N μ *ᵥ ξ) i •
            bideterminant ℂ μ ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hν)
              (ssytFilling i) *
            (gramMatrix ℂ N μ' *ᵥ η) j •
              bideterminant ℂ μ' ((YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0).trans hν)
                (ssytFilling j) := by
          simp_rw [← bideterminant_mul_bideterminant_eq_sum (R := ℂ) h hν, ← smul_mul_smul_comm]
          exact Fintype.sum_prod_type _
  exact funext fun U ↦ (linearIndependent_bideterminant_ssytFilling ℂ N ν hν).eq_coords_of_eq hsum U

end TauCeti.DualWeylModule
