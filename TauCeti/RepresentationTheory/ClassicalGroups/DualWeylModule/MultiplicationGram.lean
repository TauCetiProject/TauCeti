/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication

/-!
# Gram isometry and norm submultiplicativity for the multiplication matrix

When `ν` is the row-wise sum of Young diagrams `μ` and `μ'`
(`∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i`), this file proves:

* `TauCeti.DualWeylModule.weylKernel_of_rowLen_eq_add`: the Weyl kernel factors as
  `K_ν(x, y) = K_μ(x, y) * K_{μ'}(x, y)`.
* `TauCeti.DualWeylModule.transpose_mulMatrix_mul_kronecker_gramMatrix_mul_mulMatrix`: over every
  commutative ring `R`, the multiplication matrix `C = mulMatrix R N h` is an isometry for the Gram
  matrices: `Cᵀ * ((G_μ ⊗ₖ G_{μ'}) * C) = G_ν`.
* `TauCeti.DualWeylModule.dotProduct_gramMatrix_eq_sum_normSq`: over `ℂ`, the Gram pairing
  `star w ⬝ᵥ G_κ *ᵥ w` equals `∑ k, Complex.normSq ((tensorEmbedding ℂ N κ *ᵥ w) k)`.
* `TauCeti.DualWeylModule.re_dotProduct_gramMatrix_le_mul_of_mulVec_eq` and
  `TauCeti.DualWeylModule.re_dotProduct_gramMatrix_le_mul_of_sum_bideterminant_eq`: over `ℂ`, if
  vectors `ξ, η, ζ` satisfy `P_ν(ζ) = P_μ(ξ) * P_{μ'}(η)` (equivalently
  `(G_μ *ᵥ ξ ⊗ G_{μ'} *ᵥ η) ᵥ* C = G_ν *ᵥ ζ`), then
  `‖ζ‖²_G ≤ ‖ξ‖²_G * ‖η‖²_G`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), file `src/Lib/GLn/SchurModule/GramMatrix.lean` (`New.GL.comulMatrix_isometry` and
`New.weylNormSq_le_mul_of_toPoly_eq`), formulated in the single-group semistandard-tableau model
`TauCeti.DualWeylModule` and extended to arbitrary commutative rings for the Gram isometry.
-/

public section

open MvPolynomial Matrix Finset
open scoped Kronecker

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {N n : ℕ} {μ μ' ν : YoungDiagram}

/-- **Multiplicativity of the Weyl kernel.** If `ν` is the row-wise sum of `μ` and `μ'`, then
`weylKernel ν hν x y = weylKernel μ hμ x y * weylKernel μ' hμ' x y`. -/
theorem weylKernel_of_rowLen_eq_add (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    (hν : ν.colLen 0 ≤ n) (x y : Matrix (Fin N) (Fin n) R) :
    weylKernel ν hν x y =
      weylKernel μ ((YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0).trans hν) x y *
        weylKernel μ' ((YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0).trans hν) x y := by
  obtain ⟨e, he, he'⟩ := YoungDiagram.exists_equiv_colLen_of_rowLen_eq_add h
  have hdet {a b : ℕ} (hab : a = b) (ha : a ≤ n) (hb : b ≤ n) :
      ((yᵀ * x).submatrix (Fin.castLE ha) (Fin.castLE ha)).det =
        ((yᵀ * x).submatrix (Fin.castLE hb) (Fin.castLE hb)).det := by
    subst hab
    rfl
  rw [weylKernel_def, weylKernel_def, weylKernel_def, ← e.prod_comp, Fintype.prod_sum_type]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun j _ ↦ hdet (he j) _ _)
    (Finset.prod_congr rfl fun j _ ↦ hdet (he' j) _ _)

/-- **The multiplication matrix is a Gram isometry.** Over every commutative ring `R`,
`Cᵀ * ((G_μ ⊗ₖ G_{μ'}) * C) = G_ν` for `C = mulMatrix R N h`. -/
theorem transpose_mulMatrix_mul_kronecker_gramMatrix_mul_mulMatrix
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) :
    (mulMatrix R N h)ᵀ * ((gramMatrix R N μ ⊗ₖ gramMatrix R N μ') * mulMatrix R N h) =
      gramMatrix R N ν := by
  have hInt : (mulMatrix ℤ N h)ᵀ * ((gramMatrix ℤ N μ ⊗ₖ gramMatrix ℤ N μ') * mulMatrix ℤ N h) =
      gramMatrix ℤ N ν := by
    refine ((gramMatrix_eq_iff (R := ℤ) (N := N) (μ := ν) le_rfl).mpr fun x y ↦ ?_).symm
    have hμ := YoungDiagram.colLen_le_of_rowLen_eq_add_left h 0
    have hμ' := YoungDiagram.colLen_le_of_rowLen_eq_add_right h 0
    rw [weylKernel_of_rowLen_eq_add h le_rfl x y,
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

/-- Over `ℂ`, the Gram pairing `star w ⬝ᵥ G_μ *ᵥ w` equals the sum of squared norms of the entries
of `tensorEmbedding ℂ N μ *ᵥ w`. -/
theorem dotProduct_gramMatrix_eq_sum_normSq (w : BoundedSSYT N μ → ℂ) :
    star w ⬝ᵥ gramMatrix ℂ N μ *ᵥ w =
      ((∑ k, Complex.normSq ((tensorEmbedding ℂ N μ *ᵥ w) k) : ℝ) : ℂ) := by
  have hι : (tensorEmbedding ℂ N μ)ᴴ = (tensorEmbedding ℂ N μ)ᵀ := by
    ext i j
    have hmap : tensorEmbedding ℂ N μ = (tensorEmbedding ℤ N μ).map (Int.castRingHom ℂ) :=
      (tensorEmbedding_map (Int.castRingHom ℂ)).symm
    simp [hmap, conjTranspose_apply]
  rw [gramMatrix_def, ← mulVec_mulVec, dotProduct_mulVec, ← hι, ← star_mulVec]
  exact (Finset.sum_congr rfl fun k _ ↦
    (mul_comm _ _).trans (Complex.mul_conj ((tensorEmbedding ℂ N μ *ᵥ w) k))).trans
    (map_sum Complex.ofRealHom _ Finset.univ).symm

/-- **Submultiplicativity of the Weyl Gram norm (coordinate form).** Over `ℂ`, if the coordinate
vectors `ξ, η, ζ` satisfy `(G_μ *ᵥ ξ ⊗ G_{μ'} *ᵥ η) ᵥ* C = G_ν *ᵥ ζ`, then
`(star ζ ⬝ᵥ G_ν *ᵥ ζ).re ≤ (star ξ ⬝ᵥ G_μ *ᵥ ξ).re * (star η ⬝ᵥ G_{μ'} *ᵥ η).re`. -/
theorem re_dotProduct_gramMatrix_le_mul_of_mulVec_eq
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
  have hC_conj : Cᴴ = Cᵀ := by
    ext i j; dsimp only [C]; rw [← mulMatrix_map h (Int.castRingHom ℂ)]; simp [conjTranspose_apply]
  have hBE : gramMatrix ℂ N μ ⊗ₖ gramMatrix ℂ N μ' = Eᴴ * E := by
    have hι {κ : YoungDiagram} : (tensorEmbedding ℂ N κ)ᴴ = (tensorEmbedding ℂ N κ)ᵀ := by
      ext i j; rw [← tensorEmbedding_map (Int.castRingHom ℂ)]; simp [conjTranspose_apply]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hι, hι, ← gramMatrix_def,
      ← gramMatrix_def]
  have hBv : (gramMatrix ℂ N μ ⊗ₖ gramMatrix ℂ N μ') *ᵥ v =
      fun p ↦ (gramMatrix ℂ N μ *ᵥ ξ) p.fst * (gramMatrix ℂ N μ' *ᵥ η) p.snd := by
    ext ⟨i, j⟩
    simp only [v, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  let u := E *ᵥ (C *ᵥ ζ)
  let v' := E *ᵥ v
  have huu : star u ⬝ᵥ u = star ζ ⬝ᵥ gramMatrix ℂ N ν *ᵥ ζ := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← hBE, star_mulVec, ← dotProduct_mulVec,
      hC_conj, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc Cᵀ,
      transpose_mulMatrix_mul_kronecker_gramMatrix_mul_mulMatrix h]
  have huv : star u ⬝ᵥ v' = star ζ ⬝ᵥ gramMatrix ℂ N ν *ᵥ ζ := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← hBE, hBv, star_mulVec,
      ← dotProduct_mulVec, hC_conj, ← vecMul_transpose, transpose_transpose, hcoord]
  have hvv : (star v' ⬝ᵥ v').re =
      (star ξ ⬝ᵥ gramMatrix ℂ N μ *ᵥ ξ).re * (star η ⬝ᵥ gramMatrix ℂ N μ' *ᵥ η).re := by
    have h1 : star v' ⬝ᵥ v' =
        (star ξ ⬝ᵥ gramMatrix ℂ N μ *ᵥ ξ) * (star η ⬝ᵥ gramMatrix ℂ N μ' *ᵥ η) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← hBE, hBv]
      simp only [v, dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, dotProduct_gramMatrix_eq_sum_normSq ξ, dotProduct_gramMatrix_eq_sum_normSq η]
    simp [Complex.mul_re]
  have hnonneg : 0 ≤ (star (v' - u) ⬝ᵥ (v' - u)).re := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def]
    rw [(Finset.sum_congr rfl fun k _ ↦ (mul_comm _ _).trans (Complex.mul_conj _)).trans
      (map_sum Complex.ofRealHom _ _).symm, Complex.ofRealHom_eq_coe, Complex.ofReal_re]
    exact Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _
  have hvu : (star v' ⬝ᵥ u).re = (star u ⬝ᵥ v').re := by
    rw [← Complex.conj_re, ← Complex.star_def, star_dotProduct, star_star, dotProduct_comm]
  rw [← hvv, ← huu]
  exact sub_nonneg.mp <| hnonneg.trans_eq <| by
    simp only [star_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re, hvu, huv, huu]; ring

/-- **Submultiplicativity of the Weyl Gram norm (polynomial form).** Over `ℂ`, if the bideterminant
combinations of `G_ν *ᵥ ζ` and `(G_μ *ᵥ ξ) * (G_{μ'} *ᵥ η)` are equal, then
`(star ζ ⬝ᵥ G_ν *ᵥ ζ).re ≤ (star ξ ⬝ᵥ G_μ *ᵥ ξ).re * (star η ⬝ᵥ G_{μ'} *ᵥ η).re`. -/
theorem re_dotProduct_gramMatrix_le_mul_of_sum_bideterminant_eq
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
  refine re_dotProduct_gramMatrix_le_mul_of_mulVec_eq h ξ η ζ ?_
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
          rfl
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
