/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.BlockSucc
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Branching.Vector
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
import Mathlib.Analysis.Complex.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.HighestCoefficient
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication.Gram
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible

/-!
# Gram operator norm bound for equivariant branching matrices

For branching from `GL_{N+1}` to `GL_N × GL_1`, an equivariant matrix
`T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ` intertwining `schurMatrix ν (blockSucc u)`
with `(det u)^d • schurMatrix μ₀ u` on `U(N)` has a bilinear Gram-adjoint `C` satisfying
`G_ν * C = Tᵀ * G_{μ₀}` and `T * C = m • 1` (by Schur's lemma). When `T` is real (`Tᴴ = Tᵀ`),
`C` is also the Hermitian Gram-adjoint, and Cauchy–Schwarz for the positive definite Gram form
bounds the operator norm squared of `T` by `‖C *ᵥ v‖²_G` for any unit vector `v`. Applied to an
integral matrix `B` whose action on the highest-weight covector gives `c • branchVector ℂ hγ hκ`,
norm submultiplicativity for the multiplication matrix yields `‖B *ᵥ ξ‖²_G ≤ c² · ‖ξ‖²_G`.

## Main results

* `TauCeti.DualWeylModule.exists_gramMatrix_mul_eq_transpose_mul_and_mul_eq_smul_one`: existence of
  the bilinear Gram-adjoint `C` and scalar `m` with `G_ν * C = Tᵀ * G_{μ₀}` and `T * C = m • 1`.
* `TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_eq_mul_of_adjoint_mul_eq_smul`: scaling
  of the Gram form under the Gram-adjoint `C`.
* `TauCeti.DualWeylModule.re_star_dotProduct_gramMatrix_mulVec_le_of_adjoint_mul_eq_smul`:
  Gram operator norm bound from a Gram-adjoint `C` with `T * C = m • 1` and a unit vector `v`.
* `TauCeti.DualWeylModule.re_star_dotProduct_gramMatrix_mulVec_le_of_branchVector`: for an
  integral `U(N)`-equivariant matrix `B` whose top row on `G_{μ₀} *ᵥ ev_1` expands to
  `c • branchVector ℂ hγ hκ`,
  `(star (B *ᵥ ξ) ⬝ᵥ G_{μ₀} *ᵥ (B *ᵥ ξ)).re ≤ c² * (star ξ ⬝ᵥ G_ν *ᵥ ξ).re`.

## References

* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5 and Theorem 8.1.1.

## Provenance

Adapted from `New.GL.exists_adjoint_mul_eq_smul_one`,
`New.GL.weylNormSq_mulVec_eq_mul_of_adjoint_mul_eq_smul`,
`New.GL.weylNormSq_mulVec_le_of_adjoint_mul_eq_smul`, and
`New.GL.weylNormSq_mulVec_le_of_equivariant` in `src/Lib/GLn/Branching/NormBound.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC) at
revision `72fead1`, formulated in the single-place semistandard-tableau model
`TauCeti.DualWeylModule` and requiring equivariance only on `unitaryGroup (Fin N) ℂ`.
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace TauCeti.DualWeylModule

variable {N n : ℕ}

/-- **Bilinear Gram-adjoint and Schur scalar for a `U(N)`-equivariant branching matrix.** If
`T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ` satisfies
`T * schurMatrix ν (blockSucc u) = (det u)^d • (schurMatrix μ₀ u * T)` for all `u ∈ U(N)`, then
there exist `C` and `m : ℂ` with `G_ν * C = Tᵀ * G_{μ₀}` and `T * C = m • 1`. -/
theorem exists_gramMatrix_mul_eq_transpose_mul_and_mul_eq_smul_one {μ₀ ν : YoungDiagram}
    [DecidableEq (BoundedSSYT N μ₀)] {d : ℕ}
    {T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ}
    (hT : ∀ u : unitaryGroup (Fin N) ℂ,
      T * schurMatrix ν (blockSucc (u : Matrix (Fin N) (Fin N) ℂ)) =
        (u : Matrix (Fin N) (Fin N) ℂ).det ^ d •
          (schurMatrix μ₀ (u : Matrix (Fin N) (Fin N) ℂ) * T)) :
    ∃ (C : Matrix (BoundedSSYT (N + 1) ν) (BoundedSSYT N μ₀) ℂ) (m : ℂ),
      gramMatrix ℂ (N + 1) ν * C = Tᵀ * gramMatrix ℂ N μ₀ ∧ T * C = m • 1 := by
  classical
  have hG_det : IsUnit (gramMatrix ℂ (N + 1) ν).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_gramMatrix (N := N + 1) (μ := ν) fun x hx ↦ by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.zero_lt_real]
      exact sq_pos_of_pos (norm_pos_iff.mpr hx)).isUnit
  let C := (gramMatrix ℂ (N + 1) ν)⁻¹ * (Tᵀ * gramMatrix ℂ N μ₀)
  have hGC : gramMatrix ℂ (N + 1) ν * C = Tᵀ * gramMatrix ℂ N μ₀ :=
    mul_nonsing_inv_cancel_left _ _ hG_det
  have hcomm (u : unitaryGroup (Fin N) ℂ) :
      T * C * schurMatrix μ₀ (u : Matrix (Fin N) (Fin N) ℂ) =
        schurMatrix μ₀ (u : Matrix (Fin N) (Fin N) ℂ) * (T * C) := by
    let U : Matrix (Fin N) (Fin N) ℂ := u
    let uT : unitaryGroup (Fin N) ℂ := ⟨Uᵀ, by
      rw [mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      have hu : U * Uᴴ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp u.prop
      have hstar : Uᵀᴴ = Uᴴᵀ := by ext i j; rfl
      rw [hstar, ← transpose_mul, hu, transpose_one]⟩
    have hGC_adj : gramMatrix ℂ (N + 1) ν * (schurMatrix ν (blockSucc U) * C) =
        gramMatrix ℂ (N + 1) ν * (U.det ^ d • (C * schurMatrix μ₀ U)) := calc
      gramMatrix ℂ (N + 1) ν * (schurMatrix ν (blockSucc U) * C)
        = (T * schurMatrix ν (blockSucc (uT : Matrix (Fin N) (Fin N) ℂ)))ᵀ *
            gramMatrix ℂ N μ₀ := by
          rw [← Matrix.mul_assoc, gramMatrix_mul_schurMatrix, transpose_blockSucc,
            Matrix.mul_assoc, hGC, ← Matrix.mul_assoc, transpose_mul]
      _ = U.det ^ d • (Tᵀ * (gramMatrix ℂ N μ₀ * schurMatrix μ₀ U)) := by
          rw [hT uT, gramMatrix_mul_schurMatrix]
          simp only [uT, det_transpose, transpose_smul, transpose_mul, Matrix.smul_mul,
            Matrix.mul_assoc]
      _ = gramMatrix ℂ (N + 1) ν * (U.det ^ d • (C * schurMatrix μ₀ U)) := by
          rw [← Matrix.mul_assoc, ← hGC, Matrix.mul_smul, Matrix.mul_assoc]
    have hadj : schurMatrix ν (blockSucc U) * C = U.det ^ d • (C * schurMatrix μ₀ U) := by
      simpa only [nonsing_inv_mul_cancel_left _ _ hG_det] using
        congrArg ((gramMatrix ℂ (N + 1) ν)⁻¹ * ·) hGC_adj
    have hdet_ne : U.det ^ d ≠ 0 :=
      pow_ne_zero d (det_ne_zero_of_right_inverse (mem_unitaryGroup_iff.mp u.prop))
    exact smul_right_injective _ hdet_ne (by
      dsimp only
      rw [Matrix.mul_assoc T C, ← Matrix.mul_smul T, ← hadj, ← Matrix.mul_assoc, hT u,
        Matrix.smul_mul, Matrix.mul_assoc])
  obtain ⟨m, hm⟩ := exists_eq_smul_one_of_commute_schurMatrix hcomm
  exact ⟨C, m, hGC, hm⟩

/-- **Scaling of the Gram form under a Gram-adjoint with `T * C = m • 1`.** If `T` has real entries
(`Tᴴ = Tᵀ`), `G_ν * C = Tᵀ * G_{μ₀}`, and `T * C = m • 1`, then `C` scales the Gram form by `m`. -/
theorem star_dotProduct_gramMatrix_mulVec_eq_mul_of_adjoint_mul_eq_smul {μ₀ ν : YoungDiagram}
    [DecidableEq (BoundedSSYT N μ₀)]
    {T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ}
    {C : Matrix (BoundedSSYT (N + 1) ν) (BoundedSSYT N μ₀) ℂ} {m : ℂ}
    (hT_real : Tᴴ = Tᵀ) (hGC : gramMatrix ℂ (N + 1) ν * C = Tᵀ * gramMatrix ℂ N μ₀)
    (hTC : T * C = m • 1) (y : BoundedSSYT N μ₀ → ℂ) :
    star (C *ᵥ y) ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ (C *ᵥ y) =
      m * (star y ⬝ᵥ gramMatrix ℂ N μ₀ *ᵥ y) := by
  have hG_herm {k : ℕ} {μ : YoungDiagram} : (gramMatrix ℂ k μ)ᴴ = gramMatrix ℂ k μ := by
    rw [gramMatrix_def, ← conjTranspose_tensorEmbedding, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have hCG := congrArg conjTranspose hGC
  rw [conjTranspose_mul, conjTranspose_mul, hG_herm, hG_herm, ← hT_real,
    conjTranspose_conjTranspose] at hCG
  have hCGC : Cᴴ * (gramMatrix ℂ (N + 1) ν * C) = m • gramMatrix ℂ N μ₀ := by
    rw [← Matrix.mul_assoc, hCG, Matrix.mul_assoc, hTC, Matrix.mul_smul, Matrix.mul_one]
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hCGC,
    smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Gram operator norm bound from a Gram-adjoint with `T * C = m • 1`.** If `T` has real entries
(`Tᴴ = Tᵀ`), `G_ν * C = Tᵀ * G_{μ₀}`, `T * C = m • 1`, and `v` is a `G_{μ₀}`-unit vector with
`‖C *ᵥ v‖²_{G_ν} ≤ M`, then `‖T *ᵥ ξ‖²_{G_{μ₀}} ≤ M * ‖ξ‖²_{G_ν}` for every `ξ`. -/
theorem re_star_dotProduct_gramMatrix_mulVec_le_of_adjoint_mul_eq_smul {μ₀ ν : YoungDiagram}
    [DecidableEq (BoundedSSYT N μ₀)]
    {T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ}
    {C : Matrix (BoundedSSYT (N + 1) ν) (BoundedSSYT N μ₀) ℂ} {m : ℂ} {M : ℝ}
    (hT_real : Tᴴ = Tᵀ) (hGC : gramMatrix ℂ (N + 1) ν * C = Tᵀ * gramMatrix ℂ N μ₀)
    (hTC : T * C = m • 1) {v : BoundedSSYT N μ₀ → ℂ}
    (hv : (star v ⬝ᵥ gramMatrix ℂ N μ₀ *ᵥ v).re = 1)
    (hM : (star (C *ᵥ v) ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ (C *ᵥ v)).re ≤ M)
    (ξ : BoundedSSYT (N + 1) ν → ℂ) :
    (star (T *ᵥ ξ) ⬝ᵥ gramMatrix ℂ N μ₀ *ᵥ (T *ᵥ ξ)).re ≤
      M * (star ξ ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ ξ).re := by
  have hreal {k : ℕ} {μ : YoungDiagram} (y : BoundedSSYT k μ → ℂ) :
      star y ⬝ᵥ gramMatrix ℂ k μ *ᵥ y = ((star y ⬝ᵥ gramMatrix ℂ k μ *ᵥ y).re : ℂ) := by
    rw [star_dotProduct_gramMatrix_mulVec_eq_sum_normSq]; simp
  set s : ℝ := (star (C *ᵥ v) ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ (C *ᵥ v)).re
  set t : ℝ := (star (T *ᵥ ξ) ⬝ᵥ gramMatrix ℂ N μ₀ *ᵥ (T *ᵥ ξ)).re
  set r : ℝ := (star ξ ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ ξ).re
  have hm : m = (s : ℂ) := by
    have h1 := star_dotProduct_gramMatrix_mulVec_eq_mul_of_adjoint_mul_eq_smul hT_real hGC hTC v
    rw [hreal v, hv, Complex.ofReal_one, mul_one, hreal (C *ᵥ v)] at h1
    exact h1.symm
  have hE (x y : BoundedSSYT (N + 1) ν → ℂ) :
      star (tensorEmbedding ℂ (N + 1) ν *ᵥ x) ⬝ᵥ (tensorEmbedding ℂ (N + 1) ν *ᵥ y) =
        star x ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ y := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_tensorEmbedding,
      ← gramMatrix_def]
  have hpair : star ξ ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ (C *ᵥ (T *ᵥ ξ)) = (t : ℂ) := by
    rw [mulVec_mulVec, mulVec_mulVec, hGC, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      ← hT_real, dotProduct_mulVec, ← star_mulVec, hreal (T *ᵥ ξ)]
  have hpair' : star (C *ᵥ (T *ᵥ ξ)) ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ ξ = (t : ℂ) := by
    have h := congrArg star (hE ξ (C *ᵥ (T *ᵥ ξ)) ▸ hpair)
    rwa [star_dotProduct, star_star, hE, Complex.star_def, Complex.conj_ofReal] at h
  have hbb : star (C *ᵥ (T *ᵥ ξ)) ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ (C *ᵥ (T *ᵥ ξ)) =
      (s : ℂ) * (t : ℂ) := by
    rw [star_dotProduct_gramMatrix_mulVec_eq_mul_of_adjoint_mul_eq_smul hT_real hGC hTC, hm,
      hreal (T *ᵥ ξ)]
  have hnn (x : BoundedSSYT (N + 1) ν → ℂ) : 0 ≤ (star x ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ x).re := by
    rw [← hE]; exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg _)).left
  have hcs_re : 0 ≤ s * (s * r - t) := by
    have hξ : star ξ ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ ξ = (r : ℂ) := hreal ξ
    have hcs := hnn ((s : ℂ) • ξ - C *ᵥ (T *ᵥ ξ))
    simp only [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, mulVec_sub, mulVec_smul, hξ,
      hpair, hpair', hbb, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at hcs
    linarith
  have hs_nn : 0 ≤ s := hnn (C *ᵥ v)
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · have hb0 : tensorEmbedding ℂ (N + 1) ν *ᵥ (C *ᵥ (T *ᵥ ξ)) = 0 :=
      dotProduct_star_self_eq_zero.mp (by rw [hE, hbb, ← hs0]; simp)
    have ht0 : t = 0 := Complex.ofReal_eq_zero.mp (by rw [← hpair, ← hE, hb0, dotProduct_zero])
    exact ht0 ▸ mul_nonneg (hs_nn.trans hM) (hnn ξ)
  · exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right hcs_re hs_pos)).trans
      (mul_le_mul_of_nonneg_right hM (hnn ξ))

/-- **Gram norm bound for an integral branching matrix.** Let `ν = γ + κ` (as sums of row lengths)
with `γ.colLen 0 ≤ N + 1`, `κ.colLen 0 ≤ N`, `μ₀.colLen 0 ≤ N`, and `ν.colLen 0 ≤ n`. If an
integral matrix `B : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℤ` is `U(N)`-equivariant
with determinant exponent `d` and sends `G_{μ₀} *ᵥ ev_1` on the left to the coordinates of
`c • branchVector ℂ hγ hκ`, then
`‖B *ᵥ ξ‖²_{G_{μ₀}} ≤ c² * ‖ξ‖²_{G_ν}` for every complex vector `ξ`. -/
theorem re_star_dotProduct_gramMatrix_mulVec_le_of_branchVector {γ κ ν μ₀ : YoungDiagram}
    (hγκ : ∀ i, ν.rowLen i = γ.rowLen i + κ.rowLen i) (hγ : γ.colLen 0 ≤ N + 1)
    (hκ : κ.colLen 0 ≤ N) (hμ₀ : μ₀.colLen 0 ≤ N) (hνn : ν.colLen 0 ≤ n) {d : ℕ} {c : ℤ}
    {B : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℤ}
    (hB_top : ∑ U, ((gramMatrix ℂ N μ₀ *ᵥ evalVector μ₀ hμ₀ (1 : Matrix (Fin N) (Fin N) ℂ)) ᵥ*
        B.map (Int.castRingHom ℂ)) U • bideterminant ℂ ν hνn (ssytFilling U) =
      (c : ℂ) • branchVector ℂ hγ hκ
        ((YoungDiagram.colLen_le_of_rowLen_eq_add_left hγκ 0).trans hνn)
        ((YoungDiagram.colLen_le_of_rowLen_eq_add_right hγκ 0).trans hνn))
    (hB_eq : ∀ u : unitaryGroup (Fin N) ℂ,
      B.map (Int.castRingHom ℂ) * schurMatrix ν (blockSucc (u : Matrix (Fin N) (Fin N) ℂ)) =
        (u : Matrix (Fin N) (Fin N) ℂ).det ^ d •
          (schurMatrix μ₀ (u : Matrix (Fin N) (Fin N) ℂ) * B.map (Int.castRingHom ℂ)))
    (ξ : BoundedSSYT (N + 1) ν → ℂ) :
    (star (B.map (Int.castRingHom ℂ) *ᵥ ξ) ⬝ᵥ
        gramMatrix ℂ N μ₀ *ᵥ (B.map (Int.castRingHom ℂ) *ᵥ ξ)).re ≤
      (c : ℝ) ^ 2 * (star ξ ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ ξ).re := by
  classical
  let T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ := B.map (Int.castRingHom ℂ)
  have hT_real : Tᴴ = Tᵀ := by ext i j; simp [T]
  obtain ⟨C, m, hGC, hTC⟩ := exists_gramMatrix_mul_eq_transpose_mul_and_mul_eq_smul_one hB_eq
  have hperm1 (k : ℕ) : (1 : Equiv.Perm (Fin k)).permMatrix ℂ = 1 := by
    ext i j; simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply]
  let v : BoundedSSYT N μ₀ → ℂ := evalVector μ₀ hμ₀ (1 : Matrix (Fin N) (Fin N) ℂ)
  have hv : (star v ⬝ᵥ gramMatrix ℂ N μ₀ *ᵥ v).re = 1 := by
    have h1 := star_evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self (R := ℂ) (hμ := hμ₀) 1
    rw [hperm1 N] at h1; rw [h1, Complex.one_re]
  let σ : Equiv.Perm (Fin (N + 1)) := finRotate (N + 1)
  have hγn := (YoungDiagram.colLen_le_of_rowLen_eq_add_left hγκ 0).trans hνn
  have hκn := (YoungDiagram.colLen_le_of_rowLen_eq_add_right hγκ 0).trans hνn
  have hP : (σ.permMatrix ℂ)ᵀ =
      (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ).submatrix σ.symm id := by
    ext i j
    simp only [transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, submatrix_apply, id_eq, Matrix.one_apply, eq_comm]
    simp only [Equiv.eq_symm_apply, eq_comm]
  have hpoly : ∑ U, (gramMatrix ℂ (N + 1) ν *ᵥ (C *ᵥ v)) U • bideterminant ℂ ν hνn (ssytFilling U) =
      (∑ p, (gramMatrix ℂ (N + 1) γ *ᵥ ((c : ℂ) • evalVector γ hγ (σ.permMatrix ℂ))) p •
          bideterminant ℂ γ hγn (ssytFilling p)) *
        (∑ q, (gramMatrix ℂ (N + 1) κ *ᵥ
            evalVector κ (hκ.trans (Nat.le_succ N)) (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) q •
          bideterminant ℂ κ hκn (ssytFilling q)) := by
    rw [mulVec_mulVec, hGC, ← mulVec_mulVec, mulVec_transpose, hB_top, branchVector_def,
      ← gramPoly_apply, ← gramPoly_apply, map_smul, evalVector_one_eq_single_highestWeight,
      gramPoly_single_highestWeight, smul_mul_assoc]
    congr 2
    rw [← Matrix.mul_one (σ.permMatrix ℂ), ← schurMatrix_mulVec_evalVector,
      evalVector_one_eq_single_highestWeight, gramPoly_schurMatrix_mulVec,
      gramPoly_single_highestWeight, hP]
  have hCv_le : (star (C *ᵥ v) ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ (C *ᵥ v)).re ≤ (c : ℝ) ^ 2 := by
    refine (re_star_dotProduct_gramMatrix_mulVec_le_mul_of_sum_bideterminant_eq hγκ hνn
      ((c : ℂ) • evalVector γ hγ (σ.permMatrix ℂ)) (evalVector κ (hκ.trans (Nat.le_succ N)) 1)
      (C *ᵥ v) hpoly).trans_eq ?_
    have h1 := star_evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self (R := ℂ) (hμ := hγ) σ
    have h2 := star_evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self (R := ℂ)
      (hμ := hκ.trans (Nat.le_succ N)) 1
    rw [hperm1 (N + 1)] at h2
    simp only [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, h1, h2,
      mul_one, Complex.star_def, Complex.one_re, ← Complex.ofReal_intCast, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  exact re_star_dotProduct_gramMatrix_mulVec_le_of_adjoint_mul_eq_smul hT_real hGC hTC hv hCv_le ξ

end TauCeti.DualWeylModule
