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
import TauCeti.LinearAlgebra.Matrix.PosSemidef.AdjointBound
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
`C` is also the Hermitian Gram-adjoint, so
`Matrix.PosSemidef.re_star_dotProduct_mulVec_le_mul_of_mul_eq_smul_one` bounds the operator norm
squared of `T` by `‖C *ᵥ v‖²_G` for any unit vector `v`. Applied to an integral matrix `B` whose
action on the highest-weight covector gives `c • branchVector ℂ hγ hκ`, norm submultiplicativity
for the multiplication matrix yields `‖B *ᵥ ξ‖²_G ≤ c² · ‖ξ‖²_G`.

## Main results

* `TauCeti.DualWeylModule.exists_gramMatrix_mul_eq_transpose_mul_and_mul_eq_smul_one`: existence of
  the bilinear Gram-adjoint `C` and scalar `m` with `G_ν * C = Tᵀ * G_{μ₀}` and `T * C = m • 1`.
* `TauCeti.DualWeylModule.re_star_dotProduct_gramMatrix_mulVec_le_mul_of_branchVector`: for an
  integral `U(N)`-equivariant matrix `B` whose top row on `G_{μ₀} *ᵥ ev_1` expands to
  `c • branchVector ℂ hγ hκ`,
  `(star (B *ᵥ ξ) ⬝ᵥ G_{μ₀} *ᵥ (B *ᵥ ξ)).re ≤ c² * (star ξ ⬝ᵥ G_ν *ᵥ ξ).re`.

## References

* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5 and Theorem 8.1.1.

## Provenance

Adapted from `New.GL.exists_adjoint_mul_eq_smul_one` and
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
    let uT : unitaryGroup (Fin N) ℂ := Matrix.UnitaryGroup.transpose u
    have hGC_adj : gramMatrix ℂ (N + 1) ν * (schurMatrix ν (blockSucc U) * C) =
        gramMatrix ℂ (N + 1) ν * (U.det ^ d • (C * schurMatrix μ₀ U)) := calc
      gramMatrix ℂ (N + 1) ν * (schurMatrix ν (blockSucc U) * C)
        = (T * schurMatrix ν (blockSucc (uT : Matrix (Fin N) (Fin N) ℂ)))ᵀ *
            gramMatrix ℂ N μ₀ := by
          rw [← Matrix.mul_assoc, gramMatrix_mul_schurMatrix, transpose_blockSucc,
            Matrix.mul_assoc, hGC, ← Matrix.mul_assoc, transpose_mul]
          rfl
      _ = U.det ^ d • (Tᵀ * (gramMatrix ℂ N μ₀ * schurMatrix μ₀ U)) := by
          rw [hT uT, gramMatrix_mul_schurMatrix]
          simp only [uT, Matrix.UnitaryGroup.transpose_coe, det_transpose, transpose_smul,
            transpose_mul, Matrix.smul_mul, Matrix.mul_assoc, U]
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

/-- **Gram norm bound for an integral branching matrix.** Let `ν = γ + κ` (as sums of row lengths)
with `γ.colLen 0 ≤ N + 1`, `κ.colLen 0 ≤ N`, `μ₀.colLen 0 ≤ N`, and `ν.colLen 0 ≤ n`. If an
integral matrix `B : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℤ` is `U(N)`-equivariant
with determinant exponent `d` and sends `G_{μ₀} *ᵥ ev_1` on the left to the coordinates of
`c • branchVector ℂ hγ hκ`, then
`‖B *ᵥ ξ‖²_{G_{μ₀}} ≤ c² * ‖ξ‖²_{G_ν}` for every complex vector `ξ`. -/
theorem re_star_dotProduct_gramMatrix_mulVec_le_mul_of_branchVector {γ κ ν μ₀ : YoungDiagram}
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
  let v : BoundedSSYT N μ₀ → ℂ := evalVector μ₀ hμ₀ (1 : Matrix (Fin N) (Fin N) ℂ)
  have hv : (star v ⬝ᵥ gramMatrix ℂ N μ₀ *ᵥ v).re = 1 := by
    have h1 := star_evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self (R := ℂ) (hμ := hμ₀) 1
    rw [Matrix.permMatrix_one] at h1; rw [h1, Complex.one_re]
  let σ : Equiv.Perm (Fin (N + 1)) := finRotate (N + 1)
  have hγn := (YoungDiagram.colLen_le_of_rowLen_eq_add_left hγκ 0).trans hνn; have hκn :=
    (YoungDiagram.colLen_le_of_rowLen_eq_add_right hγκ 0).trans hνn
  have hP : (σ.permMatrix ℂ)ᵀ =
      (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ).submatrix σ.symm id := by
    ext i j; simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply,
      Equiv.eq_symm_apply, eq_comm]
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
    rw [Matrix.permMatrix_one] at h2
    simp only [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, h1, h2,
      mul_one, Complex.star_def, Complex.one_re, ← Complex.ofReal_intCast, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have hpos {k : ℕ} {μ : YoungDiagram} : (gramMatrix ℂ k μ).PosSemidef :=
    (posDef_gramMatrix (N := k) (μ := μ) fun x hx ↦ by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.zero_lt_real]
      exact sq_pos_of_pos (norm_pos_iff.mpr hx)).posSemidef
  exact hpos.re_star_dotProduct_mulVec_le_mul_of_mul_eq_smul_one hpos
    (hT_real ▸ hGC) hTC hv hCv_le ξ

end TauCeti.DualWeylModule
