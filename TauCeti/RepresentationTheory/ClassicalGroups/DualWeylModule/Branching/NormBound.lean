/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.BlockSucc
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Branching.Vector
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.PosSemidef.AdjointBound
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.HighestCoefficient
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication.Gram
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible

/-!
# Gram operator norm bound for equivariant branching matrices

For branching from `GL_{N+1}` to `GL_N × GL_1`, an equivariant complex matrix
`T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ` intertwining `schurMatrix ν (blockSucc u)`
with `(det u)^d • schurMatrix μ₀ u` on `U(N)` (for any `d : ℤ`) has a Hermitian Gram-adjoint `C`
satisfying `G_ν * C = Tᴴ * G_{μ₀}` and `T * C = m • 1` (by Schur's lemma). Consequently,
`Matrix.PosSemidef.re_star_dotProduct_mulVec_le_mul_of_mul_eq_smul_one` bounds the operator norm
squared of `T` by `max 0 m.re`, which equals `‖C *ᵥ v‖²_{G_ν}` for any `G_{μ₀}`-unit vector `v`.
Applied to a complex matrix `T` whose action on the highest-weight covector gives
`c • branchVector ℂ hγ hκ`, conjugating the polynomial identity and applying norm
submultiplicativity for the multiplication matrix yields `‖T *ᵥ ξ‖²_{G_{μ₀}} ≤ ‖c‖² · ‖ξ‖²_{G_ν}`.

## Main results

* `TauCeti.DualWeylModule.schurMatrix_mul_of_gramMatrix_mul_eq_conjTranspose_mul`: a Gram-adjoint
  `C` of an intertwiner `T` intertwines the corresponding Schur matrices with conjugate scalar.
* `TauCeti.DualWeylModule.exists_gramMatrix_mul_eq_conjTranspose_mul_and_mul_eq_smul_one`: existence
  of the Hermitian Gram-adjoint `C` and scalar `m` with `G_ν * C = Tᴴ * G_{μ₀}` and `T * C = m • 1`.
* `TauCeti.DualWeylModule.branchVector_eq_gramPoly_mul_gramPoly`: factorization of `branchVector`
  into the product of two evaluation `gramPoly` polynomials.
* `TauCeti.DualWeylModule.re_star_dotProduct_gramMatrix_mulVec_le_mul_of_branchVector`: for a
  `U(N)`-equivariant complex matrix `T` whose top row on `G_{μ₀} *ᵥ ev_1` expands to
  `c • branchVector ℂ hγ hκ`,
  `(star (T *ᵥ ξ) ⬝ᵥ G_{μ₀} *ᵥ (T *ᵥ ξ)).re ≤ ‖c‖² * (star ξ ⬝ᵥ G_ν *ᵥ ξ).re`.

## References

* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5 and Theorem 8.1.1.

## Provenance

Adapted from `New.GL.exists_adjoint_mul_eq_smul_one` and
`New.GL.weylNormSq_mulVec_le_of_equivariant` in `src/Lib/GLn/Branching/NormBound.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC) at
revision `72fead1`, formulated in the single-place semistandard-tableau model
`TauCeti.DualWeylModule`, requiring equivariance only on `unitaryGroup (Fin N) ℂ`, and generalized
to arbitrary complex intertwiners and signed determinant twists `d : ℤ`.
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace TauCeti.DualWeylModule

variable {N n : ℕ}

/-- **Intertwining of a Gram-adjoint matrix.** Over any characteristic-zero star field `R`, if
`G_ν * C = Tᴴ * G_{μ₀}` and `T * S_ν(Aᴴ) = a • (S_{μ₀}(Bᴴ) * T)`, then the Gram-adjoint `C`
intertwines `S_ν(A)` and `S_{μ₀}(B)` with conjugate scalar `star a`. -/
theorem schurMatrix_mul_of_gramMatrix_mul_eq_conjTranspose_mul {R : Type*} [Field R] [CharZero R]
    [StarRing R] {N₁ N₂ : ℕ} {μ₀ ν : YoungDiagram}
    {T : Matrix (BoundedSSYT N₂ μ₀) (BoundedSSYT N₁ ν) R}
    {C : Matrix (BoundedSSYT N₁ ν) (BoundedSSYT N₂ μ₀) R}
    {A : Matrix (Fin N₁) (Fin N₁) R} {B : Matrix (Fin N₂) (Fin N₂) R} {a : R}
    (hGC : gramMatrix R N₁ ν * C = Tᴴ * gramMatrix R N₂ μ₀)
    (hT : T * schurMatrix ν Aᴴ = a • (schurMatrix μ₀ Bᴴ * T)) :
    schurMatrix ν A * C = star a • (C * schurMatrix μ₀ B) := by
  classical
  have hG_det : IsUnit (gramMatrix R N₁ ν).det :=
    isUnit_iff_ne_zero.mpr (det_gramMatrix_ne_zero (R := R) N₁ ν)
  have hGC_adj : gramMatrix R N₁ ν * (schurMatrix ν A * C) =
      gramMatrix R N₁ ν * (star a • (C * schurMatrix μ₀ B)) := calc
    gramMatrix R N₁ ν * (schurMatrix ν A * C)
      = (T * schurMatrix ν Aᴴ)ᴴ * gramMatrix R N₂ μ₀ := by
        rw [← Matrix.mul_assoc, ← conjTranspose_conjTranspose A,
          ← conjTranspose_schurMatrix_mul_gramMatrix (R := R) (μ := ν) Aᴴ, Matrix.mul_assoc, hGC]
        simp [conjTranspose_mul, Matrix.mul_assoc]
    _ = star a • (Tᴴ * (gramMatrix R N₂ μ₀ * schurMatrix μ₀ B)) := by
        rw [hT]
        simp only [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_assoc,
          conjTranspose_schurMatrix_mul_gramMatrix (R := R) (μ := μ₀) Bᴴ,
          conjTranspose_conjTranspose]
    _ = gramMatrix R N₁ ν * (star a • (C * schurMatrix μ₀ B)) := by
        rw [← Matrix.mul_assoc, ← hGC, Matrix.mul_smul, Matrix.mul_assoc]
  exact Matrix.mul_right_injective_of_inv (gramMatrix R N₁ ν)⁻¹ (gramMatrix R N₁ ν)
    (Matrix.nonsing_inv_mul _ hG_det) hGC_adj

/-- **Hermitian Gram-adjoint and Schur scalar for a `U(N)`-equivariant branching matrix.** If
`T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ` satisfies
`T * schurMatrix ν (blockSucc u) = (det u)^d • (schurMatrix μ₀ u * T)` for all `u ∈ U(N)` and some
`d : ℤ`, then there exist `C` and `m : ℂ` with `G_ν * C = Tᴴ * G_{μ₀}` and `T * C = m • 1`. -/
theorem exists_gramMatrix_mul_eq_conjTranspose_mul_and_mul_eq_smul_one {μ₀ ν : YoungDiagram}
    [DecidableEq (BoundedSSYT N μ₀)] {d : ℤ}
    {T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ}
    (hT : ∀ u : unitaryGroup (Fin N) ℂ,
      T * schurMatrix ν (blockSucc (u : Matrix (Fin N) (Fin N) ℂ)) =
        (u : Matrix (Fin N) (Fin N) ℂ).det ^ d •
          (schurMatrix μ₀ (u : Matrix (Fin N) (Fin N) ℂ) * T)) :
    ∃ (C : Matrix (BoundedSSYT (N + 1) ν) (BoundedSSYT N μ₀) ℂ) (m : ℂ),
      gramMatrix ℂ (N + 1) ν * C = Tᴴ * gramMatrix ℂ N μ₀ ∧ T * C = m • 1 := by
  classical
  have hG_det : IsUnit (gramMatrix ℂ (N + 1) ν).det :=
    isUnit_iff_ne_zero.mpr (det_gramMatrix_ne_zero (R := ℂ) (N + 1) ν)
  let C := (gramMatrix ℂ (N + 1) ν)⁻¹ * (Tᴴ * gramMatrix ℂ N μ₀)
  have hGC : gramMatrix ℂ (N + 1) ν * C = Tᴴ * gramMatrix ℂ N μ₀ :=
    mul_nonsing_inv_cancel_left _ _ hG_det
  have hcomm (u : unitaryGroup (Fin N) ℂ) :
      T * C * schurMatrix μ₀ (u : Matrix (Fin N) (Fin N) ℂ) =
        schurMatrix μ₀ (u : Matrix (Fin N) (Fin N) ℂ) * (T * C) := by
    let U : Matrix (Fin N) (Fin N) ℂ := u
    have hTuI : T * schurMatrix ν (blockSucc U)ᴴ =
        Uᴴ.det ^ d • (schurMatrix μ₀ Uᴴ * T) := by
      simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_blockSucc] using hT u⁻¹
    have hadj : schurMatrix ν (blockSucc U) * C = U.det ^ d • (C * schurMatrix μ₀ U) := by
      simpa [det_conjTranspose, ← starRingEnd_apply, map_zpow₀] using
        schurMatrix_mul_of_gramMatrix_mul_eq_conjTranspose_mul hGC hTuI
    have hdet_ne : U.det ^ d ≠ 0 :=
      zpow_ne_zero d (isUnit_iff_ne_zero.mp (Matrix.UnitaryGroup.det_isUnit u))
    exact smul_right_injective _ hdet_ne <| calc
      U.det ^ d • (T * C * schurMatrix μ₀ U)
        = T * (U.det ^ d • (C * schurMatrix μ₀ U)) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = T * schurMatrix ν (blockSucc U) * C := by rw [← hadj, Matrix.mul_assoc]
      _ = U.det ^ d • (schurMatrix μ₀ U * (T * C)) := by
          rw [hT u, Matrix.smul_mul, Matrix.mul_assoc]
  obtain ⟨m, hm⟩ := exists_eq_smul_one_of_commute_schurMatrix hcomm
  exact ⟨C, m, hGC, hm⟩

/-- **Factorization of `branchVector` into two evaluation Gram polynomials.** Over any commutative
ring `R`, `branchVector R hγ hκ hγn hκn` equals the product of `gramPoly` at the `finRotate`
permutation evaluation vector for `γ` and `gramPoly` at the identity evaluation vector for `κ`. -/
theorem branchVector_eq_gramPoly_mul_gramPoly {R : Type*} [CommRing R] {γ κ : YoungDiagram}
    (hγ : γ.colLen 0 ≤ N + 1) (hκ : κ.colLen 0 ≤ N) (hγn : γ.colLen 0 ≤ n) (hκn : κ.colLen 0 ≤ n) :
    branchVector R hγ hκ hγn hκn =
      gramPoly R (N + 1) γ hγn (evalVector γ hγ (Equiv.Perm.permMatrix R (finRotate (N + 1)))) *
        gramPoly R (N + 1) κ hκn (evalVector κ (hκ.trans (Nat.le_succ N)) 1) := by
  classical
  have hP : (Equiv.Perm.permMatrix R (finRotate (N + 1)))ᵀ =
      (1 : Matrix _ _ R).submatrix (finRotate (N + 1)).symm id := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrixHom_apply,
      ← Matrix.mul_one (Matrix.permMatrixHom (R := R) (finRotate (N + 1))),
      Matrix.permMatrixHom_mul]
  rw [branchVector_def, gramPoly_evalVector hγ, hP,
    evalVector_one_eq_single_highestWeight, gramPoly_single_highestWeight]

/-- **Gram norm bound for a complex equivariant branching matrix.** Let `ν = γ + κ` (as sums of row
lengths) with `γ.colLen 0 ≤ N + 1`, `κ.colLen 0 ≤ N`, `μ₀.colLen 0 ≤ N`, and `ν.colLen 0 ≤ n`. If a
complex matrix `T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ` is `U(N)`-equivariant with
determinant exponent `d : ℤ` and sends `G_{μ₀} *ᵥ ev_1` on the left to the coordinates of
`c • branchVector ℂ hγ hκ`, then `‖T *ᵥ ξ‖²_{G_{μ₀}} ≤ ‖c‖² * ‖ξ‖²_{G_ν}` for every complex
vector `ξ`. -/
theorem re_star_dotProduct_gramMatrix_mulVec_le_mul_of_branchVector {γ κ ν μ₀ : YoungDiagram}
    (hγκ : ∀ i, ν.rowLen i = γ.rowLen i + κ.rowLen i) (hγ : γ.colLen 0 ≤ N + 1)
    (hκ : κ.colLen 0 ≤ N) (hμ₀ : μ₀.colLen 0 ≤ N) (hνn : ν.colLen 0 ≤ n) {d : ℤ} {c : ℂ}
    {T : Matrix (BoundedSSYT N μ₀) (BoundedSSYT (N + 1) ν) ℂ}
    (hT_top : ∑ U, ((gramMatrix ℂ N μ₀ *ᵥ evalVector μ₀ hμ₀ (1 : Matrix (Fin N) (Fin N) ℂ)) ᵥ*
        T) U • bideterminant ℂ ν hνn (ssytFilling U) =
      c • branchVector ℂ hγ hκ
        ((YoungDiagram.colLen_le_of_rowLen_eq_add_left hγκ 0).trans hνn)
        ((YoungDiagram.colLen_le_of_rowLen_eq_add_right hγκ 0).trans hνn))
    (hT_eq : ∀ u : unitaryGroup (Fin N) ℂ,
      T * schurMatrix ν (blockSucc (u : Matrix (Fin N) (Fin N) ℂ)) =
        (u : Matrix (Fin N) (Fin N) ℂ).det ^ d •
          (schurMatrix μ₀ (u : Matrix (Fin N) (Fin N) ℂ) * T))
    (ξ : BoundedSSYT (N + 1) ν → ℂ) :
    (star (T *ᵥ ξ) ⬝ᵥ gramMatrix ℂ N μ₀ *ᵥ (T *ᵥ ξ)).re ≤
      ‖c‖ ^ 2 * (star ξ ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ ξ).re := by
  classical
  obtain ⟨C, m, hGC, hTC⟩ := exists_gramMatrix_mul_eq_conjTranspose_mul_and_mul_eq_smul_one hT_eq
  let v : BoundedSSYT N μ₀ → ℂ := evalVector μ₀ hμ₀ (1 : Matrix (Fin N) (Fin N) ℂ)
  have hv : star v ⬝ᵥ gramMatrix ℂ N μ₀ *ᵥ v = 1 := by
    simpa only [Matrix.permMatrix_one] using
      star_evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self (R := ℂ) (hμ := hμ₀) 1
  let σ : Equiv.Perm (Fin (N + 1)) := finRotate (N + 1)
  have hγn := (YoungDiagram.colLen_le_of_rowLen_eq_add_left hγκ 0).trans hνn
  have hκn := (YoungDiagram.colLen_le_of_rowLen_eq_add_right hγκ 0).trans hνn
  have hCv_conj : gramMatrix ℂ (N + 1) ν *ᵥ (C *ᵥ v) = star ((gramMatrix ℂ N μ₀ *ᵥ v) ᵥ* T) := by
    have hGv : star (gramMatrix ℂ N μ₀ *ᵥ v) = gramMatrix ℂ N μ₀ *ᵥ v := by
      ext U; simp [v, evalVector_one_eq_single_highestWeight, col_gramMatrix_highestWeight,
        Pi.single_apply]
    rw [mulVec_mulVec, hGC, ← mulVec_mulVec]; conv_lhs => rw [← hGv]; rw [← star_vecMul]
  have hmap : ∑ U, star (((gramMatrix ℂ N μ₀ *ᵥ v) ᵥ* T) U) •
        bideterminant ℂ ν hνn (ssytFilling U) = star c • branchVector ℂ hγ hκ hγn hκn := by
    simpa only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
      map_bideterminant, map_branchVector, starRingEnd_apply] using
      congrArg (MvPolynomial.map (starRingEnd ℂ)) hT_top
  have hpoly : gramPoly ℂ (N + 1) ν hνn (C *ᵥ v) =
      gramPoly ℂ (N + 1) γ hγn (star c • evalVector γ hγ (σ.permMatrix ℂ)) *
        gramPoly ℂ (N + 1) κ hκn (evalVector κ (hκ.trans (Nat.le_succ N)) 1) := calc
    gramPoly ℂ (N + 1) ν hνn (C *ᵥ v)
      = ∑ U, star (((gramMatrix ℂ N μ₀ *ᵥ v) ᵥ* T) U) • bideterminant ℂ ν hνn (ssytFilling U) := by
        rw [gramPoly_apply, hCv_conj]; simp only [Pi.star_apply]
    _ = star c • branchVector ℂ hγ hκ hγn hκn := hmap
    _ = _ := by rw [branchVector_eq_gramPoly_mul_gramPoly, map_smul, smul_mul_assoc]
  have hCv_le : (star (C *ᵥ v) ⬝ᵥ gramMatrix ℂ (N + 1) ν *ᵥ (C *ᵥ v)).re ≤ ‖c‖ ^ 2 := by
    refine (re_star_dotProduct_gramMatrix_mulVec_le_mul_of_sum_bideterminant_eq hγκ hνn
      (star c • evalVector γ hγ (σ.permMatrix ℂ)) (evalVector κ (hκ.trans (Nat.le_succ N)) 1)
      (C *ᵥ v) (by simpa only [gramPoly_apply] using hpoly)).trans_eq ?_
    have h1 := star_evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self (R := ℂ) (hμ := hγ) σ
    have h2 : star (evalVector κ (hκ.trans (Nat.le_succ N)) 1) ⬝ᵥ
        gramMatrix ℂ (N + 1) κ *ᵥ evalVector κ (hκ.trans (Nat.le_succ N)) 1 = 1 := by
      simpa only [Matrix.permMatrix_one] using
        star_evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self (R := ℂ)
          (hμ := hκ.trans (Nat.le_succ N)) 1
    simp only [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, h1, h2,
      mul_one, Complex.one_re, Complex.star_def, Complex.conj_conj, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hm_eq := (posSemidef_gramMatrix.isHermitian.star_dotProduct_mulVec_eq_mul_of_mul_eq_smul_one
    posSemidef_gramMatrix.isHermitian hGC hTC v).trans (by rw [hv, mul_one])
  exact posSemidef_gramMatrix.re_star_dotProduct_mulVec_le_mul_of_mul_eq_smul_one
    hGC hTC (max_le (sq_nonneg _) (hm_eq ▸ hCv_le)) ξ

end TauCeti.DualWeylModule
