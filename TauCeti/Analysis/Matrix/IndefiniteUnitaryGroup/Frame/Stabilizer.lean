/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Blocks
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Rank.UnitKernel

/-!
# Negative lines in frame stabilizers

A frame representing a positive vector can be moved by an indefinite unitary matrix so that
its negative block loses rank. There is then room in the negative coordinate space for a
unit vector orthogonal both to the moved frame and to a prescribed family of test columns.
Rotating this line gives compact unitary transformations that fix the frame and the test columns.

This is the linear algebra used to test fixed Fock polynomials in a frame stabilizer. The
geometric argument follows `New.Exchange.exists_unitary_mulVec_eq_single`,
`New.Exchange.exists_unit_dotProduct_col_eq_zero` and
`New.Exchange.exists_mem_maxCompactU_eq_rotation` in
[lsernau/grh-lean, `New/Determinant/Exchange/NegativeIndices.lean`][negative-indices].

[negative-indices]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Exchange/NegativeIndices.lean
-/

public section

open LieAlgebra.Orthogonal
open TauCeti.Matrix (indefiniteUnitaryGroup)
open TauCeti.Matrix.indefiniteUnitaryGroup
open scoped Matrix ComplexOrder

namespace Matrix

/-- If the Gram matrix of a frame is not negative semidefinite, a change of coordinates by an
indefinite unitary matrix puts its stabilizer in a form that admits negative-line rotations.
Each test matrix with at most `card q - card b` columns can be fixed by all rotations of some
such line, using the same change of coordinates for all tests. -/
theorem exists_indefiniteUnitaryGroup_negative_line_stabilizer {𝕜 p q b a : Type*} [RCLike 𝕜]
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Fintype b] [Fintype a]
    (X : Matrix (p ⊕ q) b 𝕜) (hX : ¬ (-(Xᴴ * indefiniteDiagonal p q 𝕜 * X)).PosSemidef)
    (hcard : Fintype.card b + Fintype.card a ≤ Fintype.card q) :
    ∃ u : indefiniteUnitaryGroup p q 𝕜, ∀ Y : Matrix (p ⊕ q) a 𝕜,
      ∃ (r : q → 𝕜) (hr : r ⬝ᵥ star r = 1), ∀ z : unitary 𝕜,
        (negativeLineRotation (p := p) r hr z).val.val ∈ unitaryGroup (p ⊕ q) 𝕜 ∧
          (negativeLineRotation (p := p) r hr z).val.val.det = (z : 𝕜) ∧
          (negativeLineRotation (p := p) r hr z).val.val * (u.val.val * X) = u.val.val * X ∧
          (negativeLineRotation (p := p) r hr z).val.val * Y = Y := by
  let J := indefiniteDiagonal p q 𝕜
  have hJ : J.IsHermitian := isHermitian_indefiniteDiagonal
  obtain ⟨v, hv⟩ : ∃ v, 0 < star (X *ᵥ v) ⬝ᵥ J *ᵥ (X *ᵥ v) := by
    by_contra! h
    apply hX
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_conjTranspose_mul_mul X hJ).neg
      fun v ↦ ?_
    rw [neg_mulVec, dotProduct_neg, neg_nonneg, star_dotProduct_conjTranspose_mul_mul_mulVec]
    have he := RCLike.conj_eq_iff_im.mp (hJ.star_dotProduct_mulVec_comm (X *ᵥ v) (X *ᵥ v))
    exact RCLike.nonpos_iff.mpr ⟨le_of_not_gt (fun h' ↦ h v (RCLike.pos_iff.mpr ⟨h', he⟩)), he⟩
  have hp : Nonempty p := by
    by_contra! h
    have hJ' : J = -(1 : Matrix (p ⊕ q) (p ⊕ q) 𝕜) := indefiniteDiagonal_eq_neg_one_of_isEmpty
    rw [hJ', neg_mulVec, dotProduct_neg, one_mulVec] at hv
    exact (not_lt_of_ge (neg_nonpos.mpr (dotProduct_star_self_nonneg _))) hv
  obtain ⟨i⟩ := hp
  obtain ⟨u, c, _, hu⟩ := exists_indefiniteUnitaryGroup_mulVec_eq_single_of_pos (X *ᵥ v) i hv
  let A := (u.val : Matrix (p ⊕ q) (p ⊕ q) 𝕜) * X
  have hv₀ : v ≠ 0 := by
    intro h
    simp [h] at hv
  have hA : A.toRows₂ *ᵥ v = 0 := by
    have h : A *ᵥ v = Pi.single (Sum.inl i) c := by rwa [← mulVec_mulVec]
    rw [← fromRows_toRows A, fromRows_mulVec] at h
    exact funext fun j ↦ by simpa using congrFun h (Sum.inr j)
  refine ⟨u, fun Y ↦ ?_⟩
  obtain ⟨r, hrA, hrY, hr⟩ := A.toRows₂.exists_vecMul_eq_zero_and_eq_zero_of_mulVec_eq_zero
    Y.toRows₂ hcard hv₀ hA
  refine ⟨r, hr, fun z ↦ ⟨negativeLineRotation_mem_unitaryGroup r hr z,
    det_negativeLineRotation r hr z, ?_, ?_⟩⟩
  · exact A.negativeLineRotation_mul_eq_self_of_vecMul_toRows₂_eq_zero r hr z hrA
  · exact Y.negativeLineRotation_mul_eq_self_of_vecMul_toRows₂_eq_zero r hr z hrY

end Matrix
