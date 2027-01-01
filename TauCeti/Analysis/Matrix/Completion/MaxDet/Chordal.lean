/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Completion.Basic
public import TauCeti.Combinatorics.SimpleGraph.Chordal.Elimination.Order
public import TauCeti.LinearAlgebra.Matrix.SparsityGraph
public import TauCeti.LinearAlgebra.Matrix.Triangular

import TauCeti.Analysis.Matrix.Completion.Chordal
import TauCeti.Analysis.Matrix.Completion.MaxDet.Basic
import TauCeti.LinearAlgebra.Matrix.Fill
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# The maximum-determinant completion on a chordal pattern

Let the natural order of `Fin n` be a perfect elimination ordering of the graph `G`. A finite graph
can be labelled in this way exactly when it is chordal. Every partially positive definite matrix
with pattern `G` then has a positive definite completion, hence a completion `F` of maximal
determinant. This file describes `F` by triangular factorizations.

* `F` is the only positive definite completion whose inverse is `Wᴴ * diagonal d * W` with `W`
  upper unitriangular and *supported on `G`*, that is, zero at every off-diagonal position that is
  not an edge of `G`. Elimination along a perfect elimination ordering creates no fill, so this is
  the vanishing of `F⁻¹` off the pattern.
* Write a completion as `B = U * diagonal d * Uᴴ` and `F = V * diagonal e * Vᴴ` with `U` and `V`
  upper unitriangular. Then `d i ≤ e i` for every `i`, with equality for all `i` only for `B = F`.
  Since `det B = ∏ i, d i`, the determinant of `F` is maximal because each of its pivots is.

For the second statement put `W = V⁻¹`, so that `W * F * Wᴴ = diagonal e` and
`F⁻¹ = Wᴴ * diagonal e⁻¹ * W`. The row `W i` is supported on `i` and its neighbours after `i`. These
form a clique, on which `B` and `F` agree, so `e i = (W * F * Wᴴ) i i = (W * B * Wᴴ) i i`. With
`T = W * U`, which is upper unitriangular, this is `∑ k, T i k * d k * star (T i k)`, whose term at
`k = i` is `d i`.

## Main results

* `SimpleGraph.IsPatternCompletion.le_of_eq_mul_diagonal_mul_conjTranspose` and
  `SimpleGraph.IsPatternCompletion.eq_iff_of_eq_mul_diagonal_mul_conjTranspose`: the pivots of a
  completion are at most those of the completion whose inverse vanishes off the pattern, with
  equality only for that completion, over any star-ordered field.
* `SimpleGraph.IsPerfectEliminationOrder.exists_posDef_completion_isGreatest_diagonal`: the
  maximum-determinant completion of a partially positive definite matrix by triangular
  factorizations.

## References

* M. Bakonyi and H. J. Woerdeman, *Matrix Completions, Moments, and Sums of Hermitian Squares*,
  Princeton University Press, 2011, Theorem 2.2.10 and Corollary 2.2.11, p. 82.
-/

public section

open Matrix
open scoped ComplexOrder

namespace SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- If `W` is upper triangular and supported on `G`, and the natural order is a perfect elimination
ordering, then the diagonal of `W * B * Wᴴ` only depends on the entries of `B` in the pattern. -/
private theorem IsPatternCompletion.mul_mul_conjTranspose_apply_self {R : Type*} [Semiring R]
    [StarRing R] {B F W : Matrix (Fin n) (Fin n) R}
    (hG : G.IsPerfectEliminationOrder (Equiv.refl (Fin n))) (h : G.IsPatternCompletion F B)
    (hW : W.IsUpperTriangular) (hWG : W.matrixGraph ≤ G) (i : Fin n) :
    (W * B * Wᴴ) i i = (W * F * Wᴴ) i i := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  -- a nonzero entry of the row `i` of `W` is at `i` or at a neighbour of `i` after `i`
  have hmem {k : Fin n} (hk : W i k ≠ 0) : k ∈ insert i {w | G.Adj i w ∧ i < w} := by
    obtain rfl | hik := eq_or_ne k i
    · exact Set.mem_insert k _
    · exact Set.mem_insert_of_mem i ⟨hWG (matrixGraph_adj.2 ⟨hik.symm, Or.inl hk⟩),
        (le_of_not_gt fun hlt ↦ hk (hW hlt)).lt_of_ne hik.symm⟩
  by_cases hk : W i k = 0
  · simp [hk]
  by_cases hl : W i l = 0
  · simp [hl]
  rw [h.apply_eq ((eq_or_ne k l).imp_right fun hkl ↦
    hG.isClique_insert i (hmem hk) (hmem hl) hkl)]

section StarOrderedField

variable {K : Type*} [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K]

/-- The pivots `e` of the completion `F = V * diagonal e * Vᴴ` whose inverse vanishes off the
pattern, in terms of a factorization `B = U * diagonal d * Uᴴ` of another completion: with
`T = V⁻¹ * U`, `e i` is the diagonal entry of `T * diagonal d * Tᴴ`. -/
private theorem IsPatternCompletion.diagonal_eq_sum {B F U V : Matrix (Fin n) (Fin n) K}
    {d e : Fin n → K} (h : G.IsPatternCompletion F B)
    (hG : G.IsPerfectEliminationOrder (Equiv.refl (Fin n))) (hF : F.PosDef)
    (hFG : F⁻¹.matrixGraph ≤ G) (hBU : B = U * diagonal d * Uᴴ) (hV : V.IsUpperUnitriangular)
    (hFV : F = V * diagonal e * Vᴴ) (i : Fin n) :
    e i = ∑ k, (V⁻¹ * U) i k * d k * star ((V⁻¹ * U) i k) := by
  -- `V⁻¹` is supported on `G`, as `F⁻¹ = (V⁻¹)ᴴ * (diagonal e)⁻¹ * V⁻¹`
  have hWG : (V⁻¹).matrixGraph ≤ G := by
    refine (hF.inv.matrixGraph_le_iff_of_eq_conjTranspose_mul_diagonal_mul (d := Ring.inverse e)
      hG hV.inv ?_).1 hFG
    rw [hFV, Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_nonsing_inv, inv_diagonal,
      Matrix.mul_assoc]
  have hWF : V⁻¹ * F * (V⁻¹)ᴴ = diagonal e := by
    have hVV : V⁻¹ * V = 1 := nonsing_inv_mul V hV.isUnit_det
    calc V⁻¹ * F * (V⁻¹)ᴴ = V⁻¹ * V * diagonal e * (V⁻¹ * V)ᴴ := by
          rw [hFV, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = diagonal e := by rw [hVV, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hWB : V⁻¹ * B * (V⁻¹)ᴴ = V⁻¹ * U * diagonal d * (V⁻¹ * U)ᴴ := by
    rw [hBU, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have := h.mul_mul_conjTranspose_apply_self hG hV.inv.isUpperTriangular hWG i
  rw [hWF, diagonal_apply_eq, hWB, Matrix.mul_apply] at this
  simpa only [mul_diagonal, conjTranspose_apply] using this.symm

/-- **The completion whose inverse vanishes off the pattern has the largest pivots.** Let the
natural order be a perfect elimination ordering of `G`, let `F` be positive definite with `F⁻¹`
vanishing off the edges of `G`, and let `B` be positive semidefinite and agree with `F` on the
pattern. If `B = U * diagonal d * Uᴴ` and `F = V * diagonal e * Vᴴ` with `U` and `V` upper
unitriangular, then `d ≤ e`. -/
theorem IsPatternCompletion.le_of_eq_mul_diagonal_mul_conjTranspose
    {B F U V : Matrix (Fin n) (Fin n) K} {d e : Fin n → K} (h : G.IsPatternCompletion F B)
    (hG : G.IsPerfectEliminationOrder (Equiv.refl (Fin n))) (hF : F.PosDef)
    (hFG : F⁻¹.matrixGraph ≤ G) (hB : B.PosSemidef)
    (hU : U.IsUpperUnitriangular) (hBU : B = U * diagonal d * Uᴴ)
    (hV : V.IsUpperUnitriangular) (hFV : F = V * diagonal e * Vᴴ) : d ≤ e := by
  have hd : 0 ≤ d := posSemidef_diagonal_iff.1 <|
    (IsUnit.posSemidef_star_right_conjugate_iff ((isUnit_iff_isUnit_det U).2 hU.isUnit_det)).1 <| by
      rwa [star_eq_conjTranspose, ← hBU]
  intro i
  -- `d i` is the term at `k = i` of the sum giving `e i`
  calc d i = (V⁻¹ * U) i i * d i * star ((V⁻¹ * U) i i) := by simp [(hV.inv.mul hU).apply_diag]
    _ ≤ ∑ k, (V⁻¹ * U) i k * d k * star ((V⁻¹ * U) i k) :=
      Finset.single_le_sum (f := fun k ↦ (V⁻¹ * U) i k * d k * star ((V⁻¹ * U) i k))
        (fun k _ ↦ star_right_conjugate_nonneg (hd k) _) (Finset.mem_univ i)
    _ = e i := (h.diagonal_eq_sum hG hF hFG hBU hV hFV i).symm

/-- **The equality case for the pivots of completions.** Let the natural order be a perfect
elimination ordering of `G`, let `F` be positive definite with `F⁻¹` vanishing off the edges of
`G`, and let `B` agree with `F` on the pattern. If `B = U * diagonal d * Uᴴ` and
`F = V * diagonal e * Vᴴ` with `U` and `V` upper unitriangular, then `d = e` exactly when
`B = F`. -/
theorem IsPatternCompletion.eq_iff_of_eq_mul_diagonal_mul_conjTranspose
    {B F U V : Matrix (Fin n) (Fin n) K} {d e : Fin n → K} (h : G.IsPatternCompletion F B)
    (hG : G.IsPerfectEliminationOrder (Equiv.refl (Fin n))) (hF : F.PosDef)
    (hFG : F⁻¹.matrixGraph ≤ G)
    (hU : U.IsUpperUnitriangular) (hBU : B = U * diagonal d * Uᴴ)
    (hV : V.IsUpperUnitriangular) (hFV : F = V * diagonal e * Vᴴ) : d = e ↔ B = F := by
  constructor
  · rintro rfl
    have hT := hV.inv.mul hU
    have hd := (hF.isUnit_and_pos_of_eq_LDL hFV).2
    -- the terms with `k ≠ i` of the sum giving `d i` vanish, so `V⁻¹ * U = 1`
    have hone : V⁻¹ * U = 1 := by
      ext i k
      obtain rfl | hik := eq_or_ne i k
      · rw [hT.apply_diag, one_apply_eq]
      have h0 := h.diagonal_eq_sum hG hF hFG hBU hV hFV i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hT.apply_diag, star_one, one_mul,
        mul_one, left_eq_add, Finset.sum_eq_zero_iff_of_nonneg
          fun k _ ↦ star_right_conjugate_nonneg (hd k).le _] at h0
      simpa [(hd k).ne', one_apply_ne hik] using
        h0 k (Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩)
    have hUV : U = V := by
      rw [← mul_nonsing_inv_cancel_left V U hV.isUnit_det, hone, Matrix.mul_one]
    rw [hBU, hFV, hUV]
  · rintro rfl
    exact (h.le_of_eq_mul_diagonal_mul_conjTranspose hG hF hFG hF.posSemidef hU hBU hV hFV).antisymm
      (h.le_of_eq_mul_diagonal_mul_conjTranspose hG hF hFG hF.posSemidef hV hFV hU hBU)

end StarOrderedField

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **The maximum-determinant completion on a chordal pattern.** Let the natural order be a perfect
elimination ordering of `G`. Every partially positive definite matrix `A` with pattern `G` has a
positive definite completion `F` with the following two properties.

* `F` is the only positive definite completion whose inverse is `Wᴴ * diagonal d * W` for an upper
  unitriangular `W` that vanishes off the edges of `G`.
* `F = V * diagonal e * Vᴴ` for an upper unitriangular `V`, and for every factorization
  `B = U * diagonal d * Uᴴ` of a positive semidefinite completion with `U` upper unitriangular,
  `d ≤ e`, with equality only for `B = F`.

`F` is also the completion of largest determinant. -/
theorem IsPerfectEliminationOrder.exists_posDef_completion_isGreatest_diagonal
    (hG : G.IsPerfectEliminationOrder (Equiv.refl (Fin n))) {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : G.IsPartiallyPosDef A) :
    ∃ F : Matrix (Fin n) (Fin n) 𝕜, F.PosDef ∧ G.IsPatternCompletion A F ∧
      (∀ B, B.PosDef → G.IsPatternCompletion A B → B ≠ F → RCLike.re B.det < RCLike.re F.det) ∧
      (∀ B, B.PosDef → G.IsPatternCompletion A B →
        ((∃ (W : Matrix (Fin n) (Fin n) 𝕜) (d : Fin n → 𝕜), W.IsUpperUnitriangular ∧
          W.matrixGraph ≤ G ∧ B⁻¹ = Wᴴ * diagonal d * W) ↔ B = F)) ∧
      ∃ (V : Matrix (Fin n) (Fin n) 𝕜) (e : Fin n → 𝕜), V.IsUpperUnitriangular ∧
        F = V * diagonal e * Vᴴ ∧
        ∀ (B U : Matrix (Fin n) (Fin n) 𝕜) (d : Fin n → 𝕜), B.PosSemidef →
          G.IsPatternCompletion A B → U.IsUpperUnitriangular → B = U * diagonal d * Uᴴ →
          d ≤ e ∧ (d = e ↔ B = F) := by
  obtain ⟨F, hF, hFA, hmax, hinv⟩ :=
    exists_posDef_completion_isGreatest_det (hG.isChordal.exists_posDef_completion hA)
  have hFG : F⁻¹.matrixGraph ≤ G := matrixGraph_le_iff.2 ((hinv F hF hFA).2 rfl)
  obtain ⟨V, e, hV, -, hFV⟩ :=
    hF.posSemidef.exists_isUpperUnitriangular_eq_mul_diagonal_mul_conjTranspose
  refine ⟨F, hF, hFA, hmax, fun B hB hBA ↦ ?_, V, e, hV, hFV, fun B U d hB hBA hU hBU ↦
    have hFB := hFA.symm.trans hBA
    ⟨hFB.le_of_eq_mul_diagonal_mul_conjTranspose hG hF hFG hB hU hBU hV hFV,
      hFB.eq_iff_of_eq_mul_diagonal_mul_conjTranspose hG hF hFG hU hBU hV hFV⟩⟩
  rw [← hinv B hB hBA, ← matrixGraph_le_iff]
  constructor
  · rintro ⟨W, d, hW, hWG, hBW⟩
    exact (hB.inv.matrixGraph_le_iff_of_eq_conjTranspose_mul_diagonal_mul hG hW hBW).2 hWG
  · intro hBG
    -- the `LDLᴴ` factorization of `B⁻¹`
    obtain ⟨L, d, hL, hL1, -, hLd⟩ := hB.inv.posSemidef.exists_LDL
    have hW : Lᴴ.IsUpperUnitriangular :=
      (isUpperUnitriangular_def _).2 ⟨hL.conjTranspose_of_toDual, fun i ↦ by simp [hL1]⟩
    have hBL : B⁻¹ = Lᴴᴴ * diagonal d * Lᴴ := by rw [conjTranspose_conjTranspose, hLd]
    exact ⟨Lᴴ, d, hW,
      (hB.inv.matrixGraph_le_iff_of_eq_conjTranspose_mul_diagonal_mul hG hW hBL).1 hBG, hBL⟩

end SimpleGraph
