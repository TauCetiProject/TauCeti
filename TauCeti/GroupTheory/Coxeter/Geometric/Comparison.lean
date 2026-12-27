/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Geometric.Gram
import TauCeti.LinearAlgebra.Matrix.ZMatrix

/-!
# Comparison of Coxeter forms

Positive definiteness passes to subdiagrams with smaller labels, with zero counted as
infinity (Davis, *The Geometry and Topology of Coxeter Groups*, Lemma C.3.1, weak form).
The equal-label case `CoxeterMatrix.geometricForm_posDef_of_eq` covers restrictions
and relabellings without a separate injectivity assumption.
The comparison uses `Matrix.abs_dotProduct_mulVec_abs_le` on finite principal submatrices.
-/

public section

open Matrix

namespace CoxeterMatrix

variable {ι κ : Type*} (M : CoxeterMatrix ι)

/-- **Comparison of Coxeter forms.** If the labels of `M` are bounded above by the
corresponding labels of `N`, positive definiteness descends from `N` to `M`.
The bounds already imply that the vertex map is injective. -/
theorem geometricForm_posDef_of_le {N : CoxeterMatrix κ} {f : ι → κ}
    (hle : ∀ i j, N (f i) (f j) ≠ 0 → 0 < M i j ∧ M i j ≤ N (f i) (f j))
    (hp : N.geometricForm.toQuadraticMap.PosDef) : M.geometricForm.toQuadraticMap.PosDef := by
  have hf : Function.Injective f := by
    intro i j he
    by_contra hij
    have h := hle i j
    rw [he, N.diagonal] at h
    exact M.off_diagonal i j hij (by omega)
  rw [geometricForm_posDef_iff_posDef_geometricGram] at hp ⊢
  refine posDef_iff_submatrix_finset.mpr fun s ↦ ?_
  refine PosDef.of_dotProduct_mulVec_pos (M.isHermitian_geometricGram.submatrix _) ?_
  intro x hx
  let y (i : s) := |x i|
  have hy : y ≠ 0 := fun he ↦ hx (funext fun i ↦ abs_eq_zero.mp (congrFun he i))
  have hy₀ : 0 ≤ y := fun i ↦ abs_nonneg (x i)
  have hinj : Function.Injective (fun i : s ↦ f i) := hf.comp Subtype.val_injective
  have hpos := (hp.submatrix hinj).dotProduct_mulVec_pos hy
  rw [star_trivial] at hpos ⊢
  refine hpos.trans_le (le_trans ?_ (abs_dotProduct_mulVec_abs_le
    (fun i j hij ↦ M.geometricGram_nonpos (Subtype.val_injective.ne hij)) x))
  refine dotProduct_le_dotProduct_of_nonneg_left (fun i ↦
    dotProduct_le_dotProduct_of_nonneg_right (fun j ↦ ?_) hy₀) hy₀
  simp only [submatrix_apply, M.geometricGram_apply]
  exact N.geometricGram_le_of_le (hle i j)

/-- Positive definiteness pulls back along any map preserving the Coxeter entries.
Such a map is automatically injective since only diagonal entries are one. -/
theorem geometricForm_posDef_of_eq {N : CoxeterMatrix κ} {f : ι → κ}
    (he : ∀ i j, M i j = N (f i) (f j)) (hp : N.geometricForm.toQuadraticMap.PosDef) :
    M.geometricForm.toQuadraticMap.PosDef :=
  M.geometricForm_posDef_of_le (f := f) (fun i j h ↦ by rw [he]; omega) hp

end CoxeterMatrix
