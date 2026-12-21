/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Geometric.Basic
public import TauCeti.LinearAlgebra.Matrix.PosDef.Sylvester
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.LinearAlgebra.Matrix.FinsuppBilinForm

/-!
# Gram matrix of the geometric representation

`CoxeterMatrix.geometricGram` records the values of the canonical form on simple roots.
Off-diagonal entries are nonpositive and decrease as the labels increase, counting
zero as infinity.
The coordinate expansion identifies positive definiteness of the form with positive
definiteness of the matrix for any index type. In finite rank, a nonzero vector with
nonpositive Gram quadratic form rules out positive definiteness by
`CoxeterMatrix.not_geometricForm_posDef_of_dotProduct_mulVec_nonpos`.
On `Fin n`, Sylvester's criterion reduces the test to the leading principal minors
of orders two through n.

For I, H₃ and H₄ we compute the determinants in unit-root normalization and
prove positive definiteness (Davis, *The Geometry and Topology of Coxeter Groups*,
Lemma C.2.1 and Table C.1). This includes the commuting pair at dihedral parameter zero.
-/

public noncomputable section

open Real Matrix

namespace CoxeterMatrix

variable {ι : Type*} (M : CoxeterMatrix ι)

/-- The Gram matrix of the unit simple roots. -/
def geometricGram : Matrix ι ι ℝ :=
  LinearMap.BilinForm.toMatrixAux (fun i ↦ Finsupp.single i 1) M.geometricForm

/-- The Gram entry is the negative cosine of the Coxeter angle.
The infinite label is encoded as zero, giving the entry `-1`. -/
@[simp] theorem geometricGram_apply (i j : ι) :
    M.geometricGram i j = -cos (π / M i j) := by
  simp [geometricGram]

/-- A lower bound on a label gives an upper bound on the Gram entry.
Zero encodes infinity for both the lower bound and the label. -/
theorem geometricGram_le_of_le {i j : ι} {m : ℕ}
    (h : M i j ≠ 0 → 0 < m ∧ m ≤ M i j) : M.geometricGram i j ≤ -cos (π / m) := by
  rw [geometricGram_apply, neg_le_neg_iff]
  by_cases hz : M i j = 0
  · simpa [hz] using cos_le_one (π / m)
  obtain ⟨hm, hle⟩ := h hz
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (div_le_self pi_pos.le (by exact_mod_cast hm)) (by gcongr)

/-- The Gram entry of distinct simple roots is nonpositive. -/
theorem geometricGram_nonpos {i j : ι} (hij : i ≠ j) : M.geometricGram i j ≤ 0 := by
  have h := M.off_diagonal i j hij
  simpa using M.geometricGram_le_of_le (i := i) (j := j) (m := 2) (by omega)

/-- The Gram matrix is real symmetric. -/
theorem isHermitian_geometricGram : M.geometricGram.IsHermitian := by
  ext i j
  simp [M.symmetric j i]

/-- The canonical form in simple-root coordinates. -/
theorem geometricForm_eq_sum (x y : ι →₀ ℝ) :
    M.geometricForm x y = x.sum fun i a ↦ y.sum fun j b ↦ a * M.geometricGram i j * b := by
  rw [← Matrix.finsuppBilinForm_apply, geometricGram,
    Matrix.finsuppBilinForm_toMatrixAux_single]

/-- Positive definiteness of the geometric form is equivalent to that of its Gram
matrix, with finitely supported test vectors even for infinitely many generators. -/
theorem geometricForm_posDef_iff_posDef_geometricGram :
    M.geometricForm.toQuadraticMap.PosDef ↔ M.geometricGram.PosDef := by
  simp only [Matrix.PosDef, M.isHermitian_geometricGram, true_and, star_trivial,
    QuadraticMap.PosDef, LinearMap.BilinMap.toQuadraticMap_apply, M.geometricForm_eq_sum]

/-- A nonzero vector with nonpositive Gram quadratic form witnesses failure of
positive definiteness of the geometric form. -/
theorem not_geometricForm_posDef_of_dotProduct_mulVec_nonpos [Fintype ι] (x : ι → ℝ)
    (hx : x ≠ 0) (hle : x ⬝ᵥ M.geometricGram *ᵥ x ≤ 0) :
    ¬ M.geometricForm.toQuadraticMap.PosDef := by
  rw [geometricForm_posDef_iff_posDef_geometricGram]
  intro hp
  exact hle.not_gt (by simpa only [star_trivial] using hp.dotProduct_mulVec_pos hx)

/-- The leading minor of order two is the squared sine of the first pair’s Coxeter angle.
It vanishes for an infinite order, encoded by zero. -/
theorem det_leadingBlock_two_geometricGram {n : ℕ} (N : CoxeterMatrix (Fin n)) (h : 2 ≤ n) :
    (N.geometricGram.leadingBlock 2 h).det =
      sin (π / N (Fin.castLE h 0) (Fin.castLE h 1)) ^ 2 := by
  rw [Real.sin_sq]
  simp [det_fin_two, N.symmetric (Fin.castLE h 1) (Fin.castLE h 0), sq]

/-- Sylvester's criterion for a Coxeter Gram matrix. Only leading blocks of
size at least two need testing, since the simple roots have unit length. -/
theorem posDef_geometricGram_iff {n : ℕ} (N : CoxeterMatrix (Fin n)) :
    N.geometricGram.PosDef ↔
      ∀ k ≥ 2, ∀ hk : k ≤ n, 0 < (N.geometricGram.leadingBlock k hk).det := by
  rw [posDef_iff_forall_det_leadingMinor_pos N.isHermitian_geometricGram]
  refine ⟨fun h k _ ↦ h k, fun h k hk ↦ ?_⟩
  rcases lt_or_ge k 2 with hlt | hge
  · interval_cases k <;> simp [leadingBlock_apply]
  · exact h k hge hk

/-- The dihedral Gram determinant is `sin (π / (m + 2)) ^ 2`, including the commuting pair. -/
theorem det_geometricGram_I (m : ℕ) :
    (CoxeterMatrix.I m).geometricGram.det = sin (π / (m + 2 : ℝ)) ^ 2 := by
  simpa using (CoxeterMatrix.I m).det_leadingBlock_two_geometricGram le_rfl

/-- The dihedral Gram matrix is positive definite for every Mathlib parameter. -/
theorem posDef_geometricGram_I (m : ℕ) : (CoxeterMatrix.I m).geometricGram.PosDef := by
  apply (CoxeterMatrix.I m).posDef_geometricGram_iff.mpr
  intro k h₂ hk
  interval_cases k
  rw [leadingBlock_self, det_geometricGram_I]
  exact pow_pos (TauCeti.sin_pi_div_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])) _

/-- The Gram determinant for H₃ in unit-root normalization is `(3 - √5) / 8`. -/
theorem det_geometricGram_H₃ : H₃.geometricGram.det = (3 - √5) / 8 := by
  norm_num [det_fin_three, H₃, cos_pi_div_three, cos_pi_div_five]
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- The Gram determinant for H₄ in unit-root normalization is `(7 - 3 * √5) / 32`. -/
theorem det_geometricGram_H₄ : H₄.geometricGram.det = (7 - 3 * √5) / 32 := by
  norm_num [det_fin_four, H₄, cos_pi_div_three, cos_pi_div_five]
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- The Gram matrix of H₃ is positive definite. -/
theorem posDef_geometricGram_H₃ : H₃.geometricGram.PosDef := by
  apply H₃.posDef_geometricGram_iff.mpr
  intro k h₂ hk
  interval_cases k
  · rw [det_leadingBlock_two_geometricGram]
    norm_num [H₃, Real.sq_sin_pi_div_three]
  · rw [leadingBlock_self, det_geometricGram_H₃]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- The Gram matrix of H₄ is positive definite. -/
theorem posDef_geometricGram_H₄ : H₄.geometricGram.PosDef := by
  apply H₄.posDef_geometricGram_iff.mpr
  intro k h₂ hk
  interval_cases k
  · rw [det_leadingBlock_two_geometricGram]
    norm_num [H₄, Real.sq_sin_pi_div_three]
  · norm_num [det_fin_three, leadingBlock_apply, H₄, cos_pi_div_three]
  · rw [leadingBlock_self, det_geometricGram_H₄]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

end CoxeterMatrix
