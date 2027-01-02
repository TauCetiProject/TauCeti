/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.PDE.YangMills.StructureGroup.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# The Lie algebra of a structure group inside the matrices

Let `S` be a compact matrix structure group with Lie algebra `𝔤` (`S.NormedLieAlgebra`). This file
gives the inclusion of `𝔤` in the matrices as a continuous linear map, and a continuous linear
projection of the matrices onto `𝔤`. They carry `𝔤`-valued forms to matrix-valued ones and back:
the matrix-valued one-form underlying `A : E → E →L[ℝ] S.NormedLieAlgebra` is
`fun x => S.toMatrixCLM ∘L A x`. Through these two maps the adjoint action of `G` on `𝔤` extends to
an operator `Ad(Y)` for every matrix `Y`.

The matrices carry the topology of the Frobenius norm.

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.toMatrixCLM`: the inclusion.
* `TauCeti.CompactMatrixStructureGroup.ofMatrixCLM`: a projection onto the Lie algebra, with
  `TauCeti.CompactMatrixStructureGroup.ofMatrixCLM_coe` and
  `TauCeti.CompactMatrixStructureGroup.coe_ofMatrixCLM`.
* `TauCeti.CompactMatrixStructureGroup.AdMatrixCLM`: the operator `Ad(Y)` on `𝔤` for a matrix `Y`,
  equal to `S.Ad` on `G` (`TauCeti.CompactMatrixStructureGroup.AdMatrixCLM_coe`), with its norm
  bound `TauCeti.CompactMatrixStructureGroup.norm_AdMatrixCLM_le`.
* `TauCeti.CompactMatrixStructureGroup.contDiffOn_AdMatrixCLM`: the regularity of `Ad(P)` for a
  matrix-valued map `P`.
-/

public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ContDiff Matrix.Norms.Frobenius Ring

namespace TauCeti.CompactMatrixStructureGroup

-- The topology of the matrices is written out, since `Matrix n n ℂ` in the type of a continuous
-- linear map would elaborate with the product topology, which is equal to that of the norm but not
-- reducibly so.

variable {n : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)

/-- The inclusion of the Lie algebra in the matrices, as a continuous linear map for the topology of
the Frobenius norm. -/
def toMatrixCLM : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) S.NormedLieAlgebra _ _
    (Matrix n n ℂ) PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _ :=
  LinearMap.toContinuousLinearMap (S.group.matrixLieAlgebra.toSubmodule.subtype ∘ₗ
    S.lieEquivMatrixLieAlgebra.toLinearEquiv.toLinearMap)

/-- Evaluation of `toMatrixCLM`. -/
@[simp]
theorem toMatrixCLM_apply (X : S.NormedLieAlgebra) :
    S.toMatrixCLM X = (X : Matrix n n ℂ) := by simp [toMatrixCLM]

/-- The inclusion of the Lie algebra in the matrices has a continuous linear left inverse. -/
theorem hasLeftInverse_toMatrixCLM : S.toMatrixCLM.HasLeftInverse :=
  .of_injective_of_finiteDimensional fun X Y h =>
    NormedLieAlgebra.coe_injective S (by simpa using h)

/-- A continuous linear projection of the matrices onto the Lie algebra: a chosen left inverse of
`toMatrixCLM`. -/
def ofMatrixCLM : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix n n ℂ)
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ S.NormedLieAlgebra _ _ _ _ :=
  S.hasLeftInverse_toMatrixCLM.leftInverse

/-- The projection `ofMatrixCLM` fixes the elements of the Lie algebra. -/
@[simp]
theorem ofMatrixCLM_coe (X : S.NormedLieAlgebra) : S.ofMatrixCLM (X : Matrix n n ℂ) = X := by
  rw [← toMatrixCLM_apply]
  exact S.hasLeftInverse_toMatrixCLM.leftInverse_leftInverse X

/-- On matrices in the Lie algebra, the projection `ofMatrixCLM` is the identity. -/
theorem coe_ofMatrixCLM {M : Matrix n n ℂ} (hM : M ∈ S.group.matrixLieAlgebra) :
    (S.ofMatrixCLM M : Matrix n n ℂ) = M :=
  congrArg (fun X : S.NormedLieAlgebra => (X : Matrix n n ℂ)) (S.ofMatrixCLM_coe ⟨⟨M, hM⟩⟩)

/-! ### The adjoint action of a matrix -/

/-- **The adjoint action in terms of matrices.** The map `X ↦ Y X Y⁻¹` followed by the projection
`S.ofMatrixCLM` of the matrices onto `𝔤`. For `Y ∈ G` it is `Ad(Y)`
(`TauCeti.CompactMatrixStructureGroup.AdMatrixCLM_coe`). It is defined for all matrices `Y`, so that
`Ad(P)` can be differentiated for a matrix-valued map `P`. -/
def AdMatrixCLM (Y : Matrix n n ℂ) : S.NormedLieAlgebra →L[ℝ] S.NormedLieAlgebra :=
  S.ofMatrixCLM ∘L ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) Y Y⁻¹ʳ ∘L S.toMatrixCLM

/-- `S.AdMatrixCLM Y X` is the projection of the matrix `Y X Y⁻¹` onto `𝔤`. -/
theorem AdMatrixCLM_apply (Y : Matrix n n ℂ) (X : S.NormedLieAlgebra) :
    S.AdMatrixCLM Y X = S.ofMatrixCLM (Y * (X : Matrix n n ℂ) * Y⁻¹) := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  simp [AdMatrixCLM]

/-- On the structure group, `S.AdMatrixCLM` is the adjoint action `S.Ad`. -/
@[simp]
theorem AdMatrixCLM_coe (g : S.group) :
    S.AdMatrixCLM ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
      (S.Ad g).toContinuousLinearEquiv.toContinuousLinearMap := by
  have hAd (X : S.NormedLieAlgebra) : (S.Ad g X : Matrix n n ℂ) =
      ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * (X : Matrix n n ℂ) *
        ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)⁻¹ := by
    simp [Matrix.UnitaryGroup.coe_nonsing_inv]
  ext1 X
  rw [AdMatrixCLM_apply, ← hAd]
  exact S.ofMatrixCLM_coe (S.Ad g X)

/-- For `Y ∈ G`, the matrix underlying `S.AdMatrixCLM Y X` is `Y X Y⁻¹`. -/
theorem coe_AdMatrixCLM_apply {Y : Matrix n n ℂ}
    (hY : Y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) (X : S.NormedLieAlgebra) :
    (S.AdMatrixCLM Y X : Matrix n n ℂ) = Y * (X : Matrix n n ℂ) * Y⁻¹ := by
  obtain ⟨g, hg, rfl⟩ := hY
  rw [S.AdMatrixCLM_coe ⟨g, hg⟩]
  simp [Matrix.UnitaryGroup.coe_nonsing_inv]

/-- For `Y ∈ G`, the operator `S.AdMatrixCLM Y` has norm at most one. -/
theorem norm_AdMatrixCLM_le {Y : Matrix n n ℂ}
    (hY : Y ∈ ((↑) : Matrix.unitaryGroup n ℂ → Matrix n n ℂ) '' S.group) :
    ‖S.AdMatrixCLM Y‖ ≤ 1 := by
  obtain ⟨g, hg, rfl⟩ := hY
  rw [S.AdMatrixCLM_coe ⟨g, hg⟩]
  exact (S.Ad ⟨g, hg⟩).toLinearIsometry.norm_toContinuousLinearMap_le

/-- If `P` is `C^m` with invertible values on a set, then so is `x ↦ S.AdMatrixCLM (P x)`. -/
theorem contDiffOn_AdMatrixCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {P : E → Matrix n n ℂ} {s : Set E}
    (hP : ContDiffOn ℝ m P s) (hunit : ∀ y ∈ s, IsUnit (P y)) :
    ContDiffOn ℝ m (fun y ↦ S.AdMatrixCLM (P y)) s := by
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℝ (Matrix n n ℂ)
  refine contDiffOn_clm_apply.2 fun X ↦ ?_
  refine (S.ofMatrixCLM.contDiff.comp_contDiffOn
    ((hP.mul (contDiffOn_const (c := (X : Matrix n n ℂ)))).mul (hP.inverse hunit))).congr
      fun y _ ↦ ?_
  rw [AdMatrixCLM_apply, Matrix.nonsing_inv_eq_ringInverse]
  rfl

end TauCeti.CompactMatrixStructureGroup
