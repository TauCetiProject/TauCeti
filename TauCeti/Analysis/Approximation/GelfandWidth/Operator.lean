/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.GelfandWidth
public import TauCeti.Analysis.Normed.Operator.SNumbers.Gelfand
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.NumericalAnalysis.InformationComplexity.Basic

/-!
# Gelfand widths of images of unit balls

For a continuous linear equivalence the width of the image of the closed unit ball equals
the corresponding Gelfand number. This lets one study the same coordinate ball in different
ambient norms by studying the identity operator between the two spaces. Both indices start
at zero, as in Foucart and Rauhut, *A Mathematical Introduction to Compressive Sensing*,
Definition 10.1, and the Gelfand number API of `ContinuousLinearMap`.
-/

public section

open Metric TauCeti
open scoped ENNReal

/-- The Gelfand widths of a linearly transported unit ball are the Gelfand numbers of the
transport operator. The subspaces used for the widths need not be closed. -/
theorem ContinuousLinearEquiv.gelfandWidth_image_closedBall {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (m : ℕ) :
    gelfandWidth (e '' closedBall 0 1) m = e.toContinuousLinearMap.gelfandNumber m := by
  have hnorm (M : Submodule ℝ E) :
      (‖e.toContinuousLinearMap ∘L M.subtypeL‖₊ : ℝ≥0∞) =
        ⨆ x ∈ closedBall (0 : M) 1, ‖e x‖ₑ := by
    rw [← ContinuousLinearMap.initialError_closedBall, initialError_def]
    simp
  apply le_antisymm
  · have : Nonempty {M : Submodule ℝ E // IsClosed (M : Set E) ∧ Module.rank ℝ (E ⧸ M) ≤ m} :=
      ⟨⟨⊤, by simp, by simp⟩⟩
    rw [ContinuousLinearMap.gelfandNumber_def, ENNReal.coe_iInf]
    refine le_iInf fun M ↦ ?_
    rw [hnorm]
    refine (gelfandWidth_le (Submodule.rank_quotient_comap_le_of_le M.property.2
      e.symm.toLinearEquiv.toLinearMap)).trans (iSup₂_le ?_)
    rintro _ ⟨⟨x, hx, rfl⟩, hM⟩
    have hxM : x ∈ M.val := by simpa [Submodule.mem_comap] using hM
    exact le_iSup₂_of_le (⟨x, hxM⟩ : M.val) (by simpa using hx) le_rfl
  · refine le_gelfandWidth_iff.mpr fun L hL ↦ ?_
    refine (ENNReal.coe_le_coe.mpr (e.toContinuousLinearMap.gelfandNumber_le
      (Submodule.rank_quotient_comap_le_of_le hL e.toLinearEquiv.toLinearMap))).trans ?_
    rw [hnorm]
    exact iSup₂_le fun x hx ↦ le_iSup₂_of_le (e x) ⟨⟨x, by simpa using hx, rfl⟩, x.property⟩ le_rfl
