/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Interval integrals of matrix-vector products

This file records general interval-integration identities for finite matrices over `ℝ` or `ℂ`.
-/

public section

noncomputable section

open MeasureTheory
open scoped Interval Matrix

namespace Matrix

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]

/-- A fixed matrix over `ℝ` or `ℂ` can be moved through an interval integral of vectors, for any
measure on `ℝ`. -/
theorem intervalIntegral_const_mulVec (M : Matrix κ ι 𝕜) {μ : Measure ℝ} {u : ℝ → ι → 𝕜}
    {a b : ℝ} (hu : IntervalIntegrable u μ a b) :
    (∫ x in a..b, M *ᵥ u x ∂μ) = M *ᵥ ∫ x in a..b, u x ∂μ := by
  simpa only [mulVecCLM_apply] using M.mulVecCLM.intervalIntegral_comp_comm hu

end Matrix
