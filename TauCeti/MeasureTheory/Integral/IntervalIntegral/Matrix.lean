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

This file records general interval-integration identities for finite complex matrices.
-/

public section

noncomputable section

open MeasureTheory
open scoped Interval Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- A fixed complex matrix can be moved through an interval integral of vectors. -/
theorem intervalIntegral_const_mulVec (M : Matrix ι ι ℂ) {u : ℝ → ι → ℂ}
    {a b : ℝ} (hu : IntervalIntegrable u volume a b) :
    (∫ x in a..b, M *ᵥ u x) = M *ᵥ ∫ x in a..b, u x := by
  simpa only [mulVecCLM_apply] using M.mulVecCLM.intervalIntegral_comp_comm hu

end Matrix
