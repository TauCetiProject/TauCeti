/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# `Lᵖ` membership of affine images of a scalar function

For a finite measure and every exponent `p`, a nonconstant affine image `x ↦ f x • c + b` of a
scalar function `f` is in `Lᵖ` exactly when `f` is (`MeasureTheory.memLp_smul_const_add_iff`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞}
  {𝕜 : Type*} [NormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **`Lᵖ` membership of an affine image.** For a finite measure, a scalar function `f` and vectors
`c ≠ 0` and `b`, the function `x ↦ f x • c + b` is in `Lᵖ` exactly when `f` is. -/
theorem memLp_smul_const_add_iff {f : α → 𝕜} {c : E} (hc : c ≠ 0) (b : E) :
    MemLp (fun x ↦ f x • c + b) p μ ↔ MemLp f p μ :=
  (memLp_add_iff_memLp_left' (memLp_const b)).trans (memLp_smul_const_iff hc)

end MeasureTheory
