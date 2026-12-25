/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Topology

/-!
# Scalar matrices acting on vector-valued finite sums

A scalar matrix acts on families in any normed space by taking finite linear combinations of
their coordinates. `Matrix.toPiLpCLM` bundles this action on `PiLp` families, allowing different
input and output exponents. For finite index types these are the finite `ℓᵖ` sums. The coordinate
formula identifies the same algebraic operator across exponents and fibres, as needed when
interpolating matrix bounds.
-/

public noncomputable section

open scoped ENNReal

namespace Matrix

variable {𝕜 E ι κ : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι]

/-- A scalar matrix acts on vector-valued `PiLp` families by linear combinations of coordinates.
Only the input index type must be finite; the domain and codomain may have different exponents. -/
def toPiLpCLM (a : Matrix κ ι 𝕜) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p q : ℝ≥0∞) :
    (PiLp p fun _ : ι ↦ E) →L[𝕜] PiLp q fun _ : κ ↦ E :=
  (PiLp.continuousLinearEquiv q 𝕜 (fun _ : κ ↦ E)).symm.toContinuousLinearMap.comp
    (.pi fun j ↦ ∑ i, a j i • PiLp.proj p (fun _ : ι ↦ E) i)

/-- The coordinate formula for the vector-valued action of a scalar matrix. -/
@[simp]
theorem toPiLpCLM_apply (a : Matrix κ ι 𝕜) (p q : ℝ≥0∞)
    (x : PiLp p fun _ : ι ↦ E) (j : κ) :
    a.toPiLpCLM E p q x j = ∑ i, a j i • x i := by
  simp [toPiLpCLM]

end Matrix
