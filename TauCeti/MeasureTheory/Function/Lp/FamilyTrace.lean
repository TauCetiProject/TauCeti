/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# The trace of a family of `Lᵖ` vector fields

A family `(gₗ)` of vector fields in `Lᵖ(μ; 𝕜^ι)`, indexed by `l ∈ ι`, is a matrix field with rows
`gₗ`. Its trace is the function `∑ₗ (gₗ)ₗ`. If `gₗ = ∇vₗ` are the gradients of the components of a
vector field `v`, the trace is the divergence of `v`.

The trace is a bounded operator into `Lᵖ(μ)`. Composed with the pairing of `Lᵖ` with the dual
exponent space (`ContinuousLinearMap.lpPairing`), it gives the divergence form `∫ (div v) q` of
mixed formulations as a bounded bilinear form in the gradients and `q`.

## Main declarations

* `MeasureTheory.Lp.familyTraceL`: the trace `(gₗ) ↦ ∑ₗ (gₗ)ₗ`, as a continuous linear map on the
  `ℓ^q` product of the spaces `Lᵖ(μ; 𝕜^ι)`.
* `MeasureTheory.Lp.coeFn_familyTraceL`: its values almost everywhere.
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α ι 𝕜 : Type*} [MeasurableSpace α] [Fintype ι] [RCLike 𝕜] {μ : Measure α}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The trace `∑ₗ (gₗ)ₗ` of a family of `Lᵖ` vector fields `gₗ`, as a continuous linear map. For the
gradients `gₗ` of the components of a vector field `v` it is the divergence of `v`. -/
def familyTraceL : PiLp q (fun _ : ι ↦ Lp (EuclideanSpace 𝕜 ι) p μ) →L[𝕜] Lp 𝕜 p μ :=
  ∑ l, ((EuclideanSpace.proj l : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).compLpL p μ).comp (PiLp.proj q _ l)

/-- The trace of a family of `Lᵖ` vector fields is `x ↦ ∑ₗ gₗ(x)ₗ` almost everywhere. -/
theorem coeFn_familyTraceL (g : PiLp q fun _ : ι ↦ Lp (EuclideanSpace 𝕜 ι) p μ) :
    familyTraceL g =ᵐ[μ] fun x ↦ ∑ l, g l x l := by
  have h : familyTraceL g =
      ∑ l, (EuclideanSpace.proj l : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).compLpL p μ (g l) := by
    simp [familyTraceL]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun l ↦
      (EuclideanSpace.proj l : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).compLpL p μ (g l),
    ae_all_iff.2 fun l ↦
      (EuclideanSpace.proj l : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).coeFn_compLpL (g l)] with x hx hl
  rw [h, hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ hl l

end MeasureTheory.Lp
