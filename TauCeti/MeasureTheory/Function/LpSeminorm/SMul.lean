/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# `Lᵖ` membership of a scalar function times a fixed vector

For a scalar function `f` and a nonzero vector `c`, the function `x ↦ f x • c` lies in `Lᵖ(μ)`
exactly when `f` does (`MeasureTheory.memLp_smul_const_iff`). This is the `Lᵖ` analogue of
Mathlib's `MeasureTheory.integrable_smul_const`. It shows, for instance, that a path equal to
`f • c` with `f` outside `Lᵖ` can only be in `Lᵖ` when `c = 0`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **A scalar function times a nonzero vector is in `Lᵖ` exactly when the function is.** This is
the `Lᵖ` analogue of `MeasureTheory.integrable_smul_const`. -/
theorem memLp_smul_const_iff {f : α → 𝕜} {c : E} (hc : c ≠ 0) :
    MemLp (fun x ↦ f x • c) p μ ↔ MemLp f p μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hf := (aestronglyMeasurable_smul_const_iff (f := f) hc).1 h.aestronglyMeasurable
    have hnorm := h.norm.mul_const ‖c‖⁻¹
    simp only [norm_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), mul_one] at hnorm
    exact (memLp_norm_iff hf).1 hnorm
  · refine h.of_le_mul (c := ‖c‖) (h.aestronglyMeasurable.smul_const c) (.of_forall fun x ↦ ?_)
    rw [norm_smul, mul_comm]

end MeasureTheory
