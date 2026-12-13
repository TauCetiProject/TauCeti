/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.WithDensity

/-!
# Kernels with a density depending only on the source

If the density `fun x _ ↦ a x` of `Kernel.withDensity` depends only on the source point `x`, then
it rescales the law at `x` by `a x` (`ProbabilityTheory.Kernel.withDensity_apply_eq_smul`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A density that depends only on the source point `x` rescales the law of the kernel at `x` by
its value there. -/
theorem withDensity_apply_eq_smul (κ : Kernel α β) [IsSFiniteKernel κ] {a : α → ℝ≥0∞}
    (ha : Measurable a) (x : α) : κ.withDensity (fun x _ ↦ a x) x = a x • κ x := by
  rw [Kernel.withDensity_apply (f := fun x (_ : β) ↦ a x) _ (ha.comp measurable_fst),
    MeasureTheory.withDensity_const]

end ProbabilityTheory.Kernel
