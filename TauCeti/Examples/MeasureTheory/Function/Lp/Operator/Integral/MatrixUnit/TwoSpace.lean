/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace

/-!
# The trace formula between two different spaces

The trace formula `Tr (T_{K₁} T_{K₂}) = ∫ K₁ (x, y) K₂ (y, x)`
(`TauCeti.trace_integralOperatorL2_comp`) pairs a kernel on `Ω × Ω'` with a kernel on `Ω' × Ω`
for two different measure spaces. These Checks take `Ω = {1}` and `Ω' = {2}` (as subtypes of `ℕ`)
with counting measure, `A = E₁₂ : L²({2}) → L²({1})` the integral operator of the kernel
`1_{(1, 2)}` and `C = E₂₁ : L²({1}) → L²({2})` that of `1_{(2, 1)}`:

`Tr (A C) = 1 = k_A (1, 2) k_C (2, 1)`

(`TauCeti.Examples.TwoSpace.trace_integralOperatorL2_kernelA_comp`).
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp

namespace TauCeti.Examples.TwoSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The one-point space `Ω = {1}`. -/
abbrev Ω₁ : Type := ({1} : Set ℕ)

/-- The one-point space `Ω' = {2}`. -/
abbrev Ω₂ : Type := ({2} : Set ℕ)

/-- The point `1 ∈ Ω`. -/
def one : Ω₁ := ⟨1, rfl⟩

/-- The point `2 ∈ Ω'`. -/
def two : Ω₂ := ⟨2, rfl⟩

variable (𝕜) in
/-- The kernel `1_{(1, 2)}` of `A = E₁₂ : L²({2}) → L²({1})`. -/
def kernelA : Lp 𝕜 2 ((Measure.count : Measure Ω₁).prod (Measure.count : Measure Ω₂)) :=
  indicatorConstLp 2 (nullMeasurableSet_singleton (one, two)) (by simp) 1

variable (𝕜) in
/-- The kernel `1_{(2, 1)}` of `C = E₂₁ : L²({1}) → L²({2})`. -/
def kernelC : Lp 𝕜 2 ((Measure.count : Measure Ω₂).prod (Measure.count : Measure Ω₁)) :=
  indicatorConstLp 2 (nullMeasurableSet_singleton (two, one)) (by simp) 1

@[simp]
theorem kernelA_apply (p : Ω₁ × Ω₂) : kernelA 𝕜 p = 1 := by
  rw [kernelA, ae_iff_of_countable.1 indicatorConstLp_coeFn p (by simp)]
  simp [Subsingleton.elim p (one, two)]

@[simp]
theorem kernelC_apply (p : Ω₂ × Ω₁) : kernelC 𝕜 p = 1 := by
  rw [kernelC, ae_iff_of_countable.1 indicatorConstLp_coeFn p (by simp)]
  simp [Subsingleton.elim p (two, one)]

/-- **Check: the two-space trace formula.** `Tr (E₁₂ E₂₁) = 1 = k_{E₁₂} (1, 2) k_{E₂₁} (2, 1)`
for `E₁₂ : L²({2}) → L²({1})` and `E₂₁ : L²({1}) → L²({2})`. -/
theorem trace_integralOperatorL2_kernelA_comp :
    (integralOperatorL2 Measure.count Measure.count (kernelA 𝕜) ∘L
        integralOperatorL2 Measure.count Measure.count (kernelC 𝕜)).trace = 1 ∧
      kernelA 𝕜 (one, two) * kernelC 𝕜 (two, one) = 1 := by
  refine ⟨?_, by simp⟩
  rw [trace_integralOperatorL2_comp, integral_fintype .of_finite]
  simp [Measure.count_prod_count_real_singleton]

end TauCeti.Examples.TwoSpace
