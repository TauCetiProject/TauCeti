/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Smooth `Lᵖ` kernels of differential operators

Given a `𝕜`-homogeneous operator `P : (E → F) → E → G` that sends `0` to `0` and is additive on
differentiable maps, the `Cⁿ` `Lᵖ` solutions of `P w = 0` (`n ≠ 0`) form a submodule
`TauCeti.contDiffMemLpKernel` of `E → F`.

## Main declarations

* `TauCeti.contDiffMemLpKernel`: the submodule of `Cⁿ` `Lᵖ(μ)` solutions `w : E → F` of
  `P w = 0`.
* `TauCeti.mem_contDiffMemLpKernel`: membership characterization for `contDiffMemLpKernel`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- Given an operator `P : (E → F) → E → G` sending `0` to `0`, additive on differentiable maps,
and `𝕜`-homogeneous, the `Cⁿ` `Lᵖ(μ)` solutions of `P w = 0` (`n ≠ 0`) form a `𝕜`-submodule of
`E → F`. -/
def contDiffMemLpKernel (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [AddCommMonoid G] [Module 𝕜 G]
    (n : WithTop ℕ∞) (hn : n ≠ 0) (p : ℝ≥0∞) (μ : Measure E)
    (P : (E → F) → E → G) (hzero : P 0 = 0)
    (hadd : ∀ {w v z}, DifferentiableAt 𝕜 w z → DifferentiableAt 𝕜 v z →
      P (w + v) z = P w z + P v z)
    (hsmul : ∀ (r : 𝕜) w z, P (r • w) z = r • P w z) :
    Submodule 𝕜 (E → F) where
  carrier := {w | ContDiff 𝕜 n w ∧ MemLp w p μ ∧ ∀ z, P w z = 0}
  add_mem' := fun ⟨hw, hwm, hwk⟩ ⟨hv, hvm, hvk⟩ ↦
    ⟨hw.add hv, hwm.add hvm, fun z ↦ by
      rw [hadd (hw.differentiable hn z) (hv.differentiable hn z), hwk z, hvk z, add_zero]⟩
  zero_mem' := ⟨contDiff_const, MemLp.zero, fun z ↦ by simp [hzero]⟩
  smul_mem' r _ := fun ⟨hw, hwm, hwk⟩ ↦
    ⟨contDiff_const.smul hw, hwm.const_smul r, fun z ↦ by rw [hsmul r _ z, hwk z, smul_zero]⟩

/-- Membership in `TauCeti.contDiffMemLpKernel`. -/
@[simp]
theorem mem_contDiffMemLpKernel {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [AddCommMonoid G] [Module 𝕜 G]
    {n : WithTop ℕ∞} {hn : n ≠ 0} {p : ℝ≥0∞} {μ : Measure E}
    {P : (E → F) → E → G} {hzero : P 0 = 0}
    {hadd : ∀ {w v z}, DifferentiableAt 𝕜 w z → DifferentiableAt 𝕜 v z →
      P (w + v) z = P w z + P v z}
    {hsmul : ∀ (r : 𝕜) w z, P (r • w) z = r • P w z} {w : E → F} :
    w ∈ contDiffMemLpKernel 𝕜 n hn p μ P hzero hadd hsmul ↔
      ContDiff 𝕜 n w ∧ MemLp w p μ ∧ ∀ z, P w z = 0 :=
  Iff.rfl

end TauCeti
