/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Fubini's theorem for simple functions

When the first variable enters only through a simple function `φ : α →ₛ β`, integrals over the two
variables can be exchanged without any σ-finiteness or joint measurability
(`MeasureTheory.SimpleFunc.lintegral_lintegral_swap`): for `Ψ : β → T → ℝ≥0∞` measurable in the
second variable, both iterated integrals of `Ψ (φ x) t` are the finite sum over the values `y` of
`φ` of the integral of `Ψ y` weighted by `ν (φ ⁻¹' {y})`.

On a finite type every function with measurable fibres is a simple function, so this applies to
every function of countably many strongly measurable functions on a finite type, with an
arbitrary measure (`MeasureTheory.lintegral_lintegral_swap_of_finite`), as when transferring an
inequality fibrewise from `E` to the Bochner space `Lᵖ(T; E)`. By contrast, Tonelli's theorem
`MeasureTheory.lintegral_lintegral_swap` needs an s-finite measure.
-/

public section

open scoped ENNReal

namespace MeasureTheory.SimpleFunc

local infixr:25 " →ₛ " => SimpleFunc

variable {α β T : Type*} [MeasurableSpace α]

variable [MeasurableSpace T] {ν : Measure α} {μ : Measure T}

/-- **Tonelli's theorem for simple functions.** If the first variable enters only through a simple
function `φ`, the order of integration can be exchanged. Neither measure needs to be σ-finite. -/
theorem lintegral_lintegral_swap (φ : α →ₛ β) {Ψ : β → T → ℝ≥0∞}
    (hΨ : ∀ y, AEMeasurable (Ψ y) μ) :
    ∫⁻ x, ∫⁻ t, Ψ (φ x) t ∂μ ∂ν = ∫⁻ t, ∫⁻ x, Ψ (φ x) t ∂ν ∂μ := by
  have hsum (G : β → ℝ≥0∞) : ∫⁻ x, G (φ x) ∂ν = ∑ y ∈ φ.range, G y * ν (φ ⁻¹' {y}) := by
    rw [← map_lintegral, ← lintegral_eq_lintegral, coe_map, Function.comp_def]
  calc ∫⁻ x, ∫⁻ t, Ψ (φ x) t ∂μ ∂ν = ∑ y ∈ φ.range, (∫⁻ t, Ψ y t ∂μ) * ν (φ ⁻¹' {y}) :=
        hsum fun y ↦ ∫⁻ t, Ψ y t ∂μ
    _ = ∑ y ∈ φ.range, ∫⁻ t, Ψ y t * ν (φ ⁻¹' {y}) ∂μ :=
        Finset.sum_congr rfl fun y _ ↦ (lintegral_mul_const'' _ (hΨ y)).symm
    _ = ∫⁻ t, ∑ y ∈ φ.range, Ψ y t * ν (φ ⁻¹' {y}) ∂μ :=
        (lintegral_finsetSum' _ fun y _ ↦ (hΨ y).mul_const _).symm
    _ = ∫⁻ t, ∫⁻ x, Ψ (φ x) t ∂ν ∂μ :=
        MeasureTheory.lintegral_congr fun t ↦ (hsum fun y ↦ Ψ y t).symm

end MeasureTheory.SimpleFunc

namespace MeasureTheory

variable {α β T : Type*} [MeasurableSpace α] [MeasurableSpace T] {ν : Measure α} {μ : Measure T}

/-- **Tonelli's theorem on a finite type.** If the first variable, ranging over a finite type,
enters only through the values `f k x` of countably many strongly measurable functions, the order
of integration can be exchanged. Neither measure needs to be σ-finite. -/
theorem lintegral_lintegral_swap_of_finite [Finite α] {ι : Type*} [Countable ι]
    [TopologicalSpace β] [TopologicalSpace.MetrizableSpace β] {f : ι → α → β}
    (hf : ∀ k, StronglyMeasurable (f k)) {Ψ : (ι → β) → T → ℝ≥0∞}
    (hΨ : ∀ y, AEMeasurable (Ψ y) μ) :
    ∫⁻ x, ∫⁻ t, Ψ (fun k ↦ f k x) t ∂μ ∂ν = ∫⁻ t, ∫⁻ x, Ψ (fun k ↦ f k x) t ∂ν ∂μ := by
  -- The fibres of `x ↦ (f k x)ₖ` are countable intersections of measurable fibres.
  have hfib (y : ι → β) : MeasurableSet ((fun x k ↦ f k x) ⁻¹' {y}) := by
    have : (fun x k ↦ f k x) ⁻¹' {y} = ⋂ k, {x | f k x = y k} := by
      ext x
      simp [funext_iff]
    rw [this]
    exact .iInter fun k ↦ (hf k).measurableSet_eq_fun stronglyMeasurable_const
  exact SimpleFunc.lintegral_lintegral_swap ⟨fun x k ↦ f k x, hfib, Set.finite_range _⟩ hΨ

end MeasureTheory
