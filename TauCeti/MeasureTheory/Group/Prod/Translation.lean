/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Integral

/-!
# Translation in the second coordinate

For measurable subtraction and a right-invariant s-finite measure `ν`, a `μ`-a.e. measurable
map `f` makes `(x, y) ↦ y - f x` quasi-measure-preserving from `μ.prod ν` to `ν`.
If `μ` is finite and `ρ` is `ν`-a.e. measurable with finite integral, then
`∫ ρ (y - f x) dμ(x)` is finite for `ν`-almost every `y`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {G : Type*} [MeasurableSpace G] [AddGroup G]
  {ν : Measure G} [SFinite ν] [ν.IsAddRightInvariant]

variable (ν) in
/-- For measurable subtraction, right-invariant s-finite `ν` and `μ`-a.e. measurable `f`, the
map `(x, y) ↦ y - f x` is quasi-measure-preserving from `μ.prod ν` to `ν`.
Each of its sections is a translation. -/
theorem quasiMeasurePreserving_sub_comp_fst [MeasurableSub₂ G] (μ : Measure α)
    {f : α → G} (hf : AEMeasurable f μ) :
    QuasiMeasurePreserving (fun p : α × G ↦ p.2 - f p.1) (μ.prod ν) ν := by
  have hq : AEMeasurable (fun p : α × G ↦ p.2 - f p.1) (μ.prod ν) :=
    measurable_snd.aemeasurable.sub hf.comp_fst
  have : MeasurableAdd₂ G := TauCeti.measurableAdd₂_of_measurableSub₂
  exact QuasiMeasurePreserving.prod_of_right hq
    (ae_of_all _ fun x ↦ (measurePreserving_sub_right ν (f x)).quasiMeasurePreserving)

/-- For measurable subtraction, `μ`-a.e. measurable `f` and `ν`-a.e. measurable `ρ` give an
almost everywhere measurable joint function
`(x, y) ↦ ρ (y - f x)` for `μ.prod ν`. -/
theorem _root_.AEMeasurable.comp_sub_comp_fst [MeasurableSub₂ G] (μ : Measure α)
    {β : Type*} [MeasurableSpace β]
    {ρ : G → β} (hρ : AEMeasurable ρ ν) {f : α → G} (hf : AEMeasurable f μ) :
    AEMeasurable (fun p : α × G ↦ ρ (p.2 - f p.1)) (μ.prod ν) :=
  hρ.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_comp_fst ν μ hf)

/-- Assume measurable subtraction, `μ`-a.e. measurable `f` and `ν`-a.e. measurable `ρ`.
If `μ` is finite and `ρ` has finite integral, then `y ↦ ∫ ρ (y - f x) dμ(x)` is finite
for `ν`-almost every `y`. For its integral see `TauCeti.lintegral_lintegral_sub_right`. -/
theorem ae_lintegral_sub_ne_top [MeasurableSub₂ G] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → G} (hf : AEMeasurable f μ) {ρ : G → ℝ≥0∞} (hρ : AEMeasurable ρ ν)
    (hρ₁ : ∫⁻ z, ρ z ∂ν ≠ ∞) : ∀ᵐ y ∂ν, ∫⁻ x, ρ (y - f x) ∂μ ≠ ∞ := by
  have : MeasurableAdd₂ G := TauCeti.measurableAdd₂_of_measurableSub₂
  refine (ae_lt_top' (hρ.comp_sub_comp_fst μ hf).lintegral_prod_left' (ne_of_lt ?_)).mono
    fun y hy ↦ hy.ne
  have : MeasurableNeg G := ⟨by simpa using measurable_const_sub (0 : G)⟩
  rw [TauCeti.lintegral_lintegral_sub_right hρ hf]
  exact ENNReal.mul_lt_top (measure_lt_top μ _) hρ₁.lt_top

end MeasureTheory.Measure
