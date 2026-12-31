/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Data.Real.Supremum

/-!
# Basic properties of pushforward measures

`Measure.map f μ` is the image of `μ` only if `f` is almost everywhere measurable. Otherwise it is a
default Dirac mass, the same for all such maps into one space, and its total mass need not be that
of `μ`. In the next paragraph, a pushforward is one along an almost everywhere measurable map.

A pushforward keeps the total mass of a measure, the image under `Subtype.val` of a measure finite
on compact sets is finite on the compact sets inside the subtype, and an injective map does not
change the largest mass of a value of a function. The image in `ℂ` of a measure on `ℝ` is invariant
under conjugation.

If a transformation preserves the measure of measurable preimages, composing with it
preserves the distribution of a measurable function when the composition is almost
everywhere measurable.
-/

public section

open Set Topology

namespace MeasureTheory.Measure

/-- An almost everywhere measurable map preserves the total mass of a measure under pushforward. -/
theorem map_apply_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ) : μ.map f univ = μ univ := by
  rw [map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ]

/-- A transformation `T` that preserves the measure of measurable preimages preserves
the law of any measurable function `f` whose composition with `T` has an almost
everywhere measurable representative `g`. The transformation itself need not be measurable. -/
theorem map_eq_map_of_ae_eq_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {T : α → α} {f g : α → β}
    (hT : ∀ s, MeasurableSet s → μ (T ⁻¹' s) = μ s) (hf : Measurable f) (hg : AEMeasurable g μ)
    (he : g =ᵐ[μ] f ∘ T) : μ.map g = μ.map f := by
  ext S hS
  rw [map_apply_of_aemeasurable hg hS, map_apply hf hS, ← hT _ (hf hS)]
  exact measure_congr (he.preimage S)

/-- `Measure.map` takes the same value on two maps into the same space, on two measure spaces, if
neither map is almost everywhere measurable: the same default Dirac mass for both. -/
theorem map_eq_map_of_not_aemeasurable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure γ} {f : α → β} {g : γ → β}
    (hf : ¬AEMeasurable f μ) (hg : ¬AEMeasurable g ν) : μ.map f = ν.map g := by
  rw [map_of_not_aemeasurable_of_ne_zero hf fun h ↦ hf (h ▸ aemeasurable_zero_measure),
    map_of_not_aemeasurable_of_ne_zero hg fun h ↦ hg (h ▸ aemeasurable_zero_measure)]

/-- The image in `ℂ` of a measure on `ℝ` is invariant under conjugation. -/
@[simp]
theorem map_conj_map_ofReal (μ : Measure ℝ) :
    (μ.map Complex.ofReal).map (starRingEnd ℂ) = μ.map Complex.ofReal := by
  rw [map_map Complex.continuous_conj.measurable Complex.continuous_ofReal.measurable]
  exact congrArg (μ.map ·) (funext Complex.conj_ofReal)

/-- A measure on a subtype, finite on compact sets, pushes forward along `Subtype.val` to a measure
that is finite on every compact set contained in the subtype. -/
theorem _root_.IsCompact.measure_map_subtypeVal_lt_top {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] {p : X → Prop}
    {ν : Measure (Subtype p)} [IsFiniteMeasureOnCompacts ν] {K : Set X} (hK : IsCompact K)
    (hKp : ∀ x ∈ K, p x) : ν.map Subtype.val K < ⊤ := by
  rw [map_apply measurable_subtypeVal hK.isClosed.measurableSet]
  exact (IsInducing.subtypeVal.isCompact_preimage' hK fun x hx ↦ by simpa using hKp x hx)
    |>.measure_lt_top

/-- The largest mass of a value of `f` does not change when `f` is composed with an injective map
`e`. For an infinite measure, a value of infinite mass counts as `0`. -/
theorem iSup_measureReal_comp_eq {Ω κ E : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → κ) {e : κ → E} (he : Function.Injective e) :
    ⨆ x, μ.real {ω | e (f ω) = x} = ⨆ k, μ.real {ω | f ω = k} := by
  rw [← Real.iSup_comp_eq_iSup_of_support_subset (e := e) (fun _ ↦ measureReal_nonneg)]
  · simp only [he.eq_iff]
  · intro x hx
    obtain ⟨ω, hω⟩ := nonempty_of_measureReal_ne_zero hx
    exact ⟨f ω, hω⟩

end MeasureTheory.Measure
