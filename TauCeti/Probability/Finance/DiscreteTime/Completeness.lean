/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.DiscreteTime.Basic

/-!
# Complete markets

A discrete-time market is complete up to the horizon `T` when every `ℱ T`-measurable claim
is, almost surely, a constant initial capital plus the terminal gains of adapted holdings.
The initial capital is a real number, not an `ℱ 0`-measurable function: with a nontrivial
`ℱ 0` this is stronger than replication from `ℱ 0`-measurable wealth.

## Main definitions

* `TauCeti.Finance.IsCompleteMarket`: every claim known at the horizon is replicated almost
  surely from a constant initial capital.

## Main results

* `TauCeti.Finance.IsCompleteMarket.of_absolutelyContinuous`: completeness passes from `P` to
  any `Q ≪ P`, a measure with at least the null sets of `P`.
* `TauCeti.Finance.isCompleteMarket_iff_of_absolutelyContinuous`: completeness depends only on
  the null sets of the reference measure.
* `TauCeti.Finance.not_isCompleteMarket_two_point`: with no trading time, a claim that differs
  between two charged states is not attainable at a constant price.

## References

* Christa Cuchiero, *Mathematical Finance in discrete time*, lecture notes, University of
  Vienna, June 2016, Definition 2.3.1.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti.Finance

variable {Ω : Type*} {d : ℕ}

section Complete

variable {mΩ : MeasurableSpace Ω}

/-- Completeness up to the horizon `T`: every `ℱ T`-measurable claim equals, almost surely,
a constant initial capital plus the terminal gains of adapted holdings. -/
def IsCompleteMarket (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Fin d → ℝ)
    (T : ℕ) : Prop :=
  ∀ f : Ω → ℝ, StronglyMeasurable[ℱ T] f →
    ∃ a : ℝ, ∃ H : ℕ → Ω → Fin d → ℝ, StronglyAdapted ℱ H ∧
      f =ᵐ[P] fun ω ↦ a + gains X H T ω

/-- Unfolding completeness. -/
theorem isCompleteMarket_def {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → Fin d → ℝ}
    {T : ℕ} :
    IsCompleteMarket P ℱ X T ↔ ∀ f : Ω → ℝ, StronglyMeasurable[ℱ T] f →
      ∃ a : ℝ, ∃ H : ℕ → Ω → Fin d → ℝ, StronglyAdapted ℱ H ∧
        f =ᵐ[P] fun ω ↦ a + gains X H T ω := Iff.rfl

/-- A replication almost surely under `P` is one almost surely under every `Q ≪ P`. -/
theorem IsCompleteMarket.of_absolutelyContinuous {P Q : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → Fin d → ℝ} {T : ℕ} (h : IsCompleteMarket P ℱ X T) (hQP : Q ≪ P) :
    IsCompleteMarket Q ℱ X T := fun f hf ↦ by
  obtain ⟨a, H, hH, hfa⟩ := h f hf
  exact ⟨a, H, hH, hQP.ae_le hfa⟩

/-- Completeness depends only on the null sets of the reference measure. -/
theorem isCompleteMarket_iff_of_absolutelyContinuous {P Q : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → Fin d → ℝ} {T : ℕ} (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    IsCompleteMarket P ℱ X T ↔ IsCompleteMarket Q ℱ X T :=
  ⟨fun h ↦ h.of_absolutelyContinuous hQP, fun h ↦ h.of_absolutelyContinuous hPQ⟩

/-- Under the zero measure every claim is attainable. -/
@[simp] theorem isCompleteMarket_zero_measure (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Fin d → ℝ)
    (T : ℕ) :
    IsCompleteMarket (0 : Measure Ω) ℱ X T := fun _ _ ↦
  ⟨0, fun _ _ _ ↦ 0, fun _ ↦ stronglyMeasurable_const, by simp [Filter.EventuallyEq]⟩

end Complete

/-! ### The price is a constant -/

/-- With no trading period, a claim that takes different values on two charged states is not
attainable from a constant capital, even when `ℱ 0` reveals the state. An `ℱ 0`-measurable
initial capital would replicate it. -/
theorem not_isCompleteMarket_two_point {P : Measure Bool}
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)}
    (hℱ : MeasurableSet[ℱ 0] {true}) (hu : P {true} ≠ 0) (hd : P {false} ≠ 0)
    (X : ℕ → Bool → Fin d → ℝ) :
    ¬IsCompleteMarket P ℱ X 0 := by
  intro h
  have hf : StronglyMeasurable[ℱ 0] fun ω : Bool ↦ if ω then (1 : ℝ) else 2 := by
    have : (fun ω : Bool ↦ if ω then (1 : ℝ) else 2) =
        Set.piecewise {true} (fun _ ↦ 1) (fun _ ↦ 2) := by
      ext ω
      cases ω <;> simp
    rw [this]
    exact stronglyMeasurable_const.piecewise hℱ stronglyMeasurable_const
  obtain ⟨a, H, -, hfa⟩ := h _ hf
  have hup := (ae_iff_of_countable.mp hfa) true hu
  have hdown := (ae_iff_of_countable.mp hfa) false hd
  simp only [gains_zero, Pi.zero_apply, add_zero] at hup hdown
  norm_num at hup hdown
  linarith

end TauCeti.Finance
