/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Measurability of families of real and complex functions

A family of complex functions and a family of real functions, coerced to `ℂ`, join to one family of
complex functions indexed by the disjoint union of the index types.

## Main result

* `TauCeti.aemeasurable_sumElim_ofReal`: the members of the joint family are a.e.-measurable when
  the members of both families are.
-/

public section

open MeasureTheory

namespace TauCeti

/-- The members of the family `Sum.elim f (ofReal ∘ g)` that joins a family `f` of complex functions
and a family `g` of real functions are a.e.-measurable when the members of `f` and `g` are. For
example, `f` may consist of the entries of a random Hermitian matrix above the diagonal, and `g` of
the diagonal entries. -/
theorem aemeasurable_sumElim_ofReal {Ω α β : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : α → Ω → ℂ} {g : β → Ω → ℝ} (hf : ∀ a, AEMeasurable (f a) μ)
    (hg : ∀ b, AEMeasurable (g b) μ) (k : α ⊕ β) :
    AEMeasurable (Sum.elim f (fun b ω ↦ (g b ω : ℂ)) k) μ := by
  cases k with
  | inl a => exact hf a
  | inr b => exact Complex.measurable_ofReal.comp_aemeasurable (hg b)

end TauCeti
