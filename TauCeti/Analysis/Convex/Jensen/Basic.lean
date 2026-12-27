/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
import TauCeti.Analysis.Convex.Combination

/-!
# Jensen's inequality over a division semiring

Mathlib proves Jensen's inequality `ConvexOn.map_sum_le` for modules over a linearly ordered field.
The nonnegative reals only form a semifield, so it does not apply to functions with values in
`ℝ≥0∞`, which are convex over `ℝ≥0`. We prove it over a linearly ordered division semiring, for
modules that need not have subtraction.

## Main results

* `ConvexOn.map_sum_le_of_divisionSemiring`: Jensen's inequality for finite sums.

## References

* Adapted from LML (https://github.com/anhhuyalex/LML at commit
  3e9c56282aa894f8ba05cd008cd6d399a2104501, Apache 2.0), file
  `LeanMachineLearning/ForMathlib/MeasureTheory/Integral/LintegralJensen.lean`.
-/

public section

variable {𝕜 E β ι : Type*} [DivisionSemiring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] {s : Set E} {t : Finset ι} {w : ι → 𝕜} {p : ι → E}

/-- **Jensen's inequality** for finite sums over a linearly ordered division semiring. Over a
field this is Mathlib's `ConvexOn.map_sum_le`. -/
theorem ConvexOn.map_sum_le_of_divisionSemiring [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulMono 𝕜 β] {f : E → β} (hf : ConvexOn 𝕜 s f)
    (h₀ : ∀ i ∈ t, 0 ≤ w i) (h₁ : ∑ i ∈ t, w i = 1) (hp : ∀ i ∈ t, p i ∈ s) :
    f (∑ i ∈ t, w i • p i) ≤ ∑ i ∈ t, w i • f (p i) := by
  have h := (hf.convex_epigraph.sum_mem_of_divisionSemiring h₀ h₁
    (p := fun i ↦ (p i, f (p i))) fun i hi ↦ ⟨hp i hi, le_rfl⟩).2
  simpa only [Prod.smul_mk, Prod.fst_sum, Prod.snd_sum] using h
