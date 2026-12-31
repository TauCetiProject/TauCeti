/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Measure.AddContent
import TauCeti.Analysis.Normed.Module.BoundedCoefficients
import TauCeti.MeasureTheory.Measure.AddContent.Basic

/-!
# Point masses of bounded scalar contents

The point masses of a bounded finitely additive real or complex measure on all subsets of a type
are absolutely summable, because its values on finite sets are the finite sums of point masses.

* `MeasureTheory.sum_norm_addContent_singleton_le`: the bound over a finite set.
* `MeasureTheory.summable_norm_addContent_singleton`: the summability.
-/

public section

open Set

namespace MeasureTheory

variable {𝕜 α : Type*} [RCLike 𝕜] (μ : AddContent 𝕜 (univ : Set (Set α)))

/-- If a finitely additive real or complex measure is bounded by `C` on the subsets of a finite set
`T`, then the norms of its point masses in `T` sum to at most `4 * C`. -/
theorem sum_norm_addContent_singleton_le {T : Finset α} {C : ℝ}
    (h : ∀ E ⊆ T, ‖μ (E : Set α)‖ ≤ C) : ∑ k ∈ T, ‖μ {k}‖ ≤ 4 * C := by
  have := TauCeti.sum_norm_apply_le_of_forall_norm_sum_le (x := fun k => μ {k}) (s := T) (C := C)
    (fun E hE => by simpa [addContent_coe_finset_eq_sum_singleton isSetRing_univ] using h E hE)
    (ContinuousLinearMap.id 𝕜 𝕜)
  simpa using this

/-- The point masses of a bounded finitely additive real or complex measure are summable. -/
theorem summable_norm_addContent_singleton {B : ℝ} (hB : ∀ S, ‖μ S‖ ≤ B) :
    Summable fun k => ‖μ {k}‖ :=
  summable_of_sum_le (fun _ => norm_nonneg _) fun _ =>
    sum_norm_addContent_singleton_le μ fun E _ => hB E

end MeasureTheory
