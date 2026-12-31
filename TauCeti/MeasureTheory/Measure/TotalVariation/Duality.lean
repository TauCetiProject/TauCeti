/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Total variation as a supremum over bounded functions

The total variation distance `tvDist μ ν` of two finite measures is the norm of `μ - ν` as a linear
form on bounded measurable functions:

```text
tvDist μ ν = sup {∫ g dμ - ∫ g dν | g measurable, |g| ≤ 1}.
```

The supremum is attained at the function equal to `1` where `μ` is larger than `ν` and to `-1`
elsewhere, for a Hahn decomposition of `μ - ν`. The measures may have different total masses.

The inequality for one function is `MeasureTheory.norm_integral_sub_integral_le_mul_tvDist`.

## Main results

* `MeasureTheory.isGreatest_integral_sub_integral_tvDist`: `tvDist μ ν` is the greatest value of
  `∫ g dμ - ∫ g dν` over measurable `g` with `|g| ≤ 1`;
* `MeasureTheory.tvDist_eq_iSup_integral_sub_integral`: the same as a supremum.

## Provenance

The variational formula `tvDist_eq_iSup_integral_sub_integral` and the choice of the extremal
function are adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/Divergence/TotalVariation/Integral.lean` by Rémy Degenne, declaration
`tvDist_eq_iSup_integral_sub`.
-/

public section

open Set

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- **Total variation as a dual norm.** For finite measures, `tvDist μ ν` is the greatest value of
`∫ g dμ - ∫ g dν` over measurable functions `g` with `|g| ≤ 1`. -/
theorem isGreatest_integral_sub_integral_tvDist :
    IsGreatest ((fun g : α → ℝ ↦ ∫ x, g x ∂μ - ∫ x, g x ∂ν) ''
      {g | Measurable g ∧ ∀ x, |g x| ≤ 1}) (tvDist μ ν) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
    have hs' := hs.measurableSet
    classical
    refine ⟨s.piecewise (fun _ ↦ -1) fun _ ↦ 1,
      ⟨measurable_const.piecewise hs' measurable_const, fun x ↦ ?_⟩, ?_⟩
    · by_cases hx : x ∈ s <;> simp [hx]
    · have hint (ξ : Measure α) [IsFiniteMeasure ξ] :
          ∫ x, s.piecewise (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1) x ∂ξ = ξ.real sᶜ - ξ.real s := by
        rw [integral_piecewise hs' (integrable_const _).integrableOn
          (integrable_const _).integrableOn]
        simp
        ring
      simp only [hint, hs.tvDist_eq]
      ring
  · rintro _ ⟨g, ⟨hg, hg1⟩, rfl⟩
    simpa using (le_abs_self _).trans (norm_integral_sub_integral_le_mul_tvDist (C := 1)
      hg.aestronglyMeasurable hg.aestronglyMeasurable (.of_forall hg1) (.of_forall hg1))

/-- For finite measures, `tvDist μ ν` is the supremum of `∫ g dμ - ∫ g dν` over measurable functions
`g` with `|g| ≤ 1`. It is attained: see `isGreatest_integral_sub_integral_tvDist`. -/
theorem tvDist_eq_iSup_integral_sub_integral :
    tvDist μ ν = ⨆ g : {g : α → ℝ // Measurable g ∧ ∀ x, |g x| ≤ 1},
      (∫ x, g.val x ∂μ - ∫ x, g.val x ∂ν) := by
  rw [← (isGreatest_integral_sub_integral_tvDist μ ν).csSup_eq, sSup_image']
  exact (Equiv.subtypeEquivRight fun _ ↦ Set.mem_ofPred).iSup_congr fun _ ↦ rfl

end MeasureTheory
