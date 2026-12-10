/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total variation through continuous test functions

On a pseudometrizable space with its Borel σ-algebra, finite measures are weakly regular, so the
indicator of a measurable set is the `L¹` limit of bounded continuous functions; clamping them to
`[0, 1]` brings them no further from the indicator. Hence the masses of an event under two finite
measures are as close as the integrals of continuous functions with values in `[0, 1]`:

```text
∫ h dμ - ∫ h dν ≤ c  for all continuous h : X → [0, 1]   ⟹   μ A - ν A ≤ c.
```

In particular the total variation distance is at most twice any uniform bound on
`|∫ h dμ - ∫ h dν|` over such `h`. This is the form in which Stein's method bounds a total
variation distance: it controls integrals of smooth test functions, never of indicators, so it
needs no regularity of the laws being compared.

## Main results

* `MeasureTheory.measureReal_le_add_of_forall_continuous`: a bound on `∫ h dμ - ∫ h dν` uniform
  over continuous `h` with values in `[0, 1]` bounds `μ A - ν A` on every measurable event.
* `MeasureTheory.etvDist_le_two_mul_of_forall_continuous`: a bound `c` on `|∫ h dμ - ∫ h dν|`
  uniform over continuous `h` with values in `[0, 1]` gives `etvDist μ ν ≤ 2 * c`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}

/-- Clamping `b` to `[0, 1]` brings it no further from a point `a` of `[0, 1]`. -/
private theorem abs_sub_max_min_le {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (b : ℝ) :
    |a - max (min b 1) 0| ≤ |a - b| := by
  calc |a - max (min b 1) 0| = |max (min a 1) 0 - max (min b 1) 0| := by
        rw [min_eq_left ha.2, max_eq_left ha.1]
    _ ≤ |min a 1 - min b 1| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |a - b| |1 - 1| := abs_min_sub_min_le_max _ _ _ _
    _ = |a - b| := by simp

/-- **Events through continuous test functions.** On a pseudometrizable Borel space, if
`∫ h dμ - ∫ h dν ≤ c` for every continuous `h` with values in `[0, 1]`, then
`μ A - ν A ≤ c` for every measurable event `A`. -/
theorem measureReal_le_add_of_forall_continuous [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ}
    (hc : ∀ h : X → ℝ, Continuous h → (∀ x, h x ∈ Icc 0 1) → ∫ x, h x ∂μ - ∫ x, h x ∂ν ≤ c)
    {A : Set X} (hA : MeasurableSet A) : μ.real A ≤ ν.real A + c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- approximate the indicator of `A` in `L¹(μ + ν)` by a bounded continuous `g`, then clamp it
  have hi1 (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable (A.indicator (1 : X → ℝ)) ρ :=
    (integrable_const (1 : ℝ)).indicator hA
  obtain ⟨g, hg, -⟩ := (hi1 (μ + ν)).exists_boundedContinuous_integral_sub_le hε
  set h : X → ℝ := fun x => max (min (g x) 1) 0
  have hhc : Continuous h := (g.continuous.min continuous_const).max continuous_const
  have hh01 (x : X) : h x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  have hind01 (x : X) : A.indicator (1 : X → ℝ) x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ A <;> simp [hx]
  have hhint (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable h ρ :=
    .of_mem_Icc 0 1 hhc.aemeasurable (ae_of_all _ hh01)
  have hint (ρ : Measure X) [IsFiniteMeasure ρ] :
      Integrable (fun x => |A.indicator (1 : X → ℝ) x - h x|) ρ :=
    ((hi1 ρ).sub (hhint ρ)).abs
  have hAρ (ρ : Measure X) [IsFiniteMeasure ρ] :
      ρ.real A = ∫ x, h x ∂ρ + ∫ x, (A.indicator 1 x - h x) ∂ρ := by
    rw [integral_sub (hi1 ρ) (hhint ρ), integral_indicator_one hA]
    ring
  have herr (ρ : Measure X) [IsFiniteMeasure ρ] :
      |∫ x, (A.indicator (1 : X → ℝ) x - h x) ∂ρ| ≤ ∫ x, |A.indicator (1 : X → ℝ) x - h x| ∂ρ :=
    abs_integral_le_integral_abs
  -- the clamped error integrates against `μ + ν` to at most `ε`
  have hsum : ∫ x, |A.indicator (1 : X → ℝ) x - h x| ∂μ +
      ∫ x, |A.indicator (1 : X → ℝ) x - h x| ∂ν ≤ ε := by
    rw [← integral_add_measure (hint μ) (hint ν)]
    refine le_trans (integral_mono (hint _) ?_ fun x => abs_sub_max_min_le (hind01 x) (g x)) hg
    exact ((hi1 _).sub (g.integrable (μ + ν))).norm
  have hμ := herr μ
  have hν := herr ν
  rw [abs_le] at hμ hν
  linarith [hAρ μ, hAρ ν, hc h hhc hh01]

/-- **Total variation through continuous test functions.** On a pseudometrizable Borel space, if
`|∫ h dμ - ∫ h dν| ≤ c` for every continuous `h` with values in `[0, 1]`, then
`etvDist μ ν ≤ 2 * c`. -/
theorem etvDist_le_two_mul_of_forall_continuous [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {c : ℝ≥0∞}
    (hc : ∀ h : X → ℝ, Continuous h → (∀ x, h x ∈ Icc 0 1) → ‖∫ x, h x ∂μ - ∫ x, h x ∂ν‖ₑ ≤ c) :
    etvDist μ ν ≤ 2 * c := by
  rcases eq_or_ne c ∞ with rfl | hc_top
  · simp
  -- each one-sided excess is at most `c`, by the real form applied in both directions
  have key (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (hc : ∀ h : X → ℝ, Continuous h → (∀ x, h x ∈ Icc 0 1) →
        ‖∫ x, h x ∂μ - ∫ x, h x ∂ν‖ₑ ≤ c) (A : Set X) (hA : MeasurableSet A) :
      μ A ≤ ν A + c := by
    have hreal := measureReal_le_add_of_forall_continuous (c := c.toReal) (fun h hh h01 =>
      (le_abs_self _).trans (by
        rw [← ENNReal.ofReal_le_iff_le_toReal hc_top, ← Real.eNorm_eq_ofReal_abs]
        exact hc h hh h01)) hA
    rw [← ofReal_measureReal (measure_ne_top μ A), ← ofReal_measureReal (measure_ne_top ν A),
      ← ENNReal.ofReal_toReal hc_top, ← ENNReal.ofReal_add measureReal_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hreal
  rw [two_mul]
  refine etvDist_le_of_forall_le_add (key μ ν hc) (key ν μ fun h hh h01 => ?_)
  rw [← eNorm_neg, neg_sub]
  exact hc h hh h01

end MeasureTheory
