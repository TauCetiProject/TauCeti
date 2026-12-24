/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Trim
public import TauCeti.MeasureTheory.Function.Lp.OfMeasureLE
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Restriction and trimming in Lᵖ

For a set measurable in a smaller σ-algebra, transport to the trimmed restricted measure
agrees with ordinary restriction after the isometric identification by `restrict_trim`.
It is surjective, and its norm on each class equals the norm of the indicator product.
The complementary restriction thus measures the error of cutting off the class.
For the predictable σ-algebra and the closed interval up to a stopping time, this error
is exactly the norm on the strict future.

## Provenance

The two operations correspond to the stopping construction in Rémy Degenne's brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0,
`BrownianMotion/SquareIntegrable/IntegralStopping.lean` (© 2026 Rémy Degenne).
The proofs here are independent and use the existing `Lp.indicatorMultiplication`.
-/

public section

open Function Set TauCeti
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E : Type*} {m m₀ : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ν : Measure[m₀] α} {s : Set α} (hm : m ≤ m₀)

/-- Restricting the measure before trimming gives the ordinary restriction of an `Lp` class
after transport along `restrict_trim`. -/
theorem castLpₗᵢ_ofMeasureLE_restrict (hs : MeasurableSet[m] s)
    (f : Lp E p (ν.trim hm)) :
    letI : MeasurableSpace α := m
    castLpₗᵢ (𝕜 := ℝ) (restrict_trim hm ν hs).symm
        (ofMeasureLE (trim_mono hm (Measure.restrict_le_self (s := s))) f) =
      LpToLpRestrictCLM _ E ℝ (ν.trim hm) p s f := by
  let : MeasurableSpace α := m
  apply Lp.ext
  have hle := ae_mono (restrict_trim hm ν hs).le
  refine Filter.EventuallyEq.trans (.of_forall (coeFn_castLpₗᵢ (𝕜 := ℝ) _ _)) ?_
  exact ((coeFn_ofMeasureLE _ f).filter_mono hle).trans (LpToLpRestrictCLM_coeFn ℝ s f).symm

/-- Every class on the restricted measure extends to the whole space. -/
theorem ofMeasureLE_restrict_surjective (hs : MeasurableSet[m] s) :
    Surjective (ofMeasureLE (E := E) (p := p)
      (trim_mono hm (Measure.restrict_le_self (μ := ν) (s := s)))) := by
  intro f
  let : MeasurableSpace α := m
  let e := castLpₗᵢ (𝕜 := ℝ) (E := E) (p := p) (restrict_trim hm ν hs).symm
  refine ⟨extendByZeroRestrict ℝ _ hs.nullMeasurableSet (e f), e.injective ?_⟩
  rw [castLpₗᵢ_ofMeasureLE_restrict hm hs, extendByZeroRestrict_apply,
    LpToLpRestrictCLM_castLpₗᵢ_extendByZeroLpₗᵢ]

/-- The norm for the restricted measure equals the norm of the cutoff integrand. -/
theorem norm_ofMeasureLE_restrict (hs : MeasurableSet[m] s)
    (f : Lp E p (ν.trim hm)) :
    letI : MeasurableSpace α := m
    ‖ofMeasureLE (trim_mono hm (Measure.restrict_le_self (s := s))) f‖ =
      ‖Lp.indicatorMultiplication ℝ p hs f‖ := by
  let : MeasurableSpace α := m
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_ofMeasureLE _ f),
    Lp.eLpNorm_indicatorMultiplication, restrict_trim _ _ hs]

/-- Restricting forgets the values outside the measurable set. -/
@[simp]
theorem ofMeasureLE_restrict_indicatorMultiplication (hs : MeasurableSet[m] s)
    (f : Lp E p (ν.trim hm)) :
    letI : MeasurableSpace α := m
    ofMeasureLE (trim_mono hm (Measure.restrict_le_self (s := s)))
        (Lp.indicatorMultiplication ℝ p hs f) =
      ofMeasureLE (trim_mono hm (Measure.restrict_le_self (s := s))) f := by
  apply Lp.ext
  refine (coeFn_ofMeasureLE _ _).trans (Filter.EventuallyEq.trans ?_ (coeFn_ofMeasureLE _ f).symm)
  rw [← restrict_trim _ _ hs]
  let : MeasurableSpace α := m
  exact (Lp.indicatorMultiplication_ae (𝕜 := ℝ) hs f).restrict.trans
    (indicator_ae_eq_restrict hs.nullMeasurableSet)

/-- The cutoff error is exactly the norm on the complement. -/
theorem norm_sub_indicatorMultiplication (hs : MeasurableSet[m] s)
    (f : Lp E p (ν.trim hm)) :
    letI : MeasurableSpace α := m
    ‖f - Lp.indicatorMultiplication ℝ p hs f‖ =
      ‖ofMeasureLE (trim_mono hm (Measure.restrict_le_self (s := sᶜ))) f‖ := by
  let : MeasurableSpace α := m
  rw [norm_ofMeasureLE_restrict hm hs.compl,
    ← eq_sub_of_add_eq' (Lp.indicatorMultiplication_add_compl (𝕜 := ℝ) hs f)]

end MeasureTheory.Lp
