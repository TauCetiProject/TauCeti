/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Probability.Martingale.SecondMoment

/-!
# A criterion on increments for a compensated product of martingales

Let `X` and `Y` be martingales with values in Banach spaces, in `L^p` and `L^q` for Hölder conjugate
exponents `p` and `q`, let `B` be a continuous bilinear map, and let `A` be an adapted integrable
process. If the products of the increments of `X` and `Y` have the same conditional expectations as
the increments of `A`,

`E[B (X j - X i) (Y j - Y i) | ℱ i] = E[A j - A i | ℱ i]` for all `i ≤ j`,

then `B (X i) (Y i) - A i` is a martingale.

## Main results

* `MeasureTheory.Martingale.bilin_sub_of_condExp_bilin_sub_sub`: the criterion above.

The time index is any preorder. The measure is assumed to be σ-finite on the filtration: if it is
not σ-finite on `ℱ i`, the conditional expectations given `ℱ i` are `0` by convention, so that the
hypothesis says nothing about `A` at time `i`, and `A i` need not vanish.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Martingale

variable {Ω ι E F G : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {X : ι → Ω → E} {Y : ι → Ω → F} {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- **Compensating the product of two martingales.** Let `X` and `Y` be martingales in `L^p` and
`L^q` for Hölder conjugate exponents `p` and `q`, `B` a continuous bilinear map, and `A` an adapted
integrable process, and let the measure be σ-finite on the filtration. If
`E[B (X j - X i) (Y j - Y i) | ℱ i] = E[A j - A i | ℱ i]` for all `i ≤ j`, then
`B (X i) (Y i) - A i` is a martingale. -/
theorem bilin_sub_of_condExp_bilin_sub_sub [SigmaFiniteFiltration μ ℱ] (hX : Martingale X ℱ μ)
    (hY : Martingale Y ℱ μ) (B : E →L[ℝ] F →L[ℝ] G) (hXp : ∀ i, MemLp (X i) p μ)
    (hYq : ∀ i, MemLp (Y i) q μ) {A : ι → Ω → G} (hA : StronglyAdapted ℱ A)
    (hAi : ∀ i, Integrable (A i) μ)
    (h : ∀ ⦃i j⦄, i ≤ j → μ[fun ω ↦ B (X j ω - X i ω) (Y j ω - Y i ω) | ℱ i] =ᵐ[μ]
      μ[fun ω ↦ A j ω - A i ω | ℱ i]) :
    Martingale (fun i ω ↦ B (X i ω) (Y i ω) - A i ω) ℱ μ := by
  refine ⟨fun i ↦ (B.continuous₂.comp_stronglyMeasurable
    ((hX.stronglyMeasurable i).prodMk (hY.stronglyMeasurable i))).sub (hA i), fun {i j} hij ↦ ?_⟩
  have hjj := memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hXp j) (hYq j))
  filter_upwards [hX.condExp_bilin_sub_sub hY B hij (hXp j) (hYq j), h hij,
    condExp_sub (hAi j) (hAi i) (ℱ i), condExp_sub hjj (hAi j) (ℱ i)] with ω h₁ h₂ h₃ h₄
  rw [condExp_of_stronglyMeasurable (ℱ.le i) (hA i) (hAi i)] at h₃
  have h₅ := h₁.symm.trans (h₂.trans h₃)
  rw [Pi.sub_apply, sub_eq_sub_iff_sub_eq_sub] at h₅
  exact h₄.trans h₅

end MeasureTheory.Martingale
