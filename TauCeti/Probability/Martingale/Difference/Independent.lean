/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Finite
public import Mathlib.Probability.ConditionalExpectation

/-!
# Centered independent increments are martingale differences

An adapted finite sequence of centered Lᵖ variables, each independent of its preceding
conditioning level, is an Lᵖ martingale difference sequence. The measure is finite and
the exponent is at least one, including infinity. The Banach fibre need not be separable.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, pp. 319–321.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] {F : Filtration ℕ m} {p : ℝ≥0∞} {n : ℕ}

/-- Adapted centered Lᵖ increments independent of the preceding level form an Lᵖ
martingale difference sequence. Independence is required only from the chosen past,
and the ambient finite measure need not be normalized. -/
theorem lpDifferences_of_indep (hp : 1 ≤ p) (d : Fin n → Ω → E)
    (hd : ∀ i, StronglyMeasurable[F (i.val + 1)] (d i))
    (hL : ∀ i, MemLp (d i) p μ) (hzero : ∀ i, ∫ ω, d i ω ∂μ = 0)
    (hind : ∀ i, Indep (MeasurableSpace.comap (d i) inferInstance) (F i.val) μ) :
    LpDifferences μ F p d := by
  rw [lpDifferences_iff]
  intro i
  have hint := (hL i).integrable hp
  have hm : StronglyMeasurable[MeasurableSpace.comap (d i) inferInstance] (d i) :=
    stronglyMeasurable_iff_measurable_separable.mpr
      ⟨comap_measurable _, (hd i).isSeparable_range⟩
  have hc : μ[d i | F i.val] =ᵐ[μ] 0 := by
    simpa only [hzero i, Pi.zero_def] using condExp_indep_eq
      ((hd i).mono (F.le _)).measurable.comap_le (F.le i) hm (hind i)
  refine ⟨(hd i).aestronglyMeasurable, hL i, fun s hs _ ↦ ⟨hint.integrableOn, ?_⟩⟩
  rw [← setIntegral_condExp (F.le i) hint hs, integral_congr_ae (ae_restrict_of_ae hc)]
  exact integral_zero _ _

end TauCeti
