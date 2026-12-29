/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover.AtomlessApproximation
public import TauCeti.Probability.Martingale.DyadicApproximation
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Dyadic approximation on a set of positive finite measure

On a nonzero atomless measure space with σ-finite initial filtration level, a Banach-valued
martingale on a cover with terminal value in `Lᵖ`, `1 ≤ p < ∞`, can be approximated at finitely
many times by a martingale on dyadic levels for a normalized restriction of the measure. The
supporting set is measurable at time zero and has positive finite measure. The approximation
errors are measured in the original `Lᵖ(μ)`, after extending the new process by zero off this
set. A zero initial value is preserved, and the dyadic levels increase strictly, even up to null
sets.

This combines localization and simple approximation with approximation on divisible probability
spaces. It supplies dyadic martingales to which finite binary sampling applies, at strictly
increasing generations since the levels are strictly increasing. The approximating
filtration may differ from the original filtration: atomless levels are obtained by adjoining
independent information before the dyadic approximation.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 3.6, pp. 244–249.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.MartingaleOnCover

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ m} {f : ℕ → Ω → E}

/-- **Dyadic approximation on a normalized restriction.** On a nonzero atomless space with
σ-finite initial filtration level, a martingale on a cover with terminal value in `Lᵖ`,
`1 ≤ p < ∞`, is approximated up to any finite horizon by a martingale on dyadic levels for the
normalized restriction to an initial event of positive finite measure. Each approximating level
takes finitely many values, and up to the horizon the dyadic levels increase strictly, even up to
null sets. Errors are measured in the original measure after extension by zero, and a zero initial
value is preserved for the normalized restriction. -/
theorem exists_dyadic_martingale_restrict_eLpNorm_sub_lt
    (hf : MartingaleOnCover f ℱ μ) [SigmaFinite (μ.trim (ℱ.le 0))] [NoAtoms μ] (hμ : μ ≠ 0)
    {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (hn : MemLp (f n) p μ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (s : Set Ω) (G : Filtration ℕ m) (g : ℕ → Ω → E), MeasurableSet[ℱ 0] s ∧
      0 < μ s ∧ μ s < ∞ ∧ Martingale g G ((μ s)⁻¹ • μ.restrict s) ∧
      (∀ j ≤ n, DyadicLevel ((μ s)⁻¹ • μ.restrict s) (G j) ∧ (range (g j)).Finite ∧
        eLpNorm (f j - s.indicator (g j)) p μ < ε) ∧
      (∀ j < n, ¬ G (j + 1) ≤ eventuallyMeasurableSpace (G j) (ae ((μ s)⁻¹ • μ.restrict s))) ∧
      (f 0 =ᵐ[μ] 0 → g 0 =ᵐ[(μ s)⁻¹ • μ.restrict s] 0) := by
  have hL (j : ℕ) (hj : j ≤ n) : MemLp (f j) p μ := by
    have : SigmaFinite (μ.trim (ℱ.le j)) :=
      sigmaFiniteTrim_mono (ℱ.le j) (ℱ.mono j.zero_le)
    exact hf.memLp_of_le hj hp hn
  obtain ⟨s, F, u, hs, hpos, hfin, hu, hat, hur, hfu, hu0⟩ :=
    hf.exists_simple_martingale_forall_noAtoms_trim_eLpNorm_sub_lt hμ hp hp' hL
      (ENNReal.half_pos hε).ne'
  let ν := (μ s)⁻¹ • μ.restrict s
  have hsm : MeasurableSet s := ℱ.le 0 s hs
  have : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hpos.ne' hfin.ne
  -- Choose the probability-space error to account for the mass of the supporting set.
  let a := (μ s) ^ (1 / p).toReal
  have hatop : a ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hfin.ne
  have hδ : 0 < ε / 2 / a := ENNReal.div_pos (ENNReal.half_pos hε).ne' hatop
  obtain ⟨G, g, hg, hG, hstrict, hg0⟩ := hu.exists_dyadic_martingale_eLpNorm_sub_lt
    (fun j _ A hA t ht ↦ by
      have := hat j
      exact NoAtoms.exists_measurable_subset_measure_eq_trim (F.le j) hA ht)
    (fun j _ ↦ (hur j).1) hp' hδ
  refine ⟨s, G, g, hs, hpos, hfin, hg, fun j hj ↦ ⟨(hG j hj).2.1, (hG j hj).2.2.1, ?_⟩,
    hstrict, fun h ↦ hg0 (by rw [hu0 h])⟩
  have heq : u j - s.indicator (g j) = s.indicator (u j - g j) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω, (hur j).2]
  have hscale : μ.restrict s = (μ s) • ν := by
    simp only [ν, smul_smul, ENNReal.mul_inv_cancel hpos.ne' hfin.ne, one_smul]
  have herr : eLpNorm (u j - s.indicator (g j)) p μ < ε / 2 := by
    rw [heq, eLpNorm_indicator_eq_eLpNorm_restrict hsm.nullMeasurableSet, hscale,
      eLpNorm_smul_measure_of_ne_zero hpos.ne', smul_eq_mul]
    exact ENNReal.mul_lt_of_lt_div' (hG j hj).2.2.2
  calc eLpNorm (f j - s.indicator (g j)) p μ
      ≤ eLpNorm (f j - u j) p μ + eLpNorm (u j - s.indicator (g j)) p μ := by
        simpa only [sub_add_sub_cancel] using
          (eLpNorm_add_le (f := f j - u j) (g := u j - s.indicator (g j)) hp)
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hfu j hj) herr
    _ = ε := ENNReal.add_halves ε

end TauCeti.MartingaleOnCover
