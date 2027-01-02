/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Process
public import TauCeti.Probability.MarkovChain.Harmonic
import TauCeti.Probability.Martingale.OnCover
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Fixed-point martingales of a Galton–Watson process

For the generation sizes `Z n` started from one individual, the process `r ^ Z n` is a martingale
exactly when its levels are integrable and `r` is a fixed point of the offspring generating
function. Indeed, the branching property turns the fixed-point equation into harmonicity,
and the converse uses only the first two levels of the martingale.

For `|r| ≤ 1` integrability is automatic and the martingale is bounded by one in absolute value.
In particular this covers every fixed point in `[0, 1]`, including `r = 0` with `0 ^ 0 = 1`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Exercise 5.28.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Exercise 4.3.12.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} {r : ℝ}

/-- A power is harmonic for the offspring kernel exactly at a fixed point of the generating
function. No moment assumption is needed for this identity of totalized integrals. -/
theorem isHarmonic_gwKernel_pow_iff :
    ν.gwKernel.IsHarmonic (fun k ↦ r ^ k) ↔ pgf id ν r = r := by
  rw [Kernel.isHarmonic_iff]
  constructor
  · intro h
    simpa only [integral_pow_gwKernel, pow_one, pgf_def, id_eq] using (h 1).symm
  · intro h k
    rw [integral_pow_gwKernel]
    simpa only [pgf_def, id_eq] using congrArg (· ^ k) h.symm

namespace IsGaltonWatson

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}
  [IsProbabilityMeasure ν]

/-- For an arbitrary real base, the fixed-point equation together with integrability of each
generation power characterizes the martingale property for the natural filtration. -/
theorem martingale_pow_iff (h : IsGaltonWatson ν Z μ) (hZ : ∀ n, Measurable (Z n)) :
    Martingale (fun n ω ↦ r ^ Z n ω)
      (Filtration.natural Z fun n ↦ (hZ n).stronglyMeasurable) μ ↔
      pgf id ν r = r ∧ ∀ n, Integrable (fun ω ↦ r ^ Z n ω) μ := by
  have := h.isProbabilityMeasure
  constructor
  · intro hm
    refine ⟨?_, hm.integrable⟩
    have he := hm.setIntegral_eq (Nat.zero_le 1) MeasurableSet.univ
    rw [Measure.restrict_univ] at he
    rw [← pgf_def (Z 0), ← pgf_def (Z 1)] at he
    rw [HasLaw.pgf_eq (h.hasLaw 0), HasLaw.pgf_eq (h.hasLaw 1), pow_one, gwKernel_one,
      pow_zero, Kernel.one_def, Kernel.id_apply] at he
    simpa only [pgf_def, integral_dirac, id_eq, pow_one] using he.symm
  · rintro ⟨hr, hi⟩
    have hg := (isGaltonWatson_iff.mp h).measurePreserving (Measurable.of_eval hZ)
    have hhar := isHarmonic_gwKernel_pow_iff.mpr hr
    have hm := hhar.martingale (measurable_of_countable _) (dirac 1) fun n ↦
      (hg.integrable_comp ((measurable_pi_apply n).const_pow r).aestronglyMeasurable).mp (hi n)
    apply (TauCeti.martingaleOnCover_iff hi).mp
    refine hm.martingaleOnCover.comp_measurePreserving hg fun n ↦ ?_
    rw [Filtration.natural_eq_comap_prefix, Filtration.piLE_eq_comap_prefix,
      MeasurableSpace.comap_comp, Function.comp_def]

/-- Every fixed point in the closed unit interval gives a bounded martingale. The same
conclusion holds for negative fixed points down to `-1`. -/
theorem martingale_pow (h : IsGaltonWatson ν Z μ) (hZ : ∀ n, Measurable (Z n))
    (hr : |r| ≤ 1) (hfix : pgf id ν r = r) :
    Martingale (fun n ω ↦ r ^ Z n ω)
      (Filtration.natural Z fun n ↦ (hZ n).stronglyMeasurable) μ ∧
      ∀ n ω, |r ^ Z n ω| ≤ 1 := by
  have := h.isProbabilityMeasure
  refine ⟨(h.martingale_pow_iff hZ).mpr ⟨hfix, fun n ↦
    integrable_pow_of_abs_le_one (hZ n).aemeasurable hr⟩, fun n ω ↦ ?_⟩
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hr

end IsGaltonWatson

end MeasureTheory.Measure
