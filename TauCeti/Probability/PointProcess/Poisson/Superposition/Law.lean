/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

/-!
# Superposition of Poisson laws and monotone coupling

The Poisson law of a sum of two σ-finite intensities is the law of the sum of two independent
samples, one for each intensity (`MeasureTheory.Measure.poissonLaw_add`). This couples the samples
of the smaller and of the larger intensity so that the first lies below the second. So an event
that persists when points are added, an upper set of configurations, is at least as likely for
the larger intensity (`MeasureTheory.Measure.poissonLaw_apply_le_poissonLaw_add_apply`); for the
multiples `c • Λ` of one intensity its probability is monotone in `c`
(`MeasureTheory.Measure.monotone_poissonLaw_smul_apply`).

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press,
  2018, Theorem 3.3 (superposition).
-/

public section

open ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- **Superposition of Poisson laws**: the sum of independent Poisson samples of intensities `Λ`
and `Λ'` is a Poisson sample of intensity `Λ + Λ'`. -/
theorem poissonLaw_add (Λ Λ' : Measure X) [SigmaFinite Λ] [SigmaFinite Λ'] :
    (Λ.poissonLaw.prod Λ'.poissonLaw).map (fun q ↦ q.1 + q.2) = (Λ + Λ').poissonLaw := by
  set P := Λ.poissonLaw.prod Λ'.poissonLaw
  have hfst : IsPoissonRandomMeasure P Prod.fst Λ :=
    (isPoissonRandomMeasure_iff_hasLaw_poissonLaw measurable_fst).2
      ⟨measurable_fst.aemeasurable, by simp [P, map_fst_prod]⟩
  have hsnd : IsPoissonRandomMeasure P Prod.snd Λ' :=
    (isPoissonRandomMeasure_iff_hasLaw_poissonLaw measurable_snd).2
      ⟨measurable_snd.aemeasurable, by simp [P, map_snd_prod]⟩
  exact (isPoissonRandomMeasure_add hfst hsnd
    (indepFun_prod measurable_id measurable_id)).hasLaw_poissonLaw.map_eq

/-- **Monotone coupling**: an event of configurations that persists when points are added is at
least as likely for the Poisson law of `Λ + Λ'` as for that of `Λ`. -/
theorem poissonLaw_apply_le_poissonLaw_add_apply (Λ Λ' : Measure X) [SigmaFinite Λ]
    [SigmaFinite Λ'] {A : Set (Measure X)} (hA : MeasurableSet A) (hup : IsUpperSet A) :
    Λ.poissonLaw A ≤ (Λ + Λ').poissonLaw A := by
  rw [← poissonLaw_add, map_apply (by fun_prop) hA]
  calc Λ.poissonLaw A = (Λ.poissonLaw.prod Λ'.poissonLaw) (Prod.fst ⁻¹' A) := by
        rw [← map_apply measurable_fst hA, map_fst_prod, measure_univ, one_smul]
    _ ≤ _ := measure_mono fun q hq ↦ hup (Measure.le_add_right le_rfl) hq

/-- The probability of an event that persists when points are added is monotone along the
multiples `c • Λ` of a σ-finite intensity. -/
theorem monotone_poissonLaw_smul_apply (Λ : Measure X) [SigmaFinite Λ]
    {A : Set (Measure X)} (hA : MeasurableSet A) (hup : IsUpperSet A) :
    Monotone fun c : ℝ≥0 ↦ (c • Λ).poissonLaw A := by
  intro c c' hc
  obtain ⟨δ, rfl⟩ := exists_add_of_le hc
  simpa only [add_smul] using poissonLaw_apply_le_poissonLaw_add_apply (c • Λ) (δ • Λ) hA hup

end MeasureTheory.Measure
