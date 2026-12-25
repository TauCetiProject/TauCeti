/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic
public import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Probability.PointProcess.Poisson.Acceptance

/-!
# Superposition of Poisson laws and monotone coupling

The Poisson law of a sum of two σ-finite intensities is the law of the sum of two independent
samples, one for each intensity (`MeasureTheory.Measure.poissonLaw_add`). For σ-finite intensities
`Λ ≤ Λ'`, accepting the points of one Poisson sample with marks below the densities of `Λ` and of
`Λ'` with respect to `Λ'` couples the two samples with the first below the second
(`TauCeti.Probability.IsPoissonRandomMeasure.exists_monotone_coupling`). Hence the Poisson law
increases with its intensity in the stochastic order `TauCeti.StochasticLE`
(`TauCeti.stochasticLE_poissonLaw_of_le`): an event that persists when points are added, an upper
set of configurations, is at least as likely for the larger intensity. The multiples `c • Λ` of one
intensity are the case `TauCeti.stochasticLE_poissonLaw_smul_of_le`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press,
  2018, Theorem 3.3 (superposition).
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti.Probability
open scoped NNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- **Superposition of Poisson laws**: a Poisson sample of intensity `Λ + Λ'` is the sum of
independent Poisson samples of intensities `Λ` and `Λ'`. -/
theorem poissonLaw_add (Λ Λ' : Measure X) [SigmaFinite Λ] [SigmaFinite Λ'] :
    (Λ + Λ').poissonLaw = (Λ.poissonLaw.prod Λ'.poissonLaw).map (fun q ↦ q.1 + q.2) :=
  (isPoissonRandomMeasure_add
    ((isPoissonRandomMeasure_iff_hasLaw_poissonLaw measurable_fst).2 measurePreserving_fst.hasLaw)
    ((isPoissonRandomMeasure_iff_hasLaw_poissonLaw measurable_snd).2 measurePreserving_snd.hasLaw)
    (indepFun_prod measurable_id measurable_id)).hasLaw_poissonLaw.map_eq.symm

end MeasureTheory.Measure

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- **Monotone coupling**: the Poisson law increases stochastically with its intensity. So an
event of configurations that persists when points are added is at least as likely for the larger
intensity. -/
theorem stochasticLE_poissonLaw_of_le {Λ Λ' : Measure X} [SigmaFinite Λ] [SigmaFinite Λ']
    (h : Λ ≤ Λ') : StochasticLE Λ.poissonLaw Λ'.poissonLaw := by
  -- Both intensities have densities with respect to `Λ'`, namely `dΛ/dΛ' ≤ 1` and `1`.
  have hΛ : Λ'.withDensity (Λ.rnDeriv Λ' ⊓ 1) = Λ := by
    conv_rhs => rw [← withDensity_rnDeriv_eq Λ Λ' h.absolutelyContinuous]
    refine withDensity_congr_ae ?_
    filter_upwards [rnDeriv_le_one_of_le h] with x hx using inf_eq_left.2 hx
  obtain ⟨N₁, N₂, hN₁, hN₂, hle⟩ :=
    (isPoissonRandomMeasure_poissonLaw (Λ'.prod nnvolume)).exists_monotone_coupling
      ((measurable_rnDeriv Λ Λ').inf measurable_one) measurable_one inf_le_right
  rw [hΛ] at hN₁
  rw [withDensity_one] at hN₂
  rw [← hN₁.hasLaw_poissonLaw.map_eq, ← hN₂.hasLaw_poissonLaw.map_eq]
  exact stochasticLE_map_of_ae_le hN₁.hasLaw_poissonLaw.aemeasurable
    hN₂.hasLaw_poissonLaw.aemeasurable (.of_forall hle)

/-- The Poisson laws of the multiples `c • Λ` of a σ-finite intensity increase stochastically
with `c`. -/
theorem stochasticLE_poissonLaw_smul_of_le (Λ : Measure X) [SigmaFinite Λ] {c c' : ℝ≥0}
    (h : c ≤ c') : StochasticLE (c • Λ).poissonLaw (c' • Λ).poissonLaw :=
  stochasticLE_poissonLaw_of_le (by gcongr)

end TauCeti
