/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.StrongLaw

/-!
# The weak law of large numbers for i.i.d. samples of size `n`

A sample of size `n` from a probability measure `P` on `E` is a point of `Fin n → E` with law
`Measure.pi fun _ : Fin n ↦ P`. As `n` grows these laws live on different spaces, and the weak law
of large numbers is a statement about `TendstoInProbability` on varying spaces: the sample mean
`n⁻¹ ∑ᵢ s (xᵢ)` of a `P`-integrable Banach-valued statistic `s` converges in probability to
`∫ s dP`.

The proof reads the first `n` coordinates of the countable power `P^{⊗ℕ}`, whose law is the finite
power (`Measure.map_infinitePi_infinitePi_of_inj`), and applies the strong law
`TauCeti.Probability.strong_law_ae_infinitePi` there.

## Main results

* `TauCeti.tendstoInProbability_sampleMean_pi`: the weak law of large numbers for the laws
  `Measure.pi fun _ : Fin n ↦ P`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory

open scoped Topology

namespace TauCeti

/-- **The weak law of large numbers for samples of size `n`.** For a probability measure `P` and
a `P`-integrable statistic `s` with values in a real Banach space, the sample mean
`n⁻¹ ∑ᵢ s (xᵢ)` of `x : Fin n → E` under `Measure.pi fun _ : Fin n ↦ P` converges in
probability to `∫ s dP`. -/
theorem tendstoInProbability_sampleMean_pi {E G : Type*} [MeasurableSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (P : Measure E)
    [IsProbabilityMeasure P] {s : E → G} (hint : Integrable s P) :
    TendstoInProbability (fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (n : ℝ)⁻¹ • ∑ i, s (x i)) atTop (∫ x, s x ∂P) := by
  set Q : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ ↦ P
  -- The first `n` coordinates of the countable power have the finite power as their law.
  have hmp (n : ℕ) : MeasurePreserving (fun x : ℕ → E ↦ fun i : Fin n ↦ x i) Q
      (Measure.pi fun _ : Fin n ↦ P) :=
    ⟨by fun_prop, by
      rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]⟩
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x : Fin n → E ↦ (n : ℝ)⁻¹ • ∑ i, s (x i))
      (Measure.pi fun _ : Fin n ↦ P) :=
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hint.1.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving).const_smul _
  have hQ : TendstoInMeasure Q (fun (n : ℕ) (x : ℕ → E) ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, s (x i))
      atTop fun _ ↦ ∫ x, s x ∂P := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (hmeas n).comp_measurePreserving (hmp n)) ?_
    filter_upwards [Probability.strong_law_ae_infinitePi P hint] with x hx
    simpa only [Fin.sum_univ_eq_sum_range fun i ↦ s (x i)] using hx
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦
    (tendstoInMeasure_iff_dist.1 hQ ε hε).congr fun n ↦ ?_
  exact (hmp n).measure_preimage
    (aestronglyMeasurable_const.nullMeasurableSet_le ((hmeas n).dist aestronglyMeasurable_const))

end TauCeti
