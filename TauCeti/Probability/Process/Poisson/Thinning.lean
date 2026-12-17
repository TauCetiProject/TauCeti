/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Process.Poisson.Filtered
public import TauCeti.Probability.Process.SimpleCountingPath
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.CountingPath
import TauCeti.Probability.Process.Filtration.Natural
import TauCeti.Probability.Process.Poisson.Existence
import TauCeti.Probability.Process.Poisson.Regularization
import TauCeti.Probability.Process.Poisson.Superposition
import TauCeti.Probability.RandomMeasure.Independence

/-!
# Bernoulli thinning of Poisson processes relative to filtrations

Let `M` be a natural-valued Poisson process of rate `α` with almost surely right-continuous paths,
and keep each of its jumps independently with probability `p`. The kept and the deleted jumps are
counted by two independent Poisson processes of rates `p * α` and `(1 - p) * α`, which add up to `M`
(`IsFilteredPoissonProcess.exists_bernoulli_thinning`). The randomization is a Markov kernel acting
on the path of `M`, and both counting processes are Poisson relative to their *joint* history: the
increments of either one are independent of the past of both. The probabilities `p = 0, 1` and the
rate `α = 0` are included.

The kernel takes values in pairs of measures on the half-line, the counting measures of the kept and
of the deleted jump times. It could not take values in pairs of paths `ℝ≥0 → ℕ`: an event of the
product σ-algebra depends on countably many times only, so no probability measure on it is carried
by the right-continuous paths.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Corollary 5.9.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- **Bernoulli thinning of a Poisson process.** Let `M` be a natural-valued Poisson process of
rate `α` relative to some filtration, with almost surely right-continuous paths, and let
`p ∈ [0, 1]`. Some Markov kernel `η` splits the path of `M` into a pair of measures on the half-line
whose cumulative counts `K₁` and `K₂` satisfy, under `Q = P ⊗ₘ η.comap (fun ω t ↦ M t ω) _`:

* the paths of `K₁` and `K₂` are independent;
* almost surely, both are simple counting paths and `K₁ t + K₂ t = M t` at all times `t`;
* they are Poisson processes of rates `p * α` and `(1 - p) * α` relative to their joint history. -/
theorem IsFilteredPoissonProcess.exists_bernoulli_thinning {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {α : ℝ≥0} {M : ℝ≥0 → Ω → ℕ}
    (h : IsFilteredPoissonProcess ℱ α (fun t ω ↦ (M t ω : ℝ)) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (M · ω)) (p : unitInterval) :
    ∃ η : Kernel (ℝ≥0 → ℕ) (Measure ℝ≥0 × Measure ℝ≥0), IsMarkovKernel η ∧
      let Q := P ⊗ₘ η.comap (fun ω t ↦ M t ω) (measurable_pi_iff.2 h.measurable_eval_nat)
      let K₁ : ℝ≥0 → Ω × Measure ℝ≥0 × Measure ℝ≥0 → ℕ := fun t z ↦ ⌊(z.2.1 (Ioc 0 t)).toNNReal⌋₊
      let K₂ : ℝ≥0 → Ω × Measure ℝ≥0 × Measure ℝ≥0 → ℕ := fun t z ↦ ⌊(z.2.2 (Ioc 0 t)).toNNReal⌋₊
      ∃ (hK₁ : ∀ t, StronglyMeasurable fun z ↦ (K₁ t z : ℝ))
        (hK₂ : ∀ t, StronglyMeasurable fun z ↦ (K₂ t z : ℝ)),
        IndepFun (fun z t ↦ K₁ t z) (fun z t ↦ K₂ t z) Q ∧
        (∀ᵐ z ∂Q, IsSimpleCountingPath (K₁ · z) ∧ IsSimpleCountingPath (K₂ · z) ∧
          ∀ t, K₁ t z + K₂ t z = M t z.1) ∧
        IsFilteredPoissonProcess (Filtration.natural _ hK₁ ⊔ Filtration.natural _ hK₂)
          (unitInterval.toNNReal p * α) (fun t z ↦ (K₁ t z : ℝ)) Q ∧
        IsFilteredPoissonProcess (Filtration.natural _ hK₁ ⊔ Filtration.natural _ hK₂)
          ((1 - unitInterval.toNNReal p) * α) (fun t z ↦ (K₂ t z : ℝ)) Q := by
  obtain ⟨η, hη, h₁, h₂, hind, hadd⟩ :=
    h.hasIndepIncrements_nat.exists_bernoulli_thinning_of_hasLaw_poissonMeasure_smul_nnvolume
      h.measurable_eval_nat (h.eval_zero_ae_eq_zero.mono fun _ ↦ Nat.cast_eq_zero.1)
      (h.ae_monotone_of_isRightContinuous hrc) hrc α (fun s t _ ↦ h.hasLaw_sub_nat s t) p
  refine ⟨η, hη, ?_⟩
  intro Q K₁ K₂
  have hK₁ (t : ℝ≥0) : StronglyMeasurable fun z ↦ (K₁ t z : ℝ) :=
    (measurable_from_nat.comp (h₁.measurable_nat_count t)).stronglyMeasurable
  have hK₂ (t : ℝ≥0) : StronglyMeasurable fun z ↦ (K₂ t z : ℝ) :=
    (measurable_from_nat.comp (h₂.measurable_nat_count t)).stronglyMeasurable
  have hK : IndepFun (fun z t ↦ K₁ t z) (fun z t ↦ K₂ t z) Q :=
    hind.natFloor_toNNReal (fun _ ↦ measurableSet_Ioc) fun _ ↦ measurableSet_Ioc
  -- The two natural filtrations are independent, so each may be enlarged by the other.
  have hhist : Indep (⨆ t, Filtration.natural _ hK₁ t) (⨆ t, Filtration.natural _ hK₂ t) Q := by
    rw [Filtration.iSup_natural_eq_comap, Filtration.iSup_natural_eq_comap, ← IndepFun_iff_Indep]
    have hcast : Measurable fun (f : ℝ≥0 → ℕ) t ↦ (f t : ℝ) := by fun_prop
    exact hK.comp hcast hcast
  refine ⟨hK₁, hK₂, hK, ?_, (h₁.isFilteredPoissonProcess_natural_count hK₁).sup_of_indep hhist, ?_⟩
  · filter_upwards [h₁.ae_isSimpleCountingPath_nat_count, h₂.ae_isSimpleCountingPath_nat_count,
      hadd] with z hz₁ hz₂ hz using ⟨hz₁, hz₂, hz⟩
  · rw [sup_comm]
    exact (h₂.isFilteredPoissonProcess_natural_count hK₂).sup_of_indep hhist.symm

end TauCeti.Probability
