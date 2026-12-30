/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Cluster.Basic
public import TauCeti.Probability.RandomMeasure.FactorialMoment
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Probability.PointProcess.Poisson.Covariance
import TauCeti.Probability.PointProcess.Poisson.Intensity

/-!
# The second factorial moment measure of a Poisson cluster process

Let `N = ∑_{(c, ξ) ∈ M} ξ` be a Poisson cluster process on `S` with s-finite base measure `Λ` and
s-finite cluster kernel `K`. Suppose the intensity `ν` of `N` is σ-finite. The centre intensity is
the first marginal of `Λ ⊗ₘ K`, equal to `Λ` when `K` is Markov. The second factorial moment
measure of `N` is

`α₂(N) = ∫ α₂(K(c, ·)) Λ(dc) + ν ⊗ ν`.

The first term counts the ordered pairs of distinct points in one cluster, and the second the pairs
from two different clusters, which are independent. In particular the first term is the excess of
`α₂(N)` over the second factorial moment measure `ν ⊗ ν` of a Poisson process of the same intensity.

The formula holds for clusters in any topological space, with any σ-algebra, and the base measure
`Λ` need not be σ-finite.

## Proof

The Mecke equation for `M`, applied to `(p, μ) ↦ (ξ_p ⊗ ∑_{q ∈ μ} ξ_q)(C)` for a pair
`p = (c, ξ_p)`, gives the second moment measure

`𝔼 (N ⊗ N)(C) = ∫ (ξ_p ⊗ ξ_p)(C) (Λ ⊗ K)(dp) + (ν ⊗ ν)(C)`,

since adding the point `p` to `M` adds the cluster `ξ_p` to `N`. For a σ-finite
integer-valued measure `ξ`,
the product `ξ ⊗ ξ` is the sum of `ξ⁽²⁾` and the image of `ξ` on the diagonal
(`MeasureTheory.Measure.IsIntegerValued.factorialMeasure_two_add_map`), so both sides of the
second moment formula contain the image of `ν` on the diagonal. It is σ-finite and can be cancelled.

The functions integrated here have to be measurable on spaces of measures, which requires s-finite
kernels. The identity kernel on the measures on `S` need not be s-finite, so it is replaced by its
restriction to the measures that are finite on each of the sets `spanningSets ν n`. Almost surely
`N` and all its clusters are of this kind. This truncation ensures σ-finiteness.

The Mecke equation needs a σ-finite intensity. For `ε > 0` the pairs `(c, ξ)` with
`ξ (spanningSets ν n) ≥ ε` have `Λ ⊗ K`-mass at most `ν (spanningSets ν n) / ε`, so `Λ ⊗ K` is
σ-finite on the pairs with a nonempty cluster, and the others do not contribute.

## Main results

* `TauCeti.Probability.factorialMomentMeasure_two_of_isPoissonClusterProcess`: the second factorial
  moment measure of a Poisson cluster process.

## References

* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes, Volume I*,
  2nd ed., Springer, 2003, Proposition 6.3.III(iii), (6.3.11), p. 179.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 4.1, p. 27 (the Mecke equation).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω S T : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace T] {P : Measure Ω} {N : Ω → PointMeasure S}

variable {Λ : Measure T} {K : Kernel T (PointMeasure S)}

/-- The intensity of a Poisson cluster process is the mixture of the cluster measures
against the intensity of the marked centre process. -/
theorem IsPoissonClusterProcess.intensity_eq (h : IsPoissonClusterProcess P N Λ K) :
    Measure.intensity P (fun ω ↦ (N ω : Measure S)) =
      (Λ ⊗ₘ K).bind (fun p ↦ (p.2 : Measure S)) := by
  obtain ⟨M, hM, hN⟩ := isPoissonClusterProcess_iff.mp h
  rw [Measure.intensity_def, funext hN, ← hM.intensity_eq, Measure.intensity_def]
  exact (Measure.bind_bind hM.measurable.aemeasurable
    (PointMeasure.measurable_toMeasure.comp measurable_snd).aemeasurable).symm

/-- **Second factorial moment measure of a Poisson cluster process** whose intensity measure `ν` is
σ-finite: `α₂(N) = ∫ α₂(K(c, ·)) Λ(dc) + ν ⊗ ν`. The pairs of distinct points of one cluster
contribute the integral, and the pairs from two clusters the square of the intensity measure. The
base measure `Λ` and the cluster kernel `K` need only be s-finite. -/
theorem factorialMomentMeasure_two_of_isPoissonClusterProcess [SFinite Λ] [IsSFiniteKernel K]
    (h : IsPoissonClusterProcess P N Λ K)
    [SigmaFinite (Measure.intensity P fun ω ↦ (N ω : Measure S))] :
    Measure.factorialMomentMeasure P (fun ω ↦ (N ω : Measure S)) 2 =
      Λ.bind (fun c ↦ Measure.factorialMomentMeasure (K c) (fun ξ ↦ (ξ : Measure S)) 2) +
        Measure.pi fun _ : Fin 2 ↦ Measure.intensity P fun ω ↦ (N ω : Measure S) := by
  obtain ⟨M, hM, hN⟩ := isPoissonClusterProcess_iff.mp h
  have hZ : Measurable fun p : T × PointMeasure S ↦ (p.2 : Measure S) :=
    PointMeasure.measurable_toMeasure.comp measurable_snd
  set ν := Measure.intensity P fun ω ↦ (N ω : Measure S)
  have hΘν := h.intensity_eq.symm
  have hcl : Λ.bind (fun c ↦ Measure.factorialMomentMeasure (K c) (fun ξ ↦ (ξ : Measure S)) 2) =
      (Λ ⊗ₘ K).factorialMomentMeasure (fun p ↦ (p.2 : Measure S)) 2 := by
    have hs : (Λ ⊗ₘ K).map Prod.snd = Λ.bind K := Measure.snd_compProd Λ K
    have hi : (Λ.bind K).intensity (fun ξ ↦ (ξ : Measure S)) = ν := by
      rw [Measure.intensity_def, ← hs, Measure.bind_map measurable_snd.aemeasurable
        PointMeasure.measurable_toMeasure.aemeasurable]
      exact hΘν
    have ha := Measure.aemeasurable_factorialMeasure_two
      PointMeasure.measurable_toMeasure.aemeasurable (.of_forall fun ξ ↦ ξ.isIntegerValued) hi
    simp only [Measure.factorialMomentMeasure_def]
    rw [← Measure.bind_bind K.aemeasurable ha, ← hs,
      Measure.bind_map measurable_snd.aemeasurable (hs.symm ▸ ha)]
  rw [hcl]
  -- It suffices to compare the two sides after adding the pairs on the diagonal.
  have := ν.sigmaFinite_map_diag (ι := Fin 2)
  rw [← Measure.add_left_inj (ν.map fun x _ ↦ x)]
  ext C hC
  rw [add_apply, add_apply, add_apply, Measure.map_apply (by fun_prop) hC,
    Measure.factorialMomentMeasure_two_add_intensity (Z := fun ω ↦ (N ω : Measure S))
      (PointMeasure.measurable_toMeasure.comp h.measurable).aemeasurable
      (.of_forall fun ω ↦ (N ω).isIntegerValued) rfl hC,
    add_right_comm,
    Measure.factorialMomentMeasure_two_add_intensity hZ.aemeasurable
      (.of_forall fun p ↦ p.2.isIntegerValued)
      ((Measure.intensity_def _ _).trans hΘν) hC,
    ← (measurePreserving_finTwoArrow ν).symm.measure_preimage_equiv]
  simp_rw [hN]
  exact hM.lintegral_prod_self (η := ⟨_, hZ⟩) hΘν
    (MeasurableEquiv.finTwoArrow.symm.measurable hC)

end TauCeti.Probability
