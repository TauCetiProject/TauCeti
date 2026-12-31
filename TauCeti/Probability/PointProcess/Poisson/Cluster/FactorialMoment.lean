/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Cluster.Basic
public import TauCeti.Probability.RandomMeasure.FactorialMoment
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Probability.PointProcess.Poisson.Covariance

/-!
# The second factorial moment measure of a Poisson cluster process

Let `N = ∑_{(c, ξ) ∈ M} ξ` be a Poisson cluster process on `S` with s-finite base measure `Λ` and
s-finite cluster kernel `K`. Suppose the intensity `ν` of `N` is σ-finite. The centre intensity is
the first marginal of `Λ ⊗ₘ K`, equal to `Λ` when `K` is Markov. The second factorial moment
measure of `N` is

`α₂(N) = ∫ α₂(K(c, ·)) Λ(dc) + ν ⊗ ν`.

The first term counts ordered pairs of distinct points in one cluster. By the Poisson pair formula,
the expected contribution from distinct clusters factors as `ν ⊗ ν`. The first term is the excess of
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

Almost surely, both the process and its clusters are finite on every spanning set of `ν`.
Hence the second factorial powers are almost everywhere measurable
(`AEMeasurable.factorialMeasure_two`), so we can evaluate the second
factorial moment measures on measurable sets by integrating these powers.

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

private theorem bind_factorialMomentMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [SFinite Λ] {κ : Kernel T X} [IsSFiniteKernel κ] {g : X → Measure Y} {n : ℕ}
    (ha : AEMeasurable (fun x ↦ (g x).factorialMeasure n) (Λ.bind κ)) :
    Λ.bind (fun c ↦ (κ c).factorialMomentMeasure g n) =
      (Λ ⊗ₘ κ).factorialMomentMeasure (fun p ↦ g p.2) n := by
  have hs : (Λ ⊗ₘ κ).map Prod.snd = Λ.bind κ := Measure.snd_compProd Λ κ
  simp only [Measure.factorialMomentMeasure_def]
  rw [← Measure.bind_bind κ.aemeasurable ha, ← hs]
  rw [← hs] at ha
  exact Measure.bind_map measurable_snd.aemeasurable ha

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
  have hσK : SigmaFinite ((Λ.bind K).bind fun ξ ↦ (ξ : Measure S)) := by
    have hs : (Λ ⊗ₘ K).map Prod.snd = Λ.bind K := Measure.snd_compProd Λ K
    rw [← hs, Measure.bind_map measurable_snd.aemeasurable
      PointMeasure.measurable_toMeasure.aemeasurable, hΘν]
    infer_instance
  have ha := AEMeasurable.factorialMeasure_two_of_sigmaFinite_bind
    (Q := Λ.bind K) PointMeasure.measurable_toMeasure.aemeasurable
    (.of_forall fun ξ ↦ ξ.isIntegerValued)
  rw [bind_factorialMomentMeasure ha]
  -- It suffices to compare the two sides after adding the pairs on the diagonal.
  have := ν.sigmaFinite_map_diag (ι := Fin 2)
  rw [← Measure.add_left_inj (ν.map fun x _ ↦ x)]
  ext C hC
  have hm : AEMeasurable (fun ω ↦ (N ω : Measure S)) P :=
    (PointMeasure.measurable_toMeasure.comp h.measurable).aemeasurable
  have hσ : SigmaFinite ((Λ ⊗ₘ K).bind fun p ↦ (p.2 : Measure S)) := by
    rw [hΘν]
    infer_instance
  have hσN : SigmaFinite (P.bind fun ω ↦ (N ω : Measure S)) := by
    rw [← Measure.intensity_def]
    infer_instance
  have hi : ∀ᵐ p ∂(Λ ⊗ₘ K), (p.2 : Measure S).IsIntegerValued :=
    .of_forall fun p ↦ p.2.isIntegerValued
  have hiN : ∀ᵐ ω ∂P, (N ω : Measure S).IsIntegerValued := .of_forall fun ω ↦ (N ω).isIntegerValued
  have hp := Measure.factorialMomentMeasure_two_add_intensity hZ.aemeasurable hi
    (Measure.ae_sigmaFinite_of_bind hZ.aemeasurable)
    (hZ.aemeasurable.factorialMeasure_two_of_sigmaFinite_bind hi) hC
  rw [Measure.intensity_def, hΘν] at hp
  rw [add_apply, add_apply, add_apply, Measure.map_apply (by fun_prop) hC,
    Measure.factorialMomentMeasure_two_add_intensity hm hiN (Measure.ae_sigmaFinite_of_bind hm)
      (hm.factorialMeasure_two_of_sigmaFinite_bind hiN) hC,
    add_right_comm, hp,
    ← (measurePreserving_finTwoArrow ν).symm.measure_preimage_equiv]
  simp_rw [hN]
  exact hM.lintegral_bind_prod_bind hZ.aemeasurable hΘν
    (MeasurableEquiv.finTwoArrow.symm.measurable hC)

end TauCeti.Probability
