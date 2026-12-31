/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.PointProcess
import TauCeti.MeasureTheory.Measure.CountablySeparated
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.Simplicity
import TauCeti.Probability.RandomMeasure.VoidProbability

/-!
# Rényi's theorem: void probabilities characterise the Poisson process

A simple point process `N` whose void probabilities are those of a Poisson process with a
diffuse intensity `Λ`, that is `P(N(B) = 0) = e^{-Λ(B)}` for all relatively compact measurable
windows `B`, is a Poisson process with intensity `Λ`. Neither the independence of the counts of
disjoint windows nor the form of their laws is assumed.

The intensity need not be assumed to be locally finite: a diffuse `Λ` that is infinite on a window
would force infinitely many points in it, since the window contains a decreasing sequence of sets
of infinite intensity with empty intersection. Given this, the result compares `N` with the
Poisson random measure of intensity `Λ`, which is simple because `Λ` is diffuse, by
`MeasureTheory.Measure.map_eq_of_forall_measure_eval_eq_zero`.

For an intensity with atoms the statement fails: on a one-point space a process with at most one
point can have any void probability. It also fails without simplicity: `2N` has the void
probabilities of `N`.

## Main results

* `TauCeti.Probability.isPoissonRandomMeasure_of_forall_measure_eval_eq_zero`: the theorem for
  random measures on a countably separated measurable space with a measurable exhaustion.
* `TauCeti.Probability.isPoissonPointProcess_of_measure_count_eq_zero`: **Rényi's theorem** for
  point processes, with relatively compact windows.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 6.10, p. 50.
* O. Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, Corollary 3.9, p. 80.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- A window with finitely many points has finite intensity, if the intensity of every point is
zero and the void probabilities of the parts of infinite intensity vanish. -/
private theorem measure_lt_top_of_forall_measure_eval_eq_zero
    [MeasurableSpace.CountablySeparated X] {P : Measure Ω} (hP : P ≠ 0) {N : Ω → Measure X}
    {Λ : Measure X} (hΛ : ∀ x, Λ {x} = 0) {A : Set X} (hA : MeasurableSet A)
    (hint : ∀ B ⊆ A, MeasurableSet B → ∀ᵐ ω ∂P, ∃ k : ℕ, N ω B = k)
    (hv : ∀ B ⊆ A, MeasurableSet B → Λ B = ∞ → P {ω | N ω B = 0} = 0) : Λ A < ∞ := by
  have : NullSingletonClass Λ := ⟨hΛ⟩
  refine lt_top_iff_ne_top.2 fun htop ↦ ?_
  obtain ⟨E, hanti, hE, hempty⟩ := exists_antitone_measure_eq_top_of_nullSingletonClass hA htop
  have hnat : ∀ᵐ ω ∂P, ∀ n, ∃ k : ℕ, N ω (E n) = k :=
    ae_all_iff.2 fun n ↦ hint _ (hE n).2.1 (hE n).1
  have hpos : ∀ᵐ ω ∂P, ∀ n, N ω (E n) ≠ 0 :=
    ae_all_iff.2 fun n ↦ measure_eq_zero_iff_ae_notMem.1 (hv _ (hE n).2.1 (hE n).1 (hE n).2.2)
  have := ae_neBot.2 hP
  obtain ⟨ω, hω, hω0⟩ := (hnat.and hpos).exists
  have hlim := tendsto_measure_iInter_atTop (μ := N ω) (fun n ↦ (hE n).1.nullMeasurableSet) hanti
    ⟨0, by obtain ⟨k, hk⟩ := hω 0; simp [hk]⟩
  rw [hempty, measure_empty] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const zero_lt_one).exists
  obtain ⟨k, hk⟩ := hω n
  rw [Function.comp_apply, hk] at hn
  exact hω0 n (by rw [hk, Nat.lt_one_iff.1 (by exact_mod_cast hn : k < 1), Nat.cast_zero])

/-- **Rényi's theorem for random measures.** Let `K` be an increasing measurable exhaustion of a
countably separated measurable space, and `Λ` a measure with `Λ {x} = 0` for every point `x`. Let
`N` be a random measure whose masses of the measurable sets `A ⊆ K m` are almost surely natural
numbers, almost surely without multiple points. If `P(N(A) = 0) = e^{-Λ(A)}` for all these `A`,
then `N` is a Poisson random measure with intensity `Λ`. That `Λ` is finite on the sets `K m` is
not assumed; it follows. -/
theorem isPoissonRandomMeasure_of_forall_measure_eval_eq_zero
    [MeasurableSpace.CountablySeparated X] {K : ℕ → Set X} (hK : ∀ m, MeasurableSet (K m))
    (hmono : Monotone K) (hKU : ⋃ m, K m = univ) {P : Measure Ω} {N : Ω → Measure X}
    (hN : Measurable N) {Λ : Measure X} (hΛ : ∀ x, Λ {x} = 0)
    (hint : ∀ A m, MeasurableSet A → A ⊆ K m → ∀ᵐ ω ∂P, ∃ k : ℕ, N ω A = k)
    (hs : ∀ᵐ ω ∂P, ∀ x, N ω {x} ≤ 1)
    (hv : ∀ A m, MeasurableSet A → A ⊆ K m → P {ω | N ω A = 0} = ENNReal.expNeg (Λ A)) :
    IsPoissonRandomMeasure P N Λ := by
  have hP : IsProbabilityMeasure P := ⟨by simpa using hv ∅ 0 .empty (empty_subset _)⟩
  have hfin (m : ℕ) : Λ (K m) < ∞ := measure_lt_top_of_forall_measure_eval_eq_zero
    (NeZero.ne P) hΛ (hK m) (fun B hB hBm ↦ hint B m hBm hB) fun B hB hBm htop ↦ by
      simp [hv B m hBm hB, htop]
  have : SigmaFinite Λ := ⟨⟨⟨K, fun _ ↦ trivial, hfin, hKU⟩⟩⟩
  have hQ := Measure.isPoissonRandomMeasure_poissonLaw Λ
  refine hQ.of_identDistrib hN ⟨aemeasurable_id, hN.aemeasurable, ?_⟩
  have := hQ.isProbabilityMeasure
  exact Measure.map_eq_of_forall_measure_eval_eq_zero hK hmono hKU aemeasurable_id hN.aemeasurable
    (fun A m hA hAm ↦ hQ.ae_exists_eq_natCast hA ((measure_mono hAm).trans_lt (hfin m))) hint
    (hQ.ae_forall_singleton_le_one_iff.2 hΛ) hs fun A m hA hAm ↦ by
      rw [hv A m hA hAm, hQ.measure_apply_eq_zero_eq_expNeg hA]

/-- **Rényi's theorem.** Let `S` be a σ-compact R₁ space whose open sets are measurable and whose
measurable sets include a countable family that separates the points, for instance a locally
compact Polish space with its Borel σ-algebra. If an almost surely simple point process `N` on `S`
has the void probabilities `P(N(B) = 0) = e^{-Λ(B)}` for all measurable `B` with compact closure,
where `Λ {x} = 0` for every point `x`, then `N` is a Poisson point process with intensity `Λ`. The
measure `Λ` is not assumed to be locally finite. -/
theorem isPoissonPointProcess_of_measure_count_eq_zero {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]
    [MeasurableSpace.CountablySeparated S] {P : Measure Ω} {N : Ω → PointMeasure S}
    (hN : Measurable N) {Λ : Measure S} (hΛ : ∀ x, Λ {x} = 0) (hs : ∀ᵐ ω ∂P, (N ω).IsSimple)
    (hv : ∀ B : Set S, MeasurableSet B → IsCompact (closure B) →
      P {ω | (N ω).count B = 0} = ENNReal.expNeg (Λ B)) :
    IsPoissonPointProcess P N Λ := by
  refine isPoissonRandomMeasure_of_forall_measure_eval_eq_zero
    (K := fun m ↦ closure (compactCovering S m)) (fun _ ↦ isClosed_closure.measurableSet)
    (fun _ _ hab ↦ closure_mono (compactCovering_subset S hab))
    (iUnion_closure_compactCovering S) (PointMeasure.measurable_iff.1 hN) hΛ
    (fun A m hA hAm ↦ ae_of_all _ fun ω ↦ (N ω).isIntegerValued.exists_eq_natCast hA
      ((measure_mono hAm).trans_lt (isCompact_compactCovering S m).closure.measure_lt_top))
    (hs.mono fun _ ↦ PointMeasure.isSimple_def.1) fun A m hA hAm ↦ ?_
  simpa only [PointMeasure.count_eq_zero_iff] using
    hv A hA ((isCompact_compactCovering S m).closure.closure_of_subset hAm)

end TauCeti.Probability
