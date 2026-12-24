/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Process.Stopping
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.Process.SkorokhodSpace.Topology
public import TauCeti.Topology.Order.Cadlag.Modulus
import TauCeti.Probability.Process.Aldous
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Probability.Process.SkorokhodSpace.Modulus
import TauCeti.Probability.Process.SkorokhodSpace.Tight

/-!
# Aldous's criterion for tightness of random càdlàg paths

Let `X n` be random elements of the Skorokhod space `D([0, ∞); E)` (`TauCeti.Cadlag E`), each
adapted to a filtration `F n`. If the increments `dist (X n (τ n + δ n)) (X n (τ n))` tend to `0` in
probability for all `F n`-stopping times `τ n` with a common bound and all constants `δ n → 0`, then
the laws of the `X n` have small càdlàg modulus uniformly in `n`:
`TauCeti.Cadlag.exists_forall_map_le_cadlagModulus_le_of_forall_tendstoInProbability`. This is the
condition on the modulus in the characterization of the tight sets of laws on the Skorokhod space.
The condition says nothing about the size of the values of the paths, so it does not imply tightness
by itself. If moreover `E` is complete and the laws of `X n t` are tight for each `t` in a dense set
of times, then the laws of the `X n` are tight: this is Aldous's criterion,
`TauCeti.Cadlag.isTightMeasureSet_of_aldous`.

The filtrations need not be complete or right-continuous, and the state space is a second-countable
pseudometric space. Completeness is used only to deduce tightness from tightness at the times of a
dense set.

## References

* D. Aldous, *Stopping times and tightness*, Ann. Probab. 6 (1978), 335–340, Theorem 1.
* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, Theorem 16.10
  and the sequential form (16.32).
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Theorem 8.6.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsFiniteMeasure (μ n)] {F : ∀ n, Filtration ℝ≥0 (m n)} {X : ∀ n, Ω n → Cadlag E}

/-- **Aldous's condition controls the modulus of random càdlàg paths.** Let `X n` be random càdlàg
paths under finite measures, adapted to filtrations `F n`. Suppose that for all `F n`-stopping times
`τ n` with a common bound and all constants `δ n → 0`, the increments of `X n` over
`[τ n, τ n + δ n]` tend to `0` in probability. Then for every `T > 0` and all `ε, η > 0` there is a
`δ > 0` such that, under the law of each `X n`, the paths `x` with `w'(x, δ, T) ≥ ε` have measure at
most `η`. -/
theorem exists_forall_map_le_cadlagModulus_le_of_forall_tendstoInProbability
    (hX : ∀ n, Adapted (F n) fun t ω ↦ X n ω t)
    (h : ∀ (N : ℝ≥0) (τ : ∀ n, Ω n → ℝ≥0) (δ : ℕ → ℝ≥0),
      (∀ n, IsStoppingTime (F n) (fun ω ↦ (τ n ω : WithTop ℝ≥0))) → (∀ n ω, τ n ω ≤ N) →
        Tendsto δ atTop (𝓝 0) →
          TendstoInProbability μ (fun n ω ↦ dist (X n ω (τ n ω + δ n)) (X n ω (τ n ω))) atTop 0)
    {T : ℝ≥0} (hT : 0 < T) {ε η : ℝ≥0∞} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ n, (μ n).map (X n) {x | ε ≤ cadlagModulus x δ T} ≤ η := by
  have hXm (n : ℕ) : Measurable (X n) :=
    measurable_iff_eval.2 fun t ↦ (hX n t).mono ((F n).le t) le_rfl
  have huniform := (forall_exists_eventually_measure_le_dist_le_iff_forall_tendstoInProbability
    (μ := μ) (F := F) (X := fun n t ω ↦ X n ω t)).2 h
  obtain ⟨δ₀, hδ₀, hev⟩ := exists_eventually_measure_le_cadlagModulus_le (l := atTop) (μ := μ)
    (fun n ↦ (hX n).stronglyAdapted) (fun n ω ↦ (X n ω).isCadlag) huniform hT hε hη
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  -- The finitely many remaining laws are handled one at a time.
  have hfin : ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0), ∀ n ∈ Finset.range n₀,
      (μ n).map (X n) {x | ε ≤ cadlagModulus x δ T} ≤ η :=
    (eventually_all_finset _).2 fun n _ ↦
      (tendsto_measure_le_cadlagModulus ((μ n).map (X n)) hT hε).eventually_le_const hη
  obtain ⟨δ, hδ, hδ0, hδδ₀⟩ := (hfin.and (Ioc_mem_nhdsGT hδ₀)).exists
  refine ⟨δ, hδ0, fun n ↦ ?_⟩
  rcases lt_or_ge n n₀ with hn | hn
  · exact hδ n (Finset.mem_range.2 hn)
  · rw [Measure.map_apply (hXm n)
      (measurableSet_le measurable_const (measurable_cadlagModulus δ T))]
    exact (measure_mono fun ω hω ↦ le_trans hω (monotone_cadlagModulus (X n ω) T hδδ₀)).trans
      (hn₀ n hn)

/-- **Aldous's criterion** (Aldous, Theorem 1; Billingsley, Theorem 16.10; Ethier and Kurtz,
Theorem 8.6). Let `E` be complete and let `X n` be random càdlàg paths under finite measures,
adapted to filtrations `F n`. Suppose that

* for each `t` in a dense set `D` of times, the laws of `X n t` form a tight set; and
* for all `F n`-stopping times `τ n` with a common bound and all constants `δ n → 0`, the increments
  of `X n` over `[τ n, τ n + δ n]` tend to `0` in probability.

Then the laws of the paths `X n` form a tight set for the J1 topology. The converse fails: the
second condition is not necessary for tightness. -/
theorem isTightMeasureSet_of_aldous [CompleteSpace E]
    (hX : ∀ n, Adapted (F n) fun t ω ↦ X n ω t) {D : Set ℝ≥0} (hD : Dense D)
    (heval : ∀ t ∈ D, IsTightMeasureSet (range fun n ↦ (μ n).map fun ω ↦ X n ω t))
    (h : ∀ (N : ℝ≥0) (τ : ∀ n, Ω n → ℝ≥0) (δ : ℕ → ℝ≥0),
      (∀ n, IsStoppingTime (F n) (fun ω ↦ (τ n ω : WithTop ℝ≥0))) → (∀ n ω, τ n ω ≤ N) →
        Tendsto δ atTop (𝓝 0) →
          TendstoInProbability μ (fun n ω ↦ dist (X n ω (τ n ω + δ n)) (X n ω (τ n ω))) atTop 0) :
    IsTightMeasureSet (range fun n ↦ (μ n).map (X n)) := by
  have hXm (n : ℕ) : Measurable (X n) :=
    measurable_iff_eval.2 fun t ↦ (hX n t).mono ((F n).le t) le_rfl
  refine hD.cadlag_isTightMeasureSet_iff_map_eval_and_cadlagModulus.2
    ⟨fun t ht ↦ ?_, fun T hT ε η hε hη ↦ ?_⟩
  · simpa only [← range_comp, Function.comp_def, Measure.map_map (measurable_eval t) (hXm _)]
      using heval t ht
  · simpa only [forall_mem_range] using
      exists_forall_map_le_cadlagModulus_le_of_forall_tendstoInProbability hX h hT hε hη

end TauCeti.Cadlag
