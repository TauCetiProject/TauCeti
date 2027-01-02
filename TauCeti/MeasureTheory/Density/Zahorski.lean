/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.MeasureTheory.Density.Topology.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Density.LusinMenchoff
import TauCeti.Topology.Semicontinuity.Tsum
import TauCeti.Topology.UrysohnsLemma.LowerSemicontinuous

/-!
# Zahorski's lemma

Let `E` be a density-open set which is a countable union of closed sets, in a σ-compact metric
space with the Besicovitch covering property and a locally finite measure without point masses
that charges every nonempty open set, such as Lebesgue measure on `ℝ`. Zahorski's lemma gives an
approximately continuous, upper semicontinuous function `f` with `0 < f ≤ 1` on `E` and `f = 0`
off `E`. Such functions are the building blocks of approximately continuous functions, and of
derivatives, with prescribed zero sets.

## Main results

* `TauCeti.IsDensityOpen.exists_approximatelyContinuousAt_upperSemicontinuous_pos_on`: Zahorski's
lemma.

## Proof

We run Mathlib's construction for Urysohn's lemma in the density topology, keeping track of a
closed set of the metric between the inner and the outer set of every pair
(`TauCeti.exists_continuous_zero_one_lowerSemicontinuous`). The step
that halves a pair is the Lusin–Menchoff theorem
(`IsClosed.exists_perfect_isDensityPoint`). For a closed set `F n ⊆ E` this gives a function,
continuous for the density topology, equal to `0` on `F n` and to `1` off `E`; the closed sets
of the metric between the pairs make it lower semicontinuous for the metric. Then
`f = 1 - ∑ n, 2⁻¹ ^ (n + 1) * gₙ` has the required properties. Bruckner constructs `f` directly
instead.

## References

* A. M. Bruckner, *Differentiation of Real Functions*, Lecture Notes in Mathematics 659,
  Springer, 1978, Chapter II, Theorem 6.5, pp. 28–29.
* Z. Zahorski, *Sur la première dérivée*, Trans. Amer. Math. Soc. 69 (1950), 1–54.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {α : Type*} [MetricSpace α] [SigmaCompactSpace α] [MeasurableSpace α] [BorelSpace α]
  [HasBesicovitchCovering α] {μ : Measure α} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
  [NullSingletonClass μ]

/-- In the density topology, a pair `C ⊆ U` with `U` density-open, separated by a closed set of
the metric, is split by a density-open `V` such that `(C, V)` and `(closure V, U)` are again
separated by closed sets of the metric. This is the Lusin–Menchoff theorem. -/
private theorem exists_isOpen_densityTopology_split {C U : Set α}
    (hCU : ∃ K, IsClosed K ∧ C ⊆ K ∧ K ⊆ U) (hU : IsOpen[densityTopology μ] U) :
    ∃ V, IsOpen[densityTopology μ] V ∧ C ⊆ V ∧ @closure α (densityTopology μ) V ⊆ U ∧
      (∃ K, IsClosed K ∧ C ⊆ K ∧ K ⊆ V) ∧
      ∃ K, IsClosed K ∧ @closure α (densityTopology μ) V ⊆ K ∧ K ⊆ U := by
  have : SecondCountableTopology α := EMetric.secondCountable_of_sigmaCompact α
  obtain ⟨K, hK, hCK, hKU⟩ := hCU
  have hU' : IsDensityOpen U μ := isOpen_densityTopology_iff.1 hU
  obtain ⟨Q, hQ, hKQ, hQU, hd⟩ := hK.exists_perfect_isDensityPoint (μ := μ)
    (isSigmaCompact_univ.of_isClosed_subset hK (subset_univ K)) hKU
    fun x hx => hU'.isDensityPoint (hKU hx)
  have hKv : K ⊆ @interior α (densityTopology μ) Q := fun x hx => by
    rw [interior_densityTopology]
    exact ⟨hKQ hx, hd x hx⟩
  have hvQ : @closure α (densityTopology μ) (@interior α (densityTopology μ) Q) ⊆ Q :=
    @closure_minimal α (densityTopology μ) _ _ (@interior_subset α (densityTopology μ) Q)
      (hQ.isClosed.mono densityTopology_le)
  exact ⟨@interior α (densityTopology μ) Q, @isOpen_interior α (densityTopology μ) Q,
    hCK.trans hKv, hvQ.trans hQU, ⟨K, hK, hCK, hKv⟩, ⟨Q, hQ.isClosed, hvQ, hQU⟩⟩

/-- **Zahorski's lemma.** A density-open set `E` which is a countable union of closed sets is
the set where some approximately continuous, upper semicontinuous function `f : α → [0, 1]` is
positive. -/
theorem IsDensityOpen.exists_approximatelyContinuousAt_upperSemicontinuous_pos_on {E : Set α}
    (hE : IsDensityOpen E μ) {F : ℕ → Set α} (hF : ∀ n, IsClosed (F n)) (hEF : E = ⋃ n, F n) :
    ∃ f : α → ℝ, (∀ x, ApproximatelyContinuousAt μ f x) ∧ UpperSemicontinuous f ∧
      (∀ x ∈ E, f x ∈ Ioc 0 1) ∧ ∀ x ∉ E, f x = 0 := by
  have hFE : ∀ n, F n ⊆ E := fun n => by
    rw [hEF]
    exact subset_iUnion F n
  choose g hgc hgl hgI hg0 hg1 using fun n =>
    @exists_continuous_zero_one_lowerSemicontinuous α _ (densityTopology μ)
      (fun _ hCU hU _ => exists_isOpen_densityTopology_split hCU hU) (F n) E ⟨F n, hF n,
          subset_rfl, hFE n⟩
      ((hF n).mono densityTopology_le) (isOpen_densityTopology_iff.2 hE)
  have hS : ∀ x, Summable fun n => 1 / 2 / 2 ^ n * g n x := fun x =>
    Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hgI n x).1)
      (fun n => mul_le_of_le_one_right (by positivity) (hgI n x).2)
      (summable_geometric_two' 1)
  have hS0 : ∀ x, 0 ≤ ∑' n, 1 / 2 / 2 ^ n * g n x := fun x =>
    tsum_nonneg fun n => mul_nonneg (by positivity) (hgI n x).1
  have hlsc : LowerSemicontinuous fun x => ∑' n, 1 / 2 / 2 ^ n * g n x :=
    lowerSemicontinuous_tsum_of_nonneg (fun n =>
      Continuous.comp_lowerSemicontinuous (g := fun a => 1 / 2 / 2 ^ n * a)
        (continuous_const.mul continuous_id) (hgl n)
        fun a b hab => mul_le_mul_of_nonneg_left hab (by positivity))
      (fun n x => mul_nonneg (by positivity) (hgI n x).1) hS
  have hcont : @Continuous α ℝ (densityTopology μ) _
      fun x => 1 - ∑' n, 1 / 2 / 2 ^ n * g n x := by
    let : TopologicalSpace α := densityTopology μ
    refine continuous_const.sub (continuous_tsum (fun n => continuous_const.mul (hgc n))
      (summable_geometric_two' 1) fun n x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hgI n x).1)]
    exact mul_le_of_le_one_right (by positivity) (hgI n x).2
  refine ⟨fun x => 1 - ∑' n, 1 / 2 / 2 ^ n * g n x,
    continuous_densityTopology_iff.1 hcont, fun x t ht => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : 1 - t < ∑' n, 1 / 2 / 2 ^ n * g n x := sub_lt_comm.1 ht
    filter_upwards [hlsc x (1 - t) h1] with y hy
    have h2 : 1 - ∑' n, 1 / 2 / 2 ^ n * g n y < t := by linarith
    exact h2
  · have hx' : x ∈ ⋃ n, F n := hEF ▸ hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx'
    have hn0 : 1 / 2 / 2 ^ n * g n x < 1 / 2 / 2 ^ n := by
      rw [hg0 n x hn, mul_zero]
      positivity
    have hle : ∀ k, 1 / 2 / 2 ^ k * g k x ≤ 1 / 2 / 2 ^ k := fun k =>
      mul_le_of_le_one_right (by positivity) (hgI k x).2
    have hlt : ∑' k, 1 / 2 / 2 ^ k * g k x < ∑' k : ℕ, (1 : ℝ) / 2 / 2 ^ k := by
      exact Summable.tsum_lt_tsum (i := n) hle hn0 (hS x) (summable_geometric_two' 1)
    rw [tsum_geometric_two' 1] at hlt
    simp only [mem_Ioc]
    constructor <;> linarith [hS0 x]
  · have hl : ∀ n, g n x = 1 := fun n => hg1 n x hx
    simp only [hl, mul_one, tsum_geometric_two' 1, sub_self]

end TauCeti
