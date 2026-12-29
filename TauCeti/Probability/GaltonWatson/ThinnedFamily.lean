/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Forall2
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.GaltonWatson.Thinning
public import TauCeti.Topology.UnitInterval.NNReal
import TauCeti.MeasureTheory.Constructions.Pi.Filter
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Thinning a random number of independent points

Take a random number `N` of points which, given `N = k`, are `k` independent points of law `ρ`, and
keep the points that lie in a set `E` of probability `p`. If `N` has law `ν`, then the number of
kept points has the thinned law `TauCeti.Probability.thinLaw p ν`, and given this number the kept
points are independent with the law `ρ` conditioned on `E`.

In a branching process the points are the children of an individual, with their descendants, and `E`
selects the children to keep: those joined to their parent by an open edge in percolation, or those
whose own line of descent has a given property.

## Main statements

* `TauCeti.Probability.measure_setOf_forall₂_filter_ofFn`: the probability that there are `r` kept
  points and that they lie, in order, in `r` given sets.
-/

public section

open MeasureTheory unitInterval
open scoped ENNReal

namespace TauCeti.Probability

/-- **Thinning a random number of independent points.** Under `P`, let `N` be a random number such
that, on the event `N = k`, the family `Φ k` consists of `k` independent points of law `ρ`, and this
event has mass `ν {k}`. Let `E` be a measurable set whose complement has mass `1 - p` under `ρ`, and
let `Ss` be a list of `r` measurable sets `S` with `ρ (E ∩ S) = p * g S`. The event that exactly `r`
of the `N` points lie in `E`, the `l`-th of them in the `l`-th set of `Ss`, has mass
`thinLaw p ν {r}` times the product of the numbers `g S`. When `p ≠ 0`, the number `g S` is the
conditional probability of `S` given `E`. -/
theorem measure_setOf_forall₂_filter_ofFn {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {ρ : Measure α} [SigmaFinite ρ] {ν : Measure ℕ} {p : I} {N : Ω → ℕ}
    (hN : Measurable N) {Φ : ∀ k, Ω → Fin k → α} (hΦ : ∀ k, Measurable (Φ k))
    (hmap : ∀ k, (P.restrict (N ⁻¹' {k})).map (Φ k) = ν {k} • Measure.pi fun _ : Fin k ↦ ρ)
    {E : Set α} [DecidablePred (· ∈ E)] (hE : MeasurableSet E)
    (hEc : ρ Eᶜ = (toNNReal (σ p) : ℝ≥0∞)) {Ss : List (Set α)} (hSs : ∀ S ∈ Ss, MeasurableSet S)
    {g : Set α → ℝ≥0∞} (hg : ∀ S ∈ Ss, ρ (E ∩ S) = (toNNReal p : ℝ≥0∞) * g S) :
    P {ω | List.Forall₂ (· ∈ ·) ((List.ofFn (Φ (N ω) ω)).filter (· ∈ E)) Ss} =
      thinLaw p ν {Ss.length} * (Ss.map g).prod := by
  have hprod : (Ss.map fun S ↦ ρ (E ∩ S)).prod =
      (toNNReal p : ℝ≥0∞) ^ Ss.length * (Ss.map g).prod := by
    rw [List.map_congr_left hg, List.prod_map_mul, List.map_const', List.prod_replicate]
  -- sum over the number `k` of points
  rw [← tsum_measure_inter_preimage_singleton hN, thinLaw_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  have hset : {ω | List.Forall₂ (· ∈ ·) ((List.ofFn (Φ (N ω) ω)).filter (· ∈ E)) Ss} ∩ N ⁻¹' {k} =
      Φ k ⁻¹' {x | List.Forall₂ (· ∈ ·) ((List.ofFn x).filter (· ∈ E)) Ss} ∩ N ⁻¹' {k} := by
    ext ω
    refine and_congr_left ?_
    rintro rfl
    rfl
  rw [hset, measure_preimage_inter_eq_of_map_restrict_eq_smul (hΦ k)
      (measurableSet_setOf_forall₂_filter_ofFn hE k hSs) (hmap k),
    Measure.pi_setOf_forall₂_filter_ofFn _ hE, hprod, hEc,
    binomial_singleton_eq_toNNReal]
  ring

end TauCeti.Probability
