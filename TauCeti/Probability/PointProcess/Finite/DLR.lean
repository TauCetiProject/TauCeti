/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Probability.PointProcess.Finite.Gibbs

/-!
# The DLR weight of a Gibbs point process and its locality at finite range

The Dobrushin–Lanford–Ruelle (DLR) equation describes the conditional law of a Gibbs point
process in a bounded set `Δ` given the configuration outside `Δ`: it has density proportional to
the *DLR weight* `z^{n(y)} e^{-β (H (y ∪ x_{Δᶜ}) - H (x_{Δᶜ}))}` of the inner configuration `y`
against the Poisson reference law on `Δ`, where `x_{Δᶜ}` is the configuration of the points of
`x` outside `Δ`. Here the weight is the ratio of Boltzmann weights
`TauCeti.Probability.gibbsWeight`, which agrees with Dereudre's weight
`z^{n(y)} e^{-β H_Δ(y ∪ x_{Δᶜ})}` wherever `H (x_{Δᶜ}) < ∞`.

For an energy of finite range `R` the DLR weight is *local*: it depends on the outer
configuration only through its points in the closed `R`-thickening of `Δ`. This is what makes
the DLR weight meaningful for infinite configurations, whose points in a bounded thickening form
a finite configuration.

## Main definitions

* `TauCeti.Probability.dlrWeight z β H Δ y x`: the DLR weight of the inner configuration `y`
  given the outer configuration of `x`.

## Main results

* `TauCeti.Probability.IsFiniteRange.apply_union_add_apply`: for a hereditary energy of finite
  range `R`, the energy increment `H (y ∪ u) - H u` of a configuration `y` disjoint from `u`
  does not change when `u` is replaced by a subconfiguration `v` that keeps every point of `u`
  within distance `R` of `y`; this is stated as `H (y ∪ u) + H v = H (y ∪ v) + H u`, which also
  says that `H (y ∪ u)` and `H (y ∪ v)` are infinite together.
* `TauCeti.Probability.dlrWeight_filter_cthickening`: **the DLR weight is local.** For a
  hereditary energy of finite range `R`, an inner configuration `y` in `Δ` and an outer
  configuration of finite energy, the DLR weight is unchanged when the outer configuration is
  restricted to the closed `R`-thickening of `Δ`.

## References

* D. Dereudre, Introduction to the theory of Gibbs point processes, in D. Coupier (ed.),
  *Stochastic Geometry*, Lecture Notes in Mathematics 2237, Springer, 2019, pp. 181–229:
  Definition 5.3, p. 190, for the DLR weight, and Definition 5.7 with the pairwise example,
  p. 198, for its locality at finite range.
-/

public section

noncomputable section

open Finset
open scoped NNReal

namespace TauCeti.Probability

variable {S : Type*}

/-! ### Energy increments at finite range -/

section FiniteRange

variable [DecidableEq S] [Dist S] {H : Finset S → WithTop ℝ} {R : ℝ}

/-- **Energy increments are local.** Let `H` be a hereditary energy of finite range `R`, `u` a
configuration, `y` a configuration disjoint from `u`, and `v ⊆ u` a subconfiguration that contains
every point of `u` within distance `R` of a point of `y`. Then adding `y` to `u` and adding `y` to
`v` change the energy by the same amount: `H (y ∪ u) + H v = H (y ∪ v) + H u`. When `H u` is
finite, so is `H v`, and this says in particular that `H (y ∪ u) = ⊤` if and only if
`H (y ∪ v) = ⊤`; when `H u = ⊤`, both sides are `⊤`. -/
theorem IsFiniteRange.apply_union_add_apply (hfr : IsFiniteRange H R)
    (hH : IsHereditaryEnergy H) {y u v : Finset S} (hyu : Disjoint y u) (hvu : v ⊆ u)
    (hv : ∀ ξ ∈ y, ∀ η ∈ u, dist ξ η ≤ R → η ∈ v) :
    H (y ∪ u) + H v = H (y ∪ v) + H u := by
  by_cases hu : H u = ⊤
  · -- By heredity `H (y ∪ u) = ⊤`, and both sides are `⊤`.
    have hyu' : H (y ∪ u) = ⊤ := by
      by_contra h
      exact hH.ne_top_of_subset subset_union_right h hu
    rw [hu, hyu', WithTop.top_add, WithTop.add_top]
  have hvtop : H v ≠ ⊤ := hH.ne_top_of_subset hvu hu
  -- Add the points of `y` one at a time; each step adds the same local energy on both sides.
  induction y using Finset.induction_on with
  | empty => rw [empty_union, empty_union, add_comm]
  | insert ξ y hξy ih =>
    have ih := ih (disjoint_of_subset_left (subset_insert ξ y) hyu)
      fun ζ hζ ↦ hv ζ (mem_insert_of_mem hζ)
    have hξu : ξ ∉ u := disjoint_left.1 hyu (mem_insert_self ξ y)
    have hloc : localEnergy H (y ∪ u) ξ = localEnergy H (y ∪ v) ξ := by
      by_cases htop : H (y ∪ u) = ⊤
      · -- Both energies are infinite, and both local energies are `0`.
        have htop' : H (y ∪ v) = ⊤ := by
          rw [htop, WithTop.top_add, eq_comm, WithTop.add_eq_top] at ih
          exact ih.resolve_right hu
        rw [localEnergy_of_eq_top htop, localEnergy_of_eq_top htop']
      · -- Both energies are finite, and both local energies see the same points within `R`.
        have htop' : H (y ∪ v) ≠ ⊤ := fun h ↦ by
          rw [h, WithTop.top_add, WithTop.add_eq_top] at ih
          exact ih.elim htop hvtop
        rw [hfr.localEnergy_eq (by simp [hξy, hξu]) htop,
          hfr.localEnergy_eq (by simp [hξy, mt (@hvu ξ) hξu]) htop']
        congr 1
        ext η
        simp only [mem_filter, mem_union]
        exact ⟨fun ⟨hη, hd⟩ ↦ ⟨hη.imp_right fun hηu ↦ hv ξ (mem_insert_self ξ y) η hηu hd, hd⟩,
          fun ⟨hη, hd⟩ ↦ ⟨hη.imp_right fun hηv ↦ hvu hηv, hd⟩⟩
    rw [insert_union, insert_union, ← hH.add_localEnergy, ← hH.add_localEnergy, hloc,
      add_right_comm, ih, add_right_comm]

end FiniteRange

/-! ### The DLR weight -/

section DLRWeight

open Classical in
/-- The *DLR weight* of an inner configuration `y` in `Δ` given the outer configuration of `x`:
`z^{n(y)} e^{-β (H (y ∪ x_{Δᶜ}) - H (x_{Δᶜ}))}`, where `x_{Δᶜ}` is the configuration of the points
of `x` outside `Δ`. It is written as `z^{n(y)}` times the ratio of the Boltzmann weights of
`y ∪ x_{Δᶜ}` and of `x_{Δᶜ}`, with the convention `a / 0 = 0` of `ℝ≥0`. -/
def dlrWeight (z : ℝ≥0) (β : ℝ) (H : Finset S → WithTop ℝ) (Δ : Set S) (y x : Finset S) : ℝ≥0 :=
  z ^ y.card * (gibbsWeight β H (y ∪ x.filter (· ∉ Δ)) / gibbsWeight β H (x.filter (· ∉ Δ)))

open Classical in
/-- The DLR weight, unfolded. -/
theorem dlrWeight_def (z : ℝ≥0) (β : ℝ) (H : Finset S → WithTop ℝ) (Δ : Set S)
    (y x : Finset S) :
    dlrWeight z β H Δ y x =
      z ^ y.card * (gibbsWeight β H (y ∪ x.filter (· ∉ Δ)) / gibbsWeight β H (x.filter (· ∉ Δ))) :=
  (rfl)

variable {z : ℝ≥0} {β : ℝ} {H : Finset S → WithTop ℝ} {Δ : Set S} {y x : Finset S}

open Classical in
/-- The DLR weight depends on the outer configuration `x` only through its points outside
`Δ`. -/
@[simp]
theorem dlrWeight_filter_notMem (z : ℝ≥0) (β : ℝ) (H : Finset S → WithTop ℝ) (Δ : Set S)
    (y x : Finset S) : dlrWeight z β H Δ y (x.filter (· ∉ Δ)) = dlrWeight z β H Δ y x := by
  rw [dlrWeight_def, dlrWeight_def, filter_filter, filter_congr fun _ _ ↦ and_self_iff]

/-- At `β = 0` every Boltzmann weight is `1`, and the DLR weight is `z^{n(y)}`, whatever the
energy and the outer configuration. -/
@[simp]
theorem dlrWeight_zero (z : ℝ≥0) (H : Finset S → WithTop ℝ) (Δ : Set S) (y x : Finset S) :
    dlrWeight z 0 H Δ y x = z ^ y.card := by
  rw [dlrWeight_def, gibbsWeight_zero_left, gibbsWeight_zero_left, div_one, mul_one]

open Classical in
/-- Given an outer configuration of finite energy, the empty inner configuration has DLR
weight `1`. -/
theorem dlrWeight_empty (z : ℝ≥0) (β : ℝ) (hx : H (x.filter (· ∉ Δ)) ≠ ⊤) :
    dlrWeight z β H Δ ∅ x = 1 := by
  rw [dlrWeight_def, card_empty, pow_zero, one_mul, empty_union,
    div_self (gibbsWeight_pos_of_ne_top hx).ne']

open Classical in
/-- Two outer configurations of finite energy give the same DLR weight to `y` when the energy
increments of `y` over their outer configurations agree. -/
private theorem dlrWeight_eq_of_apply_union_add_apply {x' : Finset S}
    (hx : H (x.filter (· ∉ Δ)) ≠ ⊤) (hx' : H (x'.filter (· ∉ Δ)) ≠ ⊤)
    (h : H (y ∪ x.filter (· ∉ Δ)) + H (x'.filter (· ∉ Δ)) =
      H (y ∪ x'.filter (· ∉ Δ)) + H (x.filter (· ∉ Δ))) :
    dlrWeight z β H Δ y x = dlrWeight z β H Δ y x' := by
  rw [dlrWeight_def, dlrWeight_def]
  congr 1
  rw [div_eq_div_iff (gibbsWeight_pos_of_ne_top hx).ne' (gibbsWeight_pos_of_ne_top hx').ne',
    ← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_mul, coe_gibbsWeight, coe_gibbsWeight,
    coe_gibbsWeight, coe_gibbsWeight, ← boltzmann_add, ← boltzmann_add, h]

open Classical in
/-- **The DLR weight is local.** For a hereditary energy `H` of finite range `R`, an inner
configuration `y` in `Δ` and an outer configuration `x` with finite energy outside `Δ`, the DLR
weight `dlrWeight z β H Δ y x` depends on `x` only through its points in the closed
`R`-thickening of `Δ`. -/
theorem dlrWeight_filter_cthickening [PseudoMetricSpace S] {R : ℝ} (hH : IsHereditaryEnergy H)
    (hfr : IsFiniteRange H R) (z : ℝ≥0) (β : ℝ) (hy : ∀ ξ ∈ y, ξ ∈ Δ)
    (hx : H (x.filter (· ∉ Δ)) ≠ ⊤) :
    dlrWeight z β H Δ y x = dlrWeight z β H Δ y (x.filter (· ∈ Metric.cthickening R Δ)) := by
  have hsub : (x.filter (· ∈ Metric.cthickening R Δ)).filter (· ∉ Δ) ⊆ x.filter (· ∉ Δ) :=
    filter_subset_filter _ (filter_subset _ _)
  refine dlrWeight_eq_of_apply_union_add_apply hx (hH.ne_top_of_subset hsub hx) ?_
  refine hfr.apply_union_add_apply hH ?_ hsub fun ξ hξ η hη hd ↦ ?_
  · exact disjoint_left.2 fun ξ hξ hξx ↦ (mem_filter.1 hξx).2 (hy ξ hξ)
  · rw [mem_filter] at hη ⊢
    exact ⟨mem_filter.2 ⟨hη.1, Metric.mem_cthickening_of_dist_le η ξ R Δ (hy ξ hξ)
      (by rwa [dist_comm])⟩, hη.2⟩

end DLRWeight

end TauCeti.Probability
