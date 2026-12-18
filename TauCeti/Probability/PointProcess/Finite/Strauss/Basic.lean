/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Markov
public import TauCeti.Probability.PointProcess.Finite.Normalisability
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Finset.Powerset

/-!
# The Strauss and hard-core processes

The *Strauss function* with activity `β`, interaction parameter `γ` and range `R` is

`h x = β ^ n(x) * γ ^ s_R(x)`

on the finite subsets `x` of a pseudometric space, where `n(x)` is the number of points of `x` and
`s_R(x)` the number of pairs of points of `x` at distance at most `R`; here `β, γ ≥ 0` and
`0 ^ 0 = 1`. This is a weight for a point pattern with pairwise interaction: for `γ < 1`
close pairs are penalised, and `γ = 0` forbids close pairs altogether. When the weight is
measurable and its integral against the Poisson reference law is positive and finite,
normalisation gives the Strauss process, or the *hard-core* process for `γ = 0`.
For `γ = 1`, normalising the weight relative to `poissonConfigLaw μ W`, with finite diffuse
reference intensity `μ`, gives the Poisson process with intensity measure `β • (μ.restrict W)`.

## Main definitions

* `TauCeti.Probability.closePairs R x`: the number of pairs of points of `x` at distance at most
  `R`.
* `TauCeti.Probability.straussDensity β γ R`: the Strauss function.

## Main results

* `TauCeti.Probability.closePairs_insert`: adding a point `ξ ∉ x` adds one close pair for every
  point of `x` within `R` of `ξ`.
* `TauCeti.Probability.closePairs_eq_zero_iff`: there is no close pair exactly when distinct
  points are more than `R` apart.
* `TauCeti.Probability.closePairs_le_choose`, `TauCeti.Probability.closePairs_eq_choose`: there
  are at most `n(x).choose 2` close pairs, with equality when all distinct points are within `R`.
* `TauCeti.Probability.straussDensity_le_of_card_le`,
  `TauCeti.Probability.le_straussDensity_of_card_le`: the bounds on configurations of at most `n`
  points.
* `TauCeti.Probability.straussDensity_insert`,
  `TauCeti.Probability.papangelou_straussDensity`: adding a point `ξ ∉ x` multiplies the Strauss
  function by `β * γ ^ #{η ∈ x | dist ξ η ≤ R}`, which is its Papangelou intensity where the
  function is nonzero.
* `TauCeti.Probability.isHereditary_straussDensity`,
  `TauCeti.Probability.isMarkovFunction_straussDensity`: the Strauss function is hereditary and
  a Markov function for the relation `dist ξ η ≤ R`, for all `β`, `γ` and `R`.
* `TauCeti.Probability.isLocallyStable_straussDensity`: for `γ ≤ 1` it is locally stable with the
  constant bound `β`, on every window.
* `TauCeti.lintegral_straussDensity_poissonConfigLaw_lt_top`: for `γ ≤ 1` its lower integral
  against the reference law `TauCeti.poissonConfigLaw μ W` is finite, for every measure `μ`
  and window `W`. This does not establish measurability of the weight.
* `TauCeti.Probability.straussDensity_zero_right`,
  `TauCeti.Probability.papangelou_straussDensity_zero_right`: the hard-core case `γ = 0`.

## References

* J. Møller, R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Example 6.1 and (6.13)–(6.14).
* M. N. M. van Lieshout, *Theory of Spatial Statistics: A Concise Introduction*, Chapman &
  Hall/CRC, 2019, Examples 4.10 and 4.12, pp. 105–107.
* M. N. M. van Lieshout, *Markov Point Processes and Their Applications*, Imperial College
  Press, 2000, Theorem 4.1, p. 117.
* B. D. Ripley, *Modelling spatial patterns*, J. Roy. Statist. Soc. Ser. B 39 (1977), §3.3,
  p. 176.

The insertion formula, and the derivation of local stability, the Markov property and the
Papangelou intensity from it, are adapted from B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>), file `MSSS/GibbsPointProcesses/Finite.lean`
(`straussDensity`, `strauss_properties`).
-/

public section

open Finset
open scoped NNReal ENNReal

namespace TauCeti.Probability

/-! ### Close pairs and the Strauss function -/

section Dist

variable {S : Type*} [Dist S] {β γ : ℝ≥0} {R : ℝ} {x y : Finset S}

open Classical in
/-- The number of pairs of points of `x` at distance at most `R`: the number of two-point subsets
of `x` all of whose distances, in both orders and from each point to itself, are at most `R`. In a
pseudometric space it is the number of unordered pairs of distinct points at distance at most
`R`, and it is `0` for `R < 0`. -/
noncomputable def closePairs (R : ℝ) (x : Finset S) : ℕ :=
  #{y ∈ x.powersetCard 2 | IsClique (fun a b ↦ dist a b ≤ R) y}

open Classical in
theorem closePairs_def (R : ℝ) (x : Finset S) :
    closePairs R x = #{y ∈ x.powersetCard 2 | IsClique (fun a b ↦ dist a b ≤ R) y} :=
  (rfl)

/-- A configuration with at most one point has no close pair. -/
theorem closePairs_of_card_le_one (R : ℝ) (hx : #x ≤ 1) : closePairs R x = 0 := by
  rw [closePairs_def, powersetCard_eq_empty.2 (by omega), filter_empty, card_empty]

@[simp]
theorem closePairs_empty (R : ℝ) : closePairs R (∅ : Finset S) = 0 :=
  closePairs_of_card_le_one R (by simp)

@[simp]
theorem closePairs_singleton (R : ℝ) (ξ : S) : closePairs R {ξ} = 0 :=
  closePairs_of_card_le_one R (by simp)

/-- The number of close pairs is monotone in the configuration. -/
theorem closePairs_mono (R : ℝ) (hyx : y ⊆ x) : closePairs R y ≤ closePairs R x := by
  classical
  exact card_le_card (filter_subset_filter _ (powersetCard_mono hyx))

/-- There are at most `(#x).choose 2` close pairs in a configuration. -/
theorem closePairs_le_choose (R : ℝ) (x : Finset S) : closePairs R x ≤ (#x).choose 2 := by
  classical
  rw [closePairs_def, ← card_powersetCard]
  exact card_filter_le _ _

/-- The Strauss function `β ^ n(x) * γ ^ s_R(x)`, where `n(x)` is the number of points of the
configuration `x` and `s_R(x) = closePairs R x` is defined by `closePairs`. In a pseudometric
space, `s_R(x)` counts unordered pairs of distinct points at distance at most `R`. The
convention is `0 ^ 0 = 1`, so that for `γ = 0` it is `β ^ n(x)` on the configurations without
close pairs and `0` on the others. -/
noncomputable def straussDensity (β γ : ℝ≥0) (R : ℝ) (x : Finset S) : ℝ≥0 :=
  β ^ #x * γ ^ closePairs R x

theorem straussDensity_def (β γ : ℝ≥0) (R : ℝ) (x : Finset S) :
    straussDensity β γ R x = β ^ #x * γ ^ closePairs R x :=
  (rfl)

/-- On a configuration of at most `n` points the Strauss function is at most
`max(1, β)ⁿ max(1, γ)^{n.choose 2}`. -/
theorem straussDensity_le_of_card_le (β γ : ℝ≥0) (R : ℝ) {x : Finset S} {n : ℕ}
    (hx : #x ≤ n) : straussDensity β γ R x ≤ max 1 β ^ n * max 1 γ ^ n.choose 2 := by
  rw [straussDensity_def]
  exact mul_le_mul'
    ((pow_le_pow_left₀ zero_le (le_max_right 1 β) _).trans
      (pow_le_pow_right₀ (le_max_left 1 β) hx))
    ((pow_le_pow_left₀ zero_le (le_max_right 1 γ) _).trans
      (pow_le_pow_right₀ (le_max_left 1 γ)
        ((closePairs_le_choose R x).trans (Nat.choose_le_choose 2 hx))))

/-- On a configuration of at most `n` points the Strauss function is at least
`min(1, β)ⁿ min(1, γ)^{n.choose 2}`. -/
theorem le_straussDensity_of_card_le (β γ : ℝ≥0) (R : ℝ) {x : Finset S} {n : ℕ}
    (hx : #x ≤ n) : min 1 β ^ n * min 1 γ ^ n.choose 2 ≤ straussDensity β γ R x := by
  rw [straussDensity_def]
  exact mul_le_mul'
    ((pow_le_pow_of_le_one zero_le (min_le_left 1 β) hx).trans
      (pow_le_pow_left₀ zero_le (min_le_right 1 β) _))
    ((pow_le_pow_of_le_one zero_le (min_le_left 1 γ)
      ((closePairs_le_choose R x).trans (Nat.choose_le_choose 2 hx))).trans
        (pow_le_pow_left₀ zero_le (min_le_right 1 γ) _))

@[simp]
theorem straussDensity_empty (β γ : ℝ≥0) (R : ℝ) : straussDensity β γ R (∅ : Finset S) = 1 := by
  simp [straussDensity_def]

@[simp]
theorem straussDensity_singleton (β γ : ℝ≥0) (R : ℝ) (ξ : S) :
    straussDensity β γ R {ξ} = β := by
  simp [straussDensity_def]

/-- Without interaction, `γ = 1`, the Strauss function is the unnormalised density `β ^ n(x)`.
Relative to `poissonConfigLaw μ W`, with finite diffuse reference intensity `μ`, normalising
gives the Poisson process with intensity measure `β • (μ.restrict W)`. -/
@[simp]
theorem straussDensity_one_right (β : ℝ≥0) (R : ℝ) (x : Finset S) :
    straussDensity β 1 R x = β ^ #x := by
  rw [straussDensity_def, one_pow, mul_one]

/-- The Strauss function is nonzero exactly when `β ≠ 0` or the configuration is empty, and
`γ ≠ 0` or there is no close pair. -/
theorem straussDensity_ne_zero_iff :
    straussDensity β γ R x ≠ 0 ↔ (β ≠ 0 ∨ x = ∅) ∧ (γ ≠ 0 ∨ closePairs R x = 0) := by
  simp only [straussDensity_def, ne_eq, mul_eq_zero, pow_eq_zero_iff', card_eq_zero]
  tauto

/-- The Strauss function is hereditary. -/
theorem isHereditary_straussDensity (β γ : ℝ≥0) (R : ℝ) :
    IsHereditary (straussDensity (S := S) β γ R) := by
  refine isHereditary_def.2 fun x y hyx hx ↦ ?_
  rw [straussDensity_ne_zero_iff] at hx ⊢
  refine ⟨hx.1.imp_right fun h ↦ ?_, hx.2.imp_right fun h ↦ ?_⟩
  · exact subset_empty.1 (h ▸ hyx)
  · exact Nat.le_zero.1 (h ▸ closePairs_mono R hyx)

end Dist

variable {S : Type*} [PseudoMetricSpace S] {β γ : ℝ≥0} {R : ℝ} {x : Finset S} {ξ : S}

/-- If all distinct points of a configuration are within distance `R`, every unordered pair
is a close pair. -/
theorem closePairs_eq_choose (hx : (x : Set S).Pairwise fun ξ η ↦ dist ξ η ≤ R) :
    closePairs R x = (#x).choose 2 := by
  classical
  rw [closePairs_def, filter_eq_self.2 ?_, card_powersetCard]
  intro y hy
  obtain ⟨hyx, hy2⟩ := mem_powersetCard.1 hy
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hy2
  have hd := hx (hyx (by simp)) (hyx (by simp)) hab
  simpa [isClique_insert, isClique_singleton, dist_comm, dist_nonneg.trans hd] using hd

/-! ### Adding a point -/

/-- Adding a point `ξ ∉ x` to a configuration adds one close pair for every point of `x` within
distance `R` of `ξ`. -/
theorem closePairs_insert [DecidableEq S] (R : ℝ) (hξ : ξ ∉ x) :
    closePairs R (insert ξ x) = closePairs R x + #{η ∈ x | dist ξ η ≤ R} := by
  classical
  rw [closePairs_def, closePairs_def, powersetCard_succ_insert hξ, filter_union,
    card_union_of_disjoint]
  · congr 1
    refine (card_bij (fun η _ ↦ {ξ, η}) (fun η hη ↦ ?_) (fun η hη η' hη' h ↦ ?_)
      fun y hy ↦ ?_).symm
    · rw [mem_filter] at hη ⊢
      refine ⟨mem_image.2 ⟨{η}, by simpa using hη.1, rfl⟩, ?_⟩
      simpa [isClique_insert, isClique_singleton, dist_comm, dist_nonneg.trans hη.2] using hη.2
    · have hne : η ≠ ξ := fun h ↦ hξ (h ▸ (mem_filter.1 hη).1)
      have : η ∈ ({ξ, η'} : Finset S) := h ▸ by simp
      simpa [hne] using this
    · obtain ⟨hy, hd⟩ := mem_filter.1 hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      obtain ⟨hzx, hz1⟩ := mem_powersetCard.1 hz
      obtain ⟨η, rfl⟩ := card_eq_one.1 hz1
      exact ⟨η, mem_filter.2 ⟨hzx (mem_singleton_self η),
        ((isClique_insert.1 hd).2.1 η (mem_singleton_self η)).1⟩, rfl⟩
  · refine disjoint_filter_filter (disjoint_left.2 fun y hy hy' ↦ ?_)
    obtain ⟨z, -, rfl⟩ := mem_image.1 hy'
    exact hξ ((mem_powersetCard.1 hy).1 (mem_insert_self ξ z))

/-- A configuration has no close pair exactly when its distinct points are more than `R`
apart. -/
theorem closePairs_eq_zero_iff :
    closePairs R x = 0 ↔ (x : Set S).Pairwise fun ξ η ↦ R < dist ξ η := by
  classical
  rw [closePairs_def, card_eq_zero, filter_eq_empty_iff]
  refine ⟨fun h ξ hξ η hη hne ↦ lt_of_not_ge fun hd ↦ ?_, fun h y hy hd ↦ ?_⟩
  · apply h (mem_powersetCard.2 ⟨insert_subset hξ (singleton_subset_iff.2 hη), card_pair hne⟩)
    simpa [isClique_insert, isClique_singleton, dist_comm, dist_nonneg.trans hd] using hd
  · obtain ⟨hyx, hy2⟩ := mem_powersetCard.1 hy
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hy2
    exact (h (hyx (by simp)) (hyx (by simp)) hab).not_ge
      ((isClique_insert.1 hd).2.1 b (mem_singleton_self b)).1

section Insert

variable [DecidableEq S]

/-- Adding a point `ξ ∉ x` multiplies the Strauss function by
`β * γ ^ #{η ∈ x | dist ξ η ≤ R}`. -/
theorem straussDensity_insert (β γ : ℝ≥0) (R : ℝ) (hξ : ξ ∉ x) :
    straussDensity β γ R (insert ξ x) =
      β * γ ^ #{η ∈ x | dist ξ η ≤ R} * straussDensity β γ R x := by
  rw [straussDensity_def, straussDensity_def, card_insert_of_notMem hξ, closePairs_insert R hξ,
    pow_succ, pow_add]
  ring

/-- Where the Strauss function is nonzero, its Papangelou intensity at a point `ξ ∉ x` is
`β * γ ^ #{η ∈ x | dist ξ η ≤ R}`. -/
theorem papangelou_straussDensity (hξ : ξ ∉ x) (hx : straussDensity β γ R x ≠ 0) :
    papangelou (straussDensity β γ R) x ξ = β * γ ^ #{η ∈ x | dist ξ η ≤ R} := by
  rw [papangelou_def, straussDensity_insert β γ R hξ, mul_div_cancel_right₀ _ hx]

/-- The Strauss function is a Markov function for the relation `dist ξ η ≤ R`: it is hereditary
and, where it is nonzero, its Papangelou intensity at `ξ ∉ x` depends on `x` only through the
points within `R` of `ξ`. This holds for all `β`, `γ` and `R`. -/
theorem isMarkovFunction_straussDensity (β γ : ℝ≥0) (R : ℝ) :
    IsMarkovFunction (fun ξ η : S ↦ dist ξ η ≤ R) (straussDensity β γ R) := by
  refine isMarkovFunction_def.2 ⟨isHereditary_straussDensity β γ R, fun x ξ hx hξ ↦ ?_⟩
  have hξ' : ξ ∉ x.filter fun η ↦ dist ξ η ≤ R := fun h ↦ hξ (filter_subset _ _ h)
  rw [← papangelou_def, ← papangelou_def, papangelou_straussDensity hξ hx,
    papangelou_straussDensity hξ'
      ((isHereditary_straussDensity β γ R).ne_zero (filter_subset _ x) hx),
    filter_filter, filter_congr fun η _ ↦ and_self_iff]

/-- For `γ ≤ 1` the Strauss function is locally stable with the constant bound `β`, on every
window. -/
theorem isLocallyStable_straussDensity (W : Set S) (β : ℝ≥0) (R : ℝ) (hγ : γ ≤ 1) :
    IsLocallyStable W (fun _ ↦ β) (straussDensity β γ R) :=
  isLocallyStable_def.2 fun x _ ξ _ hξ ↦ by
    rw [straussDensity_insert β γ R hξ]
    exact mul_le_mul_left (mul_le_of_le_one_right' (pow_le_one hγ _)) _

end Insert

/-! ### The hard-core case -/

/-- For `γ = 0` the Strauss function is `β ^ n(x)` on the configurations whose distinct points
are more than `R` apart, and `0` on the others. -/
theorem straussDensity_zero_right (β : ℝ≥0) (x : Finset S)
    [Decidable ((x : Set S).Pairwise fun ξ η ↦ R < dist ξ η)] :
    straussDensity β 0 R x =
      if (x : Set S).Pairwise (fun ξ η ↦ R < dist ξ η) then β ^ #x else 0 := by
  rw [straussDensity_def, zero_pow_eq, mul_ite, mul_one, mul_zero]
  exact if_congr closePairs_eq_zero_iff rfl rfl

/-- For `γ = 0`, where the Strauss function is nonzero, its Papangelou intensity at a point
`ξ ∉ x` is `β` if `ξ` is more than `R` from every point of `x`, and `0` otherwise. -/
theorem papangelou_straussDensity_zero_right [DecidableEq S] (hξ : ξ ∉ x)
    (hx : straussDensity β 0 R x ≠ 0) :
    papangelou (straussDensity β 0 R) x ξ = if ∀ η ∈ x, R < dist ξ η then β else 0 := by
  rw [papangelou_straussDensity hξ hx, zero_pow_eq, mul_ite, mul_one, mul_zero]
  refine if_congr ?_ rfl rfl
  rw [card_eq_zero, filter_eq_empty_iff]
  exact forall₂_congr fun η _ ↦ not_le

end TauCeti.Probability

namespace TauCeti

open MeasureTheory Probability

/-- For `γ ≤ 1` the Strauss function has a finite lower integral against the reference law
`poissonConfigLaw μ W`, for every measure `μ` and every window `W`. This theorem does not
establish measurability of the weight. -/
theorem lintegral_straussDensity_poissonConfigLaw_lt_top {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] (μ : Measure S) (W : Set S) (β : ℝ≥0) {γ : ℝ≥0} (R : ℝ) (hγ : γ ≤ 1) :
    ∫⁻ x, (straussDensity β γ R x : ℝ≥0∞) ∂poissonConfigLaw μ W < ∞ := by
  classical
  -- Replace the window by a measurable hull, which leaves the reference law unchanged.
  rw [← poissonConfigLaw_toMeasurable μ W]
  by_cases hW : μ (toMeasurable μ W) = ∞
  · rw [poissonConfigLaw_eq_zero_of_measure_eq_top μ hW, lintegral_zero_measure]
    exact ENNReal.zero_lt_top
  refine lintegral_poissonConfigLaw_lt_top_of_isRuelleStable
    (measurableSet_toMeasurable μ W).nullMeasurableSet ?_
    (isLocallyStable_straussDensity _ β R hγ).isRuelleStable
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 hW)

end TauCeti
