/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Stability
public import TauCeti.Probability.PointProcess.Finite.Strauss.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Multiscale processes

The *multiscale function* with activity `β`, interaction parameters `γ₀, …, γₖ` and change points
`R₀ < R₁ < ⋯ < R_{k+1}` is

`h x = β ^ n(x) * ∏ᵢ γᵢ ^ sᵢ(x)`

on the finite subsets `x` of a space with a distance, where `n(x)` is the number of points of `x`
and `sᵢ(x)` the number of pairs of points of `x` at a distance in `(Rᵢ, Rᵢ₊₁]`; here `β, γᵢ ≥ 0`
and `0 ^ 0 = 1`. In a metric space with `R₀ ≤ 0`, one interaction parameter gives the Strauss
function, and `γ₀ = 0` forbids pairs at distance at most `R₁` (a hard core).

Adding a point to a configuration does not decrease any pair count and increases it by at most
the number of points, so the multiscale function is locally stable with bound `β` when every
`γᵢ ≤ 1`, and with bound `β ∏_{i ≠ 0} max(1, γᵢ) ^ (n₀ - 1)` when `γ₀ ≤ 1` and the
configurations where it is nonzero have at most `n₀` points. In a metric space with a hard core,
these configurations have their points more than `R₁` apart, so a window of compact closure
gives such a bound `n₀`.

## Main definitions

* `TauCeti.Probability.pairsIn a b x`: the number of pairs of points of `x` at a distance in
  `(a, b]`.
* `TauCeti.Probability.multiscaleDensity β γ R`: the multiscale function.

## Main results

* `TauCeti.Probability.closePairs_min_add_pairsIn`: in a pseudometric space, the pairs at a
  distance in `(a, b]` together with those at distance at most `min a b` are the pairs at distance
  at most `b`; in a metric space with `a ≤ 0`, `TauCeti.Probability.pairsIn_of_nonpos` identifies
  `pairsIn a b` with `TauCeti.Probability.closePairs b`.
* `TauCeti.Probability.multiscaleDensity_eq_straussDensity`: in a metric space with `R₀ ≤ 0`, the
  multiscale function with one interaction parameter is the Strauss function with range `R₁`.
* `TauCeti.Probability.pairsIn_insert`: in a pseudometric space, adding a point `ξ ∉ x` adds one
  pair for every point of `x` at a distance in `(a, b]` from `ξ`;
  `TauCeti.Probability.multiscaleDensity_insert` is the resulting multiplicative update of the
  multiscale function. For any distance, `TauCeti.Probability.pairsIn_insert_le` bounds the
  increase by the number of points.
* `TauCeti.Probability.isLocallyStable_multiscaleDensity`: if every `γᵢ ≤ 1`, the multiscale
  function is locally stable with the constant bound `β`, on every window.
* `TauCeti.Probability.isLocallyStable_multiscaleDensity_of_card_le`: if `γ₀ ≤ 1` and the
  configurations in `W` where the function is nonzero have at most `n₀` points, it is locally
  stable on `W` with the constant bound `β ∏_{i ≠ 0} max(1, γᵢ) ^ (n₀ - 1)`.
* `TauCeti.Probability.exists_card_le_of_multiscaleDensity_ne_zero`: in a metric space, if
  `γ₀ = 0`, `R₀ ≤ 0 < R₁` and the window `W` is totally bounded, the configurations in `W` where
  the multiscale function is nonzero have a bounded number of points `n₀`.
* `TauCeti.Probability.multiscale_isLocallyStable`: the two cases of local stability together.

The insertion formulas adapt `TauCeti.Probability.closePairs_insert` and
`TauCeti.Probability.straussDensity_insert` from `Finite/Strauss/Basic.lean`. The pair count
proof applies the Strauss insertion formula at two radii.

## References

* J. Møller, R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Example 6.2 and (6.16)–(6.17).
* M. N. M. van Lieshout, *Markov Point Processes and Their Applications*, Imperial College
  Press, 2000, Example 4.6, p. 124.
-/

public section

open Finset
open scoped NNReal

namespace TauCeti.Probability

/-! ### Pairs at a distance in an interval -/

section Dist

variable {S : Type*} [Dist S] {a b : ℝ} {x y : Finset S}

open Classical in
/-- The number of pairs of points of `x` at a distance in `(a, b]`: the number of two-point
subsets of `x` any two distinct points of which are at a distance in `(a, b]`, in both orders.
In a pseudometric space it is the number of unordered pairs of distinct points at a distance in
`(a, b]`. -/
noncomputable def pairsIn (a b : ℝ) (x : Finset S) : ℕ :=
  #{y ∈ x.powersetCard 2 | ((y : Finset S) : Set S).Pairwise fun u v ↦ a < dist u v ∧ dist u v ≤ b}

open Classical in
theorem pairsIn_def (a b : ℝ) (x : Finset S) : pairsIn a b x =
    #{y ∈ x.powersetCard 2 |
      ((y : Finset S) : Set S).Pairwise fun u v ↦ a < dist u v ∧ dist u v ≤ b} :=
  (rfl)

/-- A configuration with at most one point has no pair. -/
theorem pairsIn_of_card_le_one (a b : ℝ) (hx : #x ≤ 1) : pairsIn a b x = 0 := by
  rw [pairsIn_def, powersetCard_eq_empty.2 (by omega), filter_empty, card_empty]

@[simp]
theorem pairsIn_empty (a b : ℝ) : pairsIn a b (∅ : Finset S) = 0 :=
  pairsIn_of_card_le_one a b (by simp)

@[simp]
theorem pairsIn_singleton (a b : ℝ) (ξ : S) : pairsIn a b {ξ} = 0 :=
  pairsIn_of_card_le_one a b (by simp)

/-- The number of pairs at a distance in `(a, b]` is monotone in the configuration. -/
theorem pairsIn_mono (a b : ℝ) (hyx : y ⊆ x) : pairsIn a b y ≤ pairsIn a b x := by
  classical
  exact card_le_card (filter_subset_filter _ (powersetCard_mono hyx))

/-- Adding a point to a configuration adds at most one pair at a distance in `(a, b]` for every
point of the configuration. -/
theorem pairsIn_insert_le [DecidableEq S] (a b : ℝ) (ξ : S) (x : Finset S) :
    pairsIn a b (insert ξ x) ≤ pairsIn a b x + #x := by
  classical
  by_cases hξ : ξ ∈ x
  · rw [insert_eq_of_mem hξ]
    omega
  rw [pairsIn_def, pairsIn_def, powersetCard_succ_insert hξ, filter_union]
  refine (card_union_le _ _).trans (add_le_add le_rfl ?_)
  exact (card_filter_le _ _).trans (card_image_le.trans (by simp))

/-! ### The multiscale function -/

variable {k : ℕ} {β : ℝ≥0} {γ : Fin (k + 1) → ℝ≥0} {R : Fin (k + 2) → ℝ}

/-- The multiscale function `β ^ n(x) * ∏ᵢ γᵢ ^ sᵢ(x)`, where `n(x)` is the number of points of
the configuration `x` and `sᵢ(x) = pairsIn (R i) (R (i + 1)) x` counts the pairs at a distance in
`(Rᵢ, Rᵢ₊₁]`. The convention is `0 ^ 0 = 1`. -/
noncomputable def multiscaleDensity (β : ℝ≥0) (γ : Fin (k + 1) → ℝ≥0) (R : Fin (k + 2) → ℝ)
    (x : Finset S) : ℝ≥0 :=
  β ^ #x * ∏ i, γ i ^ pairsIn (R i.castSucc) (R i.succ) x

theorem multiscaleDensity_def (β : ℝ≥0) (γ : Fin (k + 1) → ℝ≥0) (R : Fin (k + 2) → ℝ)
    (x : Finset S) : multiscaleDensity β γ R x =
      β ^ #x * ∏ i, γ i ^ pairsIn (R i.castSucc) (R i.succ) x :=
  (rfl)

@[simp]
theorem multiscaleDensity_empty (β : ℝ≥0) (γ : Fin (k + 1) → ℝ≥0) (R : Fin (k + 2) → ℝ) :
    multiscaleDensity β γ R (∅ : Finset S) = 1 := by
  simp [multiscaleDensity_def]

@[simp]
theorem multiscaleDensity_singleton (β : ℝ≥0) (γ : Fin (k + 1) → ℝ≥0) (R : Fin (k + 2) → ℝ)
    (ξ : S) : multiscaleDensity β γ R {ξ} = β := by
  simp [multiscaleDensity_def]

/-- The multiscale function is nonzero exactly when a nonempty configuration has nonzero
activity and every interval with zero interaction parameter contains no pair distance. -/
theorem multiscaleDensity_ne_zero_iff :
    multiscaleDensity β γ R x ≠ 0 ↔ (β ≠ 0 ∨ x = ∅) ∧
      ∀ i, γ i ≠ 0 ∨ pairsIn (R i.castSucc) (R i.succ) x = 0 := by
  simp only [multiscaleDensity_def, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const,
    ne_eq, pow_eq_zero_iff', card_eq_zero, not_and_or, not_not]

/-- **Local stability, inhibition**: if every `γᵢ ≤ 1`, the multiscale function is locally stable
with the constant bound `β`, on every window. -/
theorem isLocallyStable_multiscaleDensity [DecidableEq S] (W : Set S) (β : ℝ≥0)
    (hγ : ∀ i, γ i ≤ 1) :
    IsLocallyStable W (fun _ ↦ β) (multiscaleDensity β γ R) := by
  refine isLocallyStable_def.2 fun x _ ξ _ hξ ↦ ?_
  -- Adding a point does not decrease any pair count.
  calc multiscaleDensity β γ R (insert ξ x)
      ≤ β ^ #(insert ξ x) * ∏ i, γ i ^ pairsIn (R i.castSucc) (R i.succ) x := by
        rw [multiscaleDensity_def]
        gcongr _ * ∏ i, ?_ with i
        exact pow_le_pow_of_le_one zero_le (hγ i) (pairsIn_mono _ _ (subset_insert ξ x))
    _ = β * multiscaleDensity β γ R x := by
        rw [multiscaleDensity_def, card_insert_of_notMem hξ, pow_succ]
        ring

private lemma pow_pairsIn_insert_le [DecidableEq S] {α : Type*} [MonoidWithZero α]
    [LinearOrder α] [ZeroLEOneClass α] [PosMulMono α] {c : α} (hc : 0 ≤ c)
    (a b : ℝ) (ξ : S) {d : ℕ} (hx : #x ≤ d) :
    c ^ pairsIn a b (insert ξ x) ≤ c ^ pairsIn a b x * max 1 c ^ d := by
  rcases le_total c 1 with h | h
  · exact (pow_le_pow_of_le_one hc h (pairsIn_mono a b (subset_insert ξ x))).trans
      (le_mul_of_one_le_right (pow_nonneg hc _) (one_le_pow₀ (le_max_left _ _)))
  · rw [max_eq_right h, ← pow_add]
    exact pow_le_pow_right₀ h ((pairsIn_insert_le a b ξ x).trans (add_le_add le_rfl hx))

/-- **Local stability with a bounded number of points**: if `γ₀ ≤ 1` and the configurations in
`W` where the multiscale function is nonzero have at most `n₀` points, the multiscale function is
locally stable on `W` with the constant bound `β ∏_{i ≠ 0} max(1, γᵢ) ^ (n₀ - 1)`. -/
theorem isLocallyStable_multiscaleDensity_of_card_le [DecidableEq S] (W : Set S) (β : ℝ≥0)
    (hγ0 : γ 0 ≤ 1) {n₀ : ℕ}
    (hn₀ : ∀ x : Finset S, (x : Set S) ⊆ W → multiscaleDensity β γ R x ≠ 0 → #x ≤ n₀) :
    IsLocallyStable W (fun _ ↦ β * ∏ i ∈ univ.erase 0, max 1 (γ i) ^ (n₀ - 1))
      (multiscaleDensity β γ R) := by
  refine isLocallyStable_def.2 fun x hxW ξ hξW hξ ↦ ?_
  by_cases h0 : multiscaleDensity β γ R (insert ξ x) = 0
  · rw [h0]
    exact zero_le
  -- A configuration with a point added still has at most `n₀` points.
  have hcard : #x ≤ n₀ - 1 := by
    have h := hn₀ _ (by simpa [Set.insert_subset_iff] using ⟨hξW, hxW⟩) h0
    rw [card_insert_of_notMem hξ] at h
    omega
  -- Each pair count grows by at most `#x ≤ n₀ - 1`.
  calc multiscaleDensity β γ R (insert ξ x)
      ≤ β ^ #(insert ξ x) * (γ 0 ^ pairsIn (R (Fin.castSucc 0)) (R (Fin.succ 0)) x *
          ∏ i ∈ univ.erase 0, (γ i ^ pairsIn (R i.castSucc) (R i.succ) x *
            max 1 (γ i) ^ (n₀ - 1))) := by
        rw [multiscaleDensity_def, ← mul_prod_erase univ _ (mem_univ 0)]
        gcongr _ * (?_ * ∏ i ∈ _, ?_) with i
        · exact pow_le_pow_of_le_one zero_le hγ0 (pairsIn_mono _ _ (subset_insert ξ x))
        · exact pow_pairsIn_insert_le zero_le _ _ ξ hcard
    _ = (β * ∏ i ∈ univ.erase 0, max 1 (γ i) ^ (n₀ - 1)) * multiscaleDensity β γ R x := by
        rw [multiscaleDensity_def, card_insert_of_notMem hξ, pow_succ, prod_mul_distrib,
          ← mul_prod_erase univ (fun i ↦ γ i ^ pairsIn (R i.castSucc) (R i.succ) x) (mem_univ 0)]
        ring

end Dist

/-! ### Insertion in a pseudometric space -/

section PseudoMetric

variable {S : Type*} [PseudoMetricSpace S] {a b : ℝ} {x : Finset S} {ξ : S}
variable {k : ℕ} {γ : Fin (k + 1) → ℝ≥0} {R : Fin (k + 2) → ℝ}

/-- The pairs at distance at most `b` are those at distance at most `min a b` and those at a
distance in `(a, b]`: `pairsIn a b` is the difference of two close pair counts. -/
theorem closePairs_min_add_pairsIn (a b : ℝ) (x : Finset S) :
    closePairs (min a b) x + pairsIn a b x = closePairs b x := by
  classical
  let P (r : ℝ) (y : Finset S) := IsClique (fun u v ↦ dist u v ≤ r) y
  have hp (r : ℝ) (u v : S) : P r {u, v} ↔ dist u v ≤ r := by
    simp only [P, isClique_insert, isClique_singleton, mem_singleton, forall_eq,
      dist_self, dist_comm v u]
    grind [dist_nonneg]
  rw [closePairs_def, pairsIn_def, closePairs_def]
  refine Eq.trans ?_ (card_filter_add_card_filter_not (s := (x.powersetCard 2).filter (P b)) (P a))
  simp only [filter_filter]
  congr 2
  · apply filter_congr
    intro y hy
    obtain ⟨u, v, -, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hy).2
    exact (hp _ u v).trans (by rw [le_min_iff, hp, hp, and_comm])
  · apply filter_congr
    intro y hy
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hy).2
    rw [coe_pair, Set.pairwise_pair, hp, hp]
    simp [huv, dist_comm v u, and_comm]

/-- Adding a point `ξ ∉ x` to a configuration adds one pair at a distance in `(a, b]` for every
point of `x` at a distance in `(a, b]` from `ξ`. -/
theorem pairsIn_insert [DecidableEq S] (a b : ℝ) (hξ : ξ ∉ x) :
    pairsIn a b (insert ξ x) = pairsIn a b x + #{η ∈ x | a < dist ξ η ∧ dist ξ η ≤ b} := by
  have h := closePairs_min_add_pairsIn a b (insert ξ x)
  rw [closePairs_insert _ hξ, closePairs_insert _ hξ, ← closePairs_min_add_pairsIn a b x] at h
  have split := card_filter_add_card_filter_not (s := x.filter fun η ↦ dist ξ η ≤ b)
    (fun η ↦ dist ξ η ≤ a)
  have hmin : x.filter (fun η ↦ dist ξ η ≤ b ∧ dist ξ η ≤ a) =
      x.filter (fun η ↦ dist ξ η ≤ min a b) := filter_congr (by grind)
  have hinterval : x.filter (fun η ↦ dist ξ η ≤ b ∧ ¬dist ξ η ≤ a) =
      x.filter (fun η ↦ a < dist ξ η ∧ dist ξ η ≤ b) := filter_congr (by grind)
  rw [filter_filter, filter_filter, hmin, hinterval] at split
  omega

/-- A configuration has no pair at a distance in `(a, b]` exactly when the distance of any two
distinct points lies outside `(a, b]`. -/
theorem pairsIn_eq_zero_iff :
    pairsIn a b x = 0 ↔ (x : Set S).Pairwise fun u v ↦ ¬(a < dist u v ∧ dist u v ≤ b) := by
  classical
  have : Std.Symm (α := S) (fun u v ↦ ¬(a < dist u v ∧ dist u v ≤ b)) :=
    ⟨fun u v h ↦ by rwa [dist_comm]⟩
  induction x using Finset.induction_on with
  | empty => simp
  | @insert ξ x hξ ih =>
    rw [pairsIn_insert a b hξ, Nat.add_eq_zero_iff, card_eq_zero, filter_eq_empty_iff,
      coe_insert, Set.pairwise_insert_of_symm_of_notMem (by simpa using hξ)]
    exact and_congr ih Iff.rfl

/-- Adding a point `ξ ∉ x` multiplies the multiscale function by
`β * ∏ᵢ γᵢ ^ #{η ∈ x | Rᵢ < dist ξ η ≤ Rᵢ₊₁}`. -/
theorem multiscaleDensity_insert [DecidableEq S] (β : ℝ≥0) (γ : Fin (k + 1) → ℝ≥0)
    (R : Fin (k + 2) → ℝ) (hξ : ξ ∉ x) :
    multiscaleDensity β γ R (insert ξ x) =
      β * (∏ i, γ i ^ #{η ∈ x | R i.castSucc < dist ξ η ∧ dist ξ η ≤ R i.succ}) *
        multiscaleDensity β γ R x := by
  simp only [multiscaleDensity_def, card_insert_of_notMem hξ, pairsIn_insert _ _ hξ, pow_succ,
    pow_add, prod_mul_distrib]
  ring

end PseudoMetric

/-! ### The Strauss function and a hard core in a metric space -/

section Metric

variable {S : Type*} [MetricSpace S] {k : ℕ} {β : ℝ≥0} {γ : Fin (k + 1) → ℝ≥0}
  {R : Fin (k + 2) → ℝ}

/-- In a metric space, for `a ≤ 0`, the pairs at a distance in `(a, b]` are the pairs at distance
at most `b`, since distinct points are at a positive distance. -/
theorem pairsIn_of_nonpos {a : ℝ} (ha : a ≤ 0) (b : ℝ) (x : Finset S) :
    pairsIn a b x = closePairs b x := by
  have h : closePairs (min a b) x = 0 := closePairs_eq_zero_iff.2 fun u _ v _ huv ↦
    (min_le_left a b).trans_lt (ha.trans_lt (dist_pos.2 huv))
  rw [← closePairs_min_add_pairsIn a b x, h, zero_add]

/-- In a metric space, the multiscale function with one interaction parameter `γ₀` and change
points `R₀ ≤ 0` and `R₁` is the Strauss function with interaction parameter `γ₀` and range
`R₁`. -/
theorem multiscaleDensity_eq_straussDensity (β : ℝ≥0) (γ : Fin 1 → ℝ≥0) {R : Fin 2 → ℝ}
    (hR0 : R 0 ≤ 0) (x : Finset S) :
    multiscaleDensity β γ R x = straussDensity β (γ 0) (R 1) x := by
  simp [multiscaleDensity_def, straussDensity_def, pairsIn_of_nonpos hR0]

/-- The number of points is bounded where the multiscale function is nonzero: in a metric space,
if `γ₀ = 0` and `R₀ ≤ 0 < R₁`, the distinct points of a configuration with nonzero multiscale
function are more than `R₁` apart, so a totally bounded window `W` contains a bound `n₀` on the
number of points of such configurations. -/
theorem exists_card_le_of_multiscaleDensity_ne_zero {W : Set S}
    (hW : TotallyBounded W) (hγ0 : γ 0 = 0) (hR0 : R 0 ≤ 0) (hR1 : 0 < R 1) :
    ∃ n₀ : ℕ, ∀ x : Finset S, (x : Set S) ⊆ W → multiscaleDensity β γ R x ≠ 0 → #x ≤ n₀ := by
  obtain ⟨ε, hεR⟩ : ∃ ε : ℝ≥0, (ε : ℝ) = R 1 / 2 :=
    ⟨(R 1 / 2).toNNReal, Real.coe_toNNReal _ (by positivity)⟩
  have hε : 0 < ε := by
    rw [← NNReal.coe_pos, hεR]
    positivity
  obtain ⟨t, -, ht, hcover⟩ := Metric.exists_finite_isCover_of_totallyBounded
    (ε := ε) hε.ne' hW
  refine ⟨#ht.toFinset, fun x hxW hx ↦ ?_⟩
  have h0 : pairsIn (R 0) (R 1) x = 0 := by
    simpa [hγ0] using (multiscaleDensity_ne_zero_iff.1 hx).2 0
  have hsep : Metric.IsSeparated (↑(2 * ε : ℝ≥0)) (x : Set S) := by
    intro u hu v hv huv
    have h := pairsIn_eq_zero_iff.1 h0 hu hv huv
    have hd : R 1 < dist u v := lt_of_not_ge fun hle ↦ h ⟨hR0.trans_lt (dist_pos.2 huv), hle⟩
    apply (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (edist_ne_top u v)).mp
    simpa [← dist_edist, hεR, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hd
  have bound := (hsep.encard_le_packingNumber hxW).trans
    ((Metric.packingNumber_two_mul_le_externalCoveringNumber ε W).trans
      hcover.externalCoveringNumber_le_encard)
  simpa [ht.encard_eq_coe_toFinset_card] using bound

/-- **Local stability of the multiscale function**: if every `γᵢ ≤ 1`, it is locally stable with
the constant bound `β`; if `γ₀ = 0`, `0 = R₀ < R₁ < ⋯` and the window `W` has compact closure,
there is a bound `n₀` on the number of points of the configurations in `W` where it is nonzero,
and it is locally stable on `W` with the constant bound `β ∏_{i ≠ 0} max(1, γᵢ) ^ (n₀ - 1)`. -/
theorem multiscale_isLocallyStable [DecidableEq S] {W : Set S} (β : ℝ≥0)
    (γ : Fin (k + 1) → ℝ≥0) (hR0 : R 0 = 0) (hR : StrictMono R) :
    ((∀ i, γ i ≤ 1) → IsLocallyStable W (fun _ ↦ β) (multiscaleDensity β γ R)) ∧
      (γ 0 = 0 → IsCompact (closure W) →
        ∃ n₀ : ℕ, (∀ x : Finset S, (x : Set S) ⊆ W → multiscaleDensity β γ R x ≠ 0 →
            #x ≤ n₀) ∧
          IsLocallyStable W (fun _ ↦ β * ∏ i ∈ univ.erase 0, max 1 (γ i) ^ (n₀ - 1))
            (multiscaleDensity β γ R)) := by
  refine ⟨isLocallyStable_multiscaleDensity W β, fun hγ0 hW ↦ ?_⟩
  have hR1 : 0 < R 1 := hR0 ▸ hR Fin.zero_lt_one
  obtain ⟨n₀, hn₀⟩ := exists_card_le_of_multiscaleDensity_ne_zero (β := β)
    (hW.totallyBounded.subset subset_closure) hγ0 hR0.le hR1
  exact ⟨n₀, hn₀, isLocallyStable_multiscaleDensity_of_card_le W β (hγ0 ▸ zero_le_one) hn₀⟩

end Metric

end TauCeti.Probability
