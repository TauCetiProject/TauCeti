/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Stability
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Multiscale processes

The *multiscale function* with activity `β`, interaction parameters `γ₀, …, γₖ` and change points
`R₀ < R₁ < ⋯ < R_{k+1}` is

`h x = β ^ n(x) * ∏ᵢ γᵢ ^ sᵢ(x)`

on the finite subsets `x` of a space with a distance, where `n(x)` is the number of points of `x`
and `sᵢ(x)` the number of pairs of points of `x` at a distance in `(Rᵢ, Rᵢ₊₁]`; here `β, γᵢ ≥ 0`
and `0 ^ 0 = 1`. With one interaction parameter it is the Strauss function, and `γ₀ = 0` makes
the pairs closer than `R₁` forbidden (a hard core).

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
  have key (c : ℝ≥0) {m n d : ℕ} (hmn : m ≤ n) (hnd : n ≤ m + d) :
      c ^ n ≤ c ^ m * max 1 c ^ d := by
    rcases le_total c 1 with hc | hc
    · exact (pow_le_pow_of_le_one zero_le hc hmn).trans
        (le_mul_of_one_le_right zero_le (one_le_pow₀ (le_max_left _ _)))
    · rw [max_eq_right hc, ← pow_add]
      exact pow_le_pow_right₀ hc hnd
  have hs (i : Fin (k + 1)) := pairsIn_mono (R i.castSucc) (R i.succ) (subset_insert ξ x)
  have hs' (i : Fin (k + 1)) := (pairsIn_insert_le (R i.castSucc) (R i.succ) ξ x).trans
    (add_le_add le_rfl hcard)
  calc multiscaleDensity β γ R (insert ξ x)
      ≤ β ^ #(insert ξ x) * (γ 0 ^ pairsIn (R (Fin.castSucc 0)) (R (Fin.succ 0)) x *
          ∏ i ∈ univ.erase 0, (γ i ^ pairsIn (R i.castSucc) (R i.succ) x *
            max 1 (γ i) ^ (n₀ - 1))) := by
        rw [multiscaleDensity_def, ← mul_prod_erase univ _ (mem_univ 0)]
        gcongr _ * (?_ * ∏ i ∈ _, ?_) with i
        · exact pow_le_pow_of_le_one zero_le hγ0 (hs 0)
        · exact key _ (hs i) (hs' i)
    _ = (β * ∏ i ∈ univ.erase 0, max 1 (γ i) ^ (n₀ - 1)) * multiscaleDensity β γ R x := by
        rw [multiscaleDensity_def, card_insert_of_notMem hξ, pow_succ, prod_mul_distrib,
          ← mul_prod_erase univ (fun i ↦ γ i ^ pairsIn (R i.castSucc) (R i.succ) x) (mem_univ 0)]
        ring

end Dist

/-! ### Insertion in a pseudometric space -/

section PseudoMetric

variable {S : Type*} [PseudoMetricSpace S] {a b : ℝ} {x : Finset S} {ξ : S}
variable {k : ℕ} {γ : Fin (k + 1) → ℝ≥0} {R : Fin (k + 2) → ℝ}

/-- A two-point set `{u, v}` with `u ≠ v` has its points at a distance in `(a, b]`, in both
orders, exactly when `a < dist u v ≤ b`. -/
private theorem pairwise_pair_iff [DecidableEq S] {u v : S} (huv : u ≠ v) :
    (((({u, v} : Finset S)) : Set S).Pairwise fun w w' ↦ a < dist w w' ∧ dist w w' ≤ b) ↔
      a < dist u v ∧ dist u v ≤ b := by
  rw [coe_pair, Set.pairwise_pair]
  exact ⟨fun h ↦ (h huv).1, fun h _ ↦ ⟨h, by rwa [dist_comm]⟩⟩

/-- A configuration has no pair at a distance in `(a, b]` exactly when the distance of any two
distinct points lies outside `(a, b]`. -/
theorem pairsIn_eq_zero_iff :
    pairsIn a b x = 0 ↔ (x : Set S).Pairwise fun u v ↦ ¬(a < dist u v ∧ dist u v ≤ b) := by
  classical
  rw [pairsIn_def, card_eq_zero, filter_eq_empty_iff]
  refine ⟨fun h u hu v hv huv hd ↦ ?_, fun h y hy hd ↦ ?_⟩
  · exact h (mem_powersetCard.2 ⟨insert_subset hu (singleton_subset_iff.2 hv), card_pair huv⟩)
      ((pairwise_pair_iff huv).2 hd)
  · obtain ⟨hyx, hy2⟩ := mem_powersetCard.1 hy
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hy2
    exact h (hyx (by simp)) (hyx (by simp)) huv ((pairwise_pair_iff huv).1 hd)

/-- Adding a point `ξ ∉ x` to a configuration adds one pair at a distance in `(a, b]` for every
point of `x` at a distance in `(a, b]` from `ξ`. -/
theorem pairsIn_insert [DecidableEq S] (a b : ℝ) (hξ : ξ ∉ x) :
    pairsIn a b (insert ξ x) = pairsIn a b x + #{η ∈ x | a < dist ξ η ∧ dist ξ η ≤ b} := by
  classical
  rw [pairsIn_def, pairsIn_def, powersetCard_succ_insert hξ, filter_union,
    card_union_of_disjoint]
  · congr 1
    refine (card_bij (fun η _ ↦ {ξ, η}) (fun η hη ↦ ?_) (fun η hη η' hη' h ↦ ?_)
      fun y hy ↦ ?_).symm
    · have hne : ξ ≠ η := fun h ↦ hξ (h ▸ (mem_filter.1 hη).1)
      rw [mem_filter] at hη ⊢
      exact ⟨mem_image.2 ⟨{η}, by simpa using hη.1, rfl⟩, (pairwise_pair_iff hne).2 hη.2⟩
    · have hne : η ≠ ξ := fun h ↦ hξ (h ▸ (mem_filter.1 hη).1)
      have : η ∈ ({ξ, η'} : Finset S) := h ▸ by simp
      simpa [hne] using this
    · obtain ⟨hy, hd⟩ := mem_filter.1 hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      obtain ⟨hzx, hz1⟩ := mem_powersetCard.1 hz
      obtain ⟨η, rfl⟩ := card_eq_one.1 hz1
      have hne : ξ ≠ η := fun h ↦ hξ (h ▸ hzx (mem_singleton_self η))
      exact ⟨η, mem_filter.2 ⟨hzx (mem_singleton_self η), (pairwise_pair_iff hne).1 hd⟩, rfl⟩
  · refine disjoint_filter_filter (disjoint_left.2 fun y hy hy' ↦ ?_)
    obtain ⟨z, -, rfl⟩ := mem_image.1 hy'
    exact hξ ((mem_powersetCard.1 hy).1 (mem_insert_self ξ z))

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

/-! ### A hard core in a metric space -/

section Metric

variable {S : Type*} [MetricSpace S] {k : ℕ} {β : ℝ≥0} {γ : Fin (k + 1) → ℝ≥0}
  {R : Fin (k + 2) → ℝ}

/-- The number of points is bounded where the multiscale function is nonzero: in a metric space,
if `γ₀ = 0` and `R₀ ≤ 0 < R₁`, the distinct points of a configuration with nonzero multiscale
function are more than `R₁` apart, so a totally bounded window `W` contains a bound `n₀` on the
number of points of such configurations. -/
theorem exists_card_le_of_multiscaleDensity_ne_zero {W : Set S}
    (hW : TotallyBounded W) (hγ0 : γ 0 = 0) (hR0 : R 0 ≤ 0) (hR1 : 0 < R 1) :
    ∃ n₀ : ℕ, ∀ x : Finset S, (x : Set S) ⊆ W → multiscaleDensity β γ R x ≠ 0 → #x ≤ n₀ := by
  classical
  obtain ⟨t, ht, hWt⟩ := Metric.totallyBounded_iff.1 hW (R 1 / 2) (by positivity)
  refine ⟨#ht.toFinset, fun x hxW hx ↦ ?_⟩
  -- The pairs closer than `R₁` are forbidden.
  have hsep : (x : Set S).Pairwise fun u v ↦ R 1 < dist u v := by
    have h0 : pairsIn (R 0) (R 1) x = 0 := by
      rw [multiscaleDensity_def, mul_ne_zero_iff, prod_ne_zero_iff] at hx
      have := hx.2 0 (mem_univ 0)
      simp only [hγ0, Fin.castSucc_zero, Fin.succ_zero_eq_one, ne_eq, pow_eq_zero_iff',
        true_and, not_not] at this
      exact this
    intro u hu v hv huv
    have h := pairsIn_eq_zero_iff.1 h0 hu hv huv
    exact lt_of_not_ge fun hle ↦ h ⟨hR0.trans_lt (dist_pos.2 huv), hle⟩
  -- Each point lies in a ball of radius `R₁ / 2` around a point of `t`, at most one per ball.
  choose c hct hcb using fun u : x ↦ Set.mem_iUnion₂.1 (hWt (hxW u.property))
  rw [← card_attach]
  refine card_le_card_of_injOn c (fun u _ ↦ ht.mem_toFinset.2 (hct u)) fun u _ v _ huv ↦ ?_
  by_contra hne
  have hlt : dist (u : S) v < R 1 := by
    calc dist (u : S) v ≤ dist (u : S) (c u) + dist (v : S) (c v) := by
          rw [huv]
          exact dist_triangle_right _ _ _
      _ < R 1 / 2 + R 1 / 2 := add_lt_add (hcb u) (hcb v)
      _ = R 1 := add_halves _
  exact (hsep u.property v.property (Subtype.coe_injective.ne hne)).not_gt hlt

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
