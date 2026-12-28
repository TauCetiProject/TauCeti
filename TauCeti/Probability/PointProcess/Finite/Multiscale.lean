/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Strauss.Basic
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
these configurations have their points more than `R₁` apart. When `R₁ > 0`, a window with compact
closure therefore gives such a bound `n₀`.

## Main definitions

* `TauCeti.Probability.multiscaleDensity β γ R`: the multiscale function.

## Main results

* `TauCeti.Probability.multiscaleDensity_eq_straussDensity`: in a metric space with `R₀ ≤ 0`, the
  multiscale function with one interaction parameter is the Strauss function with range `R₁`.
* `TauCeti.Probability.multiscaleDensity_insert`: in a pseudometric space, adding a point
  `ξ ∉ x` multiplies the multiscale function by `β ∏ᵢ γᵢ ^ #{η ∈ x | Rᵢ < dist ξ η ≤ Rᵢ₊₁}`.
* `TauCeti.Probability.isLocallyStable_multiscaleDensity`: if every `γᵢ ≤ 1`, the multiscale
  function is locally stable with the constant bound `β`, on every window.
* `TauCeti.Probability.isLocallyStable_multiscaleDensity_of_card_le`: if `γ₀ ≤ 1` and the
  configurations in `W` where the function is nonzero have at most `n₀` points, it is locally
  stable on `W` with the constant bound `β ∏_{i ≠ 0} max(1, γᵢ) ^ (n₀ - 1)`.
* `TauCeti.Probability.exists_card_le_of_multiscaleDensity_ne_zero`: in a metric space, if
  `γ₀ = 0`, `R₀ ≤ 0 < R₁` and the window `W` is totally bounded, the configurations in `W` where
  the multiscale function is nonzero have a bounded number of points `n₀`.
* `TauCeti.Probability.multiscale_isLocallyStable`: the two cases of local stability together.

The pair counts `TauCeti.Probability.pairsIn` and their insertion formula are in
`Finite/PairCounts.lean`. The insertion formula for the multiscale function adapts
`TauCeti.Probability.straussDensity_insert` from `Finite/Strauss/Basic.lean`.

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

/-! ### The multiscale function -/

section Dist

variable {S : Type*} [Dist S] {x : Finset S}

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

/-- The multiscale function is nonzero exactly when the activity `β` is nonzero or the
configuration is empty, and for every `i` with `γᵢ = 0` the pair count `sᵢ(x)` of the interval
`(Rᵢ, Rᵢ₊₁]` is zero. In particular the empty configuration has nonzero multiscale function, also
for `β = 0`. -/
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

variable {S : Type*} [PseudoMetricSpace S] {x : Finset S} {ξ : S} {k : ℕ}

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
  let ε : ℝ≥0 := ⟨R 1 / 2, by positivity⟩
  have hε : 0 < ε := NNReal.coe_pos.mp (half_pos hR1)
  obtain ⟨t, -, ht, hcover⟩ := Metric.exists_finite_isCover_of_totallyBounded
    (ε := ε) hε.ne' hW
  refine ⟨#ht.toFinset, fun x hxW hx ↦ ?_⟩
  have h0 : pairsIn (R 0) (R 1) x = 0 := by
    simpa [hγ0] using (multiscaleDensity_ne_zero_iff.1 hx).2 0
  have hsep : Metric.IsSeparated (↑(2 * ε : ℝ≥0)) (x : Set S) := by
    intro u hu v hv huv
    have h := pairsIn_eq_zero_iff.1 h0 hu hv huv
    have hd : R 1 < dist u v := lt_of_not_ge fun hle ↦ h ⟨hR0.trans_lt (dist_pos.2 huv), hle⟩
    have hd' : (↑(2 * ε : ℝ≥0) : ℝ) < dist u v := by
      have hεR : (ε : ℝ) = R 1 / 2 := rfl
      push_cast [hεR]
      linarith
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_pos.2 huv)).2 hd'
  have bound := (hsep.encard_le_packingNumber hxW).trans
    ((Metric.packingNumber_two_mul_le_externalCoveringNumber ε W).trans
      hcover.externalCoveringNumber_le_encard)
  simpa [ht.encard_eq_coe_toFinset_card] using bound

/-- **Local stability of the multiscale function**, for change points with `R₀ = 0` and `R`
strictly increasing, which both conclusions assume. First, if every `γᵢ ≤ 1`, it is locally
stable with the constant bound `β`. Second, if `γ₀ = 0` and the window `W` has compact closure,
there is a bound `n₀` on the number of points of the configurations in `W` where it is nonzero,
and it is locally stable on `W` with the constant bound `β ∏_{i ≠ 0} max(1, γᵢ) ^ (n₀ - 1)`.
The first case holds for arbitrary change points: `isLocallyStable_multiscaleDensity`. -/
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
