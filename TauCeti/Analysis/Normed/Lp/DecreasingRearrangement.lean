/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Topology.Order.DecreasingRearrangement
-- Proof-only: powers as mixtures of hinges.
import TauCeti.MeasureTheory.Integral.LayerCake
-- Proof-only: hinge and power sums of countable families through threshold counts.
import TauCeti.MeasureTheory.Integral.LayerCake.Tsum

/-!
# The decreasing rearrangement in `ℓᵖ`

For a real family `f : ι → ℝ` bounded above, the decreasing rearrangement
`TauCeti.decreasingRearrangement f : ℕ → ℝ` lists the positive values of `f` in nonincreasing
order with multiplicities, padded by zeros; it is identically zero for a family that is not
bounded above. For a countable index type `ι`, this file shows that rearrangement is a contraction
for every `ℓᵖ` distance with `1 ≤ p < ∞`,

`∑ₙ |f*ₙ - g*ₙ| ^ p ≤ ∑ᵢ |fᵢ - gᵢ| ^ p`,

with no boundedness, summability or sign hypothesis. On any index type, rearrangement preserves
the sums `∑ᵢ (fᵢ⁺) ^ p` for every `0 < p` when `f` is bounded above, and in particular it maps
`ℓᵖ` to `ℓᵖ` for every `p`. These are the facts that let a countable family of sizes, such as
the fragments of a fragmentation, be observed as a ranked sequence in `ℓᵖ` with control of
distances.

The proof is by level sets. The hinge cost `∑ᵢ (fᵢ - gᵢ - r)⁺` is the integral over the levels `a`
of the number of indices with `gᵢ ≤ a < a + r < fᵢ`, a difference of two strict superlevel sets.
Rearranging turns these superlevel sets into nested initial segments of the same sizes
(`TauCeti.encard_sdiff_setOf_lt_decreasingRearrangement_le`), so every hinge cost decreases
(`TauCeti.tsum_ofReal_sub_sub_decreasingRearrangement_le`). The power `|x - y| ^ p` is a mixture
of the two hinges `(x - y - r)⁺` and `(y - x - r)⁺` over the thresholds `r > 0`, which gives the
contraction. The same level-set counts and the layer-cake formula give the equality of power sums.
For a family that is not bounded above the rearrangement is identically zero, and the distance
to a family that is bounded above has infinite power sum.

## Main results

* `TauCeti.tsum_ofReal_sub_sub_decreasingRearrangement_le`: rearrangement decreases every hinge
  cost `∑ᵢ (fᵢ - gᵢ - r)⁺` with `0 ≤ r`, provided `g` is bounded above.
* `TauCeti.tsum_edist_rpow_decreasingRearrangement_le`: the `ℓᵖ` contraction, `1 ≤ p`.
* `TauCeti.tsum_ofReal_rpow_decreasingRearrangement`: equality of the power sums of the positive
  parts, `0 < p`.
* `Memℓp.decreasingRearrangement`: rearrangement preserves membership in `ℓᵖ`, for every
  `p ∈ [0, ∞]`.

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics **14**, AMS,
  2001, Theorem 3.5, whose proof for functions by hinges and level sets is followed here for
  sequences.
* M. Ullrich, *Lean Function Spaces*, `ApproximationSpaces/Sequences/Rearrangement.lean`,
  <https://github.com/mario-ullrich/Lean-FunctionSpaces>, has a related formal power-sum identity
  for nonnegative null families, `tsum_ofReal_rpow_decreasingRearrangement`; the proof here does
  not follow it.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- **Rearrangement decreases hinge costs.** For a nonnegative threshold `r` and a family `g`
bounded above, the hinge cost `∑ (f - g - r)⁺` can only decrease when both families are replaced
by their decreasing rearrangements. -/
theorem tsum_ofReal_sub_sub_decreasingRearrangement_le {ι : Type*} [Countable ι] {f g : ι → ℝ}
    (hg : BddAbove (range g)) {r : ℝ} (hr : 0 ≤ r) :
    ∑' n, ENNReal.ofReal (decreasingRearrangement f n - decreasingRearrangement g n - r) ≤
      ∑' i, ENNReal.ofReal (f i - g i - r) := by
  rw [tsum_ofReal_sub_sub_eq_lintegral_encard, tsum_ofReal_sub_sub_eq_lintegral_encard]
  refine lintegral_mono fun a ↦ ?_
  rcases lt_or_ge (a + r) 0 with ha | ha
  · -- Below zero every rearranged term of `g` exceeds the level `a`.
    have huniv : {n | a < decreasingRearrangement g n} = univ :=
      eq_univ_of_forall fun n ↦ (by linarith : a < 0).trans_le (decreasingRearrangement_nonneg n)
    simp [huniv]
  · exact ENat.toENNReal_le.2 <| encard_sdiff_setOf_lt_decreasingRearrangement_le hg ha a

/-- The distance from a family that is not bounded above to one that is has infinite power sum. -/
private theorem tsum_edist_rpow_eq_top {ι : Type*} {f g : ι → ℝ} (hf : ¬ BddAbove (range f))
    (hg : BddAbove (range g)) {p : ℝ} (hp : 0 < p) : ∑' i, edist (f i) (g i) ^ p = ∞ := by
  obtain ⟨G, hG⟩ := hg
  -- Infinitely many entries of `f` exceed every bound on `g` by at least one.
  set S := {i | G + 1 ≤ f i}
  have hS : S.Infinite := by
    refine fun hfin ↦ hf (((hfin.image f).bddAbove.union (bddAbove_Iic (a := G + 1))).mono ?_)
    rintro _ ⟨i, rfl⟩
    by_cases hi : G + 1 ≤ f i
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (not_le.1 hi).le
  have hone (i : S) : 1 ≤ edist (f i) (g i) ^ p := by
    refine ENNReal.one_le_rpow ?_ hp
    have hgi : g i ≤ G := hG ⟨i, rfl⟩
    have hfi : G + 1 ≤ f i := i.property
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((by linarith : (1 : ℝ) ≤ f i - g i).trans (le_abs_self _))
  refine top_le_iff.1 ?_
  calc (∞ : ℝ≥0∞) = ∑' _ : S, 1 := by rw [ENNReal.tsum_set_one, hS.encard_eq]; rfl
    _ ≤ ∑' i : S, edist (f i) (g i) ^ p := tsum_le_tsum hone
    _ ≤ ∑' i, edist (f i) (g i) ^ p :=
      tsum_comp_le_tsum_of_injective Subtype.val_injective fun i ↦ edist (f i) (g i) ^ p

/-- The `ℓᵖ` contraction for two families bounded above. -/
private theorem tsum_edist_rpow_decreasingRearrangement_le_of_bddAbove {ι : Type*} [Countable ι]
    {f g : ι → ℝ} (hf : BddAbove (range f)) (hg : BddAbove (range g)) {p : ℝ} (hp : 1 ≤ p) :
    ∑' n, edist (decreasingRearrangement f n) (decreasingRearrangement g n) ^ p ≤
      ∑' i, edist (f i) (g i) ^ p := by
  rcases hp.eq_or_lt with rfl | hp
  · -- The distance is the sum of the two hinges at the threshold zero.
    have hsplit (x y : ℝ) :
        edist x y ^ (1 : ℝ) = ENNReal.ofReal (y - x - 0) + ENNReal.ofReal (x - y - 0) := by
      rw [ENNReal.rpow_one, ofReal_sub_sub_add_ofReal_sub_sub le_rfl, sub_zero, edist_dist,
        Real.dist_eq]
    simp_rw [hsplit, tsum_add]
    exact add_le_add (tsum_ofReal_sub_sub_decreasingRearrangement_le hf le_rfl)
      (tsum_ofReal_sub_sub_decreasingRearrangement_le hg le_rfl)
  -- Write the power as a mixture of the two hinges, each of which contracts.
  simp_rw [edist_rpow_eq_lintegral hp]
  rw [← lintegral_tsum (fun _ ↦ by fun_prop), ← lintegral_tsum (fun _ ↦ by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_add, tsum_add]
  gcongr
  exacts [tsum_ofReal_sub_sub_decreasingRearrangement_le hf hr.le,
    tsum_ofReal_sub_sub_decreasingRearrangement_le hg hr.le]

/-- **Rearrangement is an `ℓᵖ` contraction.** For a countable index type and `1 ≤ p`, the
`p`-th power sum of the distances between the decreasing rearrangements of two real families is
at most that between the families. No boundedness, summability or sign hypothesis is needed: both
sides may be infinite. -/
theorem tsum_edist_rpow_decreasingRearrangement_le {ι : Type*} [Countable ι] (f g : ι → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    ∑' n, edist (decreasingRearrangement f n) (decreasingRearrangement g n) ^ p ≤
      ∑' i, edist (f i) (g i) ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  by_cases hf : BddAbove (range f) <;> by_cases hg : BddAbove (range g)
  · exact tsum_edist_rpow_decreasingRearrangement_le_of_bddAbove hf hg hp
  · simp_rw [edist_comm (f _), edist_comm (decreasingRearrangement f _)]
    rw [tsum_edist_rpow_eq_top hg hf hp₀]
    exact le_top
  · rw [tsum_edist_rpow_eq_top hf hg hp₀]
    exact le_top
  · simp [decreasingRearrangement_eq_zero_of_not_bddAbove hf,
      decreasingRearrangement_eq_zero_of_not_bddAbove hg, ENNReal.zero_rpow_of_pos hp₀]

/-- **Rearrangement preserves power sums.** For a family bounded above and `0 < p`, the
decreasing rearrangement has the same `p`-th power sum of positive parts as the family, including
repeated values. -/
theorem tsum_ofReal_rpow_decreasingRearrangement {ι : Type*} {f : ι → ℝ}
    (hf : BddAbove (range f)) {p : ℝ} (hp : 0 < p) :
    ∑' n, ENNReal.ofReal (decreasingRearrangement f n) ^ p = ∑' i, ENNReal.ofReal (f i) ^ p := by
  rw [tsum_ofReal_rpow_eq_lintegral_encard _ hp, tsum_ofReal_rpow_eq_lintegral_encard _ hp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [encard_setOf_lt_decreasingRearrangement hf ht.le]

/-- **Rearrangement preserves `ℓᵖ`.** The decreasing rearrangement of a real family in `ℓᵖ` is
in `ℓᵖ`, for every `p ∈ [0, ∞]`. -/
theorem _root_.Memℓp.decreasingRearrangement {ι : Type*} {f : ι → ℝ} {p : ℝ≥0∞}
    (hf : Memℓp f p) : Memℓp (TauCeti.decreasingRearrangement f) p := by
  -- Every family in `ℓᵖ` is bounded.
  obtain ⟨C, hC⟩ := memℓp_infty_iff.1 (hf.of_exponent_ge le_top)
  have hfC (i : ι) : f i ≤ max C 0 :=
    (Real.le_norm_self _).trans ((hC ⟨i, rfl⟩).trans (le_max_left _ _))
  rcases p.trichotomy with rfl | rfl | hp
  · -- Finitely many entries are positive, hence finitely many rearranged terms.
    rw [memℓp_zero_iff] at hf ⊢
    have hpos : {i | 0 < f i}.Finite := hf.subset fun i hi ↦ ne_of_gt hi
    refine ((setOf_lt_decreasingRearrangement le_rfl hpos) ▸ finite_Iio _).subset fun n hn ↦ ?_
    exact lt_of_le_of_ne (decreasingRearrangement_nonneg n) (Ne.symm hn)
  · -- A bound on the entries bounds the rearrangement.
    refine memℓp_infty_iff.2 ⟨max C 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (decreasingRearrangement_nonneg n)]
    exact decreasingRearrangement_le_of_card_le (le_max_right _ _) (s := ∅) (Nat.zero_le _)
      fun i _ ↦ hfC i
  · -- Compare the power sums in `ℝ≥0∞`.
    rw [memℓp_gen_iff hp] at hf ⊢
    have hbdd : BddAbove (range f) := ⟨max C 0, by rintro _ ⟨i, rfl⟩; exact hfC i⟩
    have hfin : ∑' n, ENNReal.ofReal (TauCeti.decreasingRearrangement f n) ^ p.toReal ≠ ∞ := by
      rw [tsum_ofReal_rpow_decreasingRearrangement hbdd hp]
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' i, ‖f i‖ ^ p.toReal)) ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) hf]
      refine tsum_le_tsum fun i ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Real.le_norm_self _)) hp.le
    refine (ENNReal.summable_toReal hfin).congr fun n ↦ ?_
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (decreasingRearrangement_nonneg n),
      Real.norm_of_nonneg (decreasingRearrangement_nonneg n)]

end TauCeti
