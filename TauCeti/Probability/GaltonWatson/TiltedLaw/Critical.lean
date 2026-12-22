/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.ConditionedTree
public import TauCeti.Probability.GaltonWatson.TiltedLaw.Mean
import TauCeti.Analysis.Analytic.ENNRealSeries

/-!
# The critical tilt of a weight sequence

Let `w : ℕ → ℝ≥0∞` be weights with `w_0 ≠ 0` and `w_k ≠ 0` for some `k ≥ 2`, and let
`Φ(t) = ∑ w_k t^k`. The tilted laws `TauCeti.Probability.tiltedLaw w t`, with mass
`w_k t^k / Φ(t)` at `k`, for `t ≠ 0` with `Φ(t) < ∞`, all have the same size-conditioned
Bienaymé–Galton–Watson (BGW) trees, namely the simply generated trees of `w`. This file proves that
one of them is critical, that is, has mean one, exactly when the supremum of their means is at least
one, and that the critical parameter `τ` is then unique (Janson, Theorem 7.1 (i)). The simply
generated trees of `w` are then the size-conditioned trees of a critical offspring law, to which
limit theorems for conditioned critical BGW trees apply.

For finite weights, the supremum `⨆ t, (tiltedLaw w t).offspringMean` is Janson's `ν(w)`. Let `ρ` be
the radius of convergence of `Φ`. The supremum is the one over `t < ρ`, by
`TauCeti.Probability.iSup_offspringMean_tiltedLaw_eq_iSup_lt_radius`. When `ρ > 0` it is the limit
of the means as `t ↑ ρ`, by `TauCeti.Probability.tendsto_offspringMean_tiltedLaw_nhdsLT_radius`.
When `ρ = 0` it is zero, by `TauCeti.Probability.iSup_offspringMean_tiltedLaw_eq_zero_iff`.

## Main results

* `TauCeti.Probability.exists_offspringMean_tiltedLaw_eq_one_iff`: a critical tilt exists exactly
  when `1 ≤ ⨆ t, (tiltedLaw w t).offspringMean`.
* `TauCeti.Probability.existsUnique_offspringMean_tiltedLaw_eq_one`: it is then unique.
* `TauCeti.Probability.existsUnique_mem_Ioc_offspringMean_tiltedLaw_eq_one`: for finite weights,
  the critical parameter `τ` lies in `(0, ρ]`, with `ρ` the radius of convergence of `Φ`, and
  `0 < Φ(τ) < ∞`.
* `TauCeti.Probability.sizeConditionedLaw_tiltedLaw_of_offspringMean_ne_zero`: a tilted law of
  nonzero mean, in particular the critical one, is a probability measure, and its size-conditioned
  trees are the simply generated trees of `w`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Lemma 3.1, p. 8, Remark 4.3, p. 12, and Theorem 7.1,
  p. 20.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {w : ℕ → ℝ≥0∞}

/-- If `w` charges some `k ≥ 2` and the supremum of the means of its tilted laws is one, then the
supremum is attained. -/
private theorem exists_offspringMean_tiltedLaw_eq_one_of_iSup_eq {k : ℕ} (hk : 2 ≤ k)
    (hwk : w k ≠ 0) (h : ⨆ t, (tiltedLaw w t).offspringMean = 1) :
    ∃ t, (tiltedLaw w t).offspringMean = 1 := by
  -- `T` is the radius of convergence of `Φ`
  set T := sSup {t : ℝ≥0∞ | ∑' j, w j * t ^ j ≠ ∞}
  have hle {t : ℝ≥0∞} (ht : ∑' j, w j * t ^ j ≠ ∞) : t ≤ T := le_sSup ht
  have hlt (t : ℝ≥0∞) (ht : t < T) : ∑' j, w j * t ^ j ≠ ∞ := by
    obtain ⟨u, hu, htu⟩ := lt_sSup_iff.1 ht
    exact ne_top_of_le_ne_top hu (ENNReal.monotone_tsum_mul_pow w htu.le)
  by_cases hT : ∑' j, w j * T ^ j = ∞
  · exfalso
    rcases eq_or_ne T 0 with hT0 | hT0
    · -- no tilted law has a positive mean
      refine one_ne_zero (α := ℝ≥0∞) (h ▸ ENNReal.iSup_eq_zero.2 fun t ↦ ?_)
      by_contra hne
      obtain ⟨ht0, -, ht⟩ := ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero hne
      exact ht0 (nonpos_iff_eq_zero.1 (hT0 ▸ hle ht))
    rcases eq_or_ne T ∞ with hTtop | hTtop
    · -- the supremum of the means is at least `k`
      rw [iSup_offspringMean_tiltedLaw_eq_iSup fun t ht ↦ hlt t (hTtop ▸ ht.lt_top)] at h
      have : (k : ℝ≥0∞) ≤ 1 := h ▸ le_iSup₂ (f := fun (j : ℕ) (_ : w j ≠ 0) ↦ (j : ℝ≥0∞)) k hwk
      have : k ≤ 1 := by exact_mod_cast this
      lia
    · simp [iSup_offspringMean_tiltedLaw_eq_top hT0 hTtop hlt hT] at h
  · -- the largest mean is the one at `T`
    exact ⟨T, (offspringMean_tiltedLaw_eq_iSup_of_isGreatest ⟨hT, fun _ ht ↦ hle ht⟩).trans h⟩

/-- **Existence of the critical tilt.** If `w_0 ≠ 0` and `w_k ≠ 0` for some `k ≥ 2`, then some
tilted law of `w` has mean one exactly when the supremum of the means of the tilted laws is at
least one. -/
theorem exists_offspringMean_tiltedLaw_eq_one_iff (h0 : w 0 ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    (hwk : w k ≠ 0) :
    (∃ τ, (tiltedLaw w τ).offspringMean = 1) ↔ 1 ≤ ⨆ t, (tiltedLaw w t).offspringMean := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ hτ ▸ le_iSup (fun t ↦ (tiltedLaw w t).offspringMean) τ, fun h ↦ ?_⟩
  rcases h.eq_or_lt with h | h
  · exact exists_offspringMean_tiltedLaw_eq_one_of_iSup_eq hk hwk h.symm
  · exact exists_offspringMean_tiltedLaw_eq h0 h

/-- If `w_0 ≠ 0`, `w_k ≠ 0` for some `k ≥ 2`, and the supremum of the means of the tilted laws of
`w` is at least one, then exactly one tilted law of `w` has mean one. -/
theorem existsUnique_offspringMean_tiltedLaw_eq_one (h0 : w 0 ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    (hwk : w k ≠ 0) (h : 1 ≤ ⨆ t, (tiltedLaw w t).offspringMean) :
    ∃! τ, (tiltedLaw w τ).offspringMean = 1 := by
  obtain ⟨τ, hτ⟩ := (exists_offspringMean_tiltedLaw_eq_one_iff h0 hk hwk).2 h
  exact ⟨τ, hτ, fun s hs ↦ eq_of_offspringMean_tiltedLaw_eq (by lia : 0 ≠ k) h0 hwk
    (hs.trans hτ.symm) (by simp [hs])⟩

/-- **The critical tilt** (Janson, Theorem 7.1 (i)). Let `w` be finite weights with `w_0 ≠ 0` and
`w_k ≠ 0` for some `k ≥ 2`, and let `ρ` be the radius of convergence of `Φ(t) = ∑ w_k t^k`. If the
supremum of the means of the tilted laws of `w` is at least one, there is a unique `τ ∈ (0, ρ]`
with `0 < Φ(τ) < ∞` at which the tilted law has mean one. -/
theorem existsUnique_mem_Ioc_offspringMean_tiltedLaw_eq_one {w : ℕ → ℝ≥0}
    (h0 : w 0 ≠ 0) {k : ℕ} (hk : 2 ≤ k) (hwk : w k ≠ 0)
    (h : 1 ≤ ⨆ t, (tiltedLaw (fun j ↦ w j) t).offspringMean) :
    ∃! τ : ℝ≥0∞, τ ∈ Ioc 0 (FormalMultilinearSeries.ofScalars ℝ fun j ↦ (w j : ℝ)).radius ∧
      ∑' j, (w j : ℝ≥0∞) * τ ^ j ∈ Ioo 0 ∞ ∧ (tiltedLaw (fun j ↦ w j) τ).offspringMean = 1 := by
  obtain ⟨τ, hτ, huniq⟩ := existsUnique_offspringMean_tiltedLaw_eq_one
    (ENNReal.coe_ne_zero.2 h0) hk (ENNReal.coe_ne_zero.2 hwk) h
  obtain ⟨hτ0, hΦ0, hΦ⟩ := ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero
    (hτ.trans_ne one_ne_zero)
  exact ⟨τ, ⟨⟨hτ0.bot_lt, ENNReal.le_radius_of_tsum_coe_mul_pow_ne_top hΦ⟩,
    ⟨hΦ0.bot_lt, hΦ.lt_top⟩, hτ⟩, fun s hs ↦ huniq s hs.2.2⟩

/-- A tilted law of `w` of nonzero mean, in particular a critical one, is a probability measure, and
its size-conditioned trees are the simply generated trees of `w` (Janson, Remark 4.3). -/
theorem sizeConditionedLaw_tiltedLaw_of_offspringMean_ne_zero {τ : ℝ≥0∞}
    (h : (tiltedLaw w τ).offspringMean ≠ 0) (n : ℕ) :
    IsProbabilityMeasure (tiltedLaw w τ) ∧
      (tiltedLaw w τ).sizeConditionedLaw n = PlaneTree.simplyGeneratedLaw w n := by
  obtain ⟨hτ, hΦ0, hΦ⟩ := ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero h
  exact ⟨(sizeConditionedLaw_tiltedLaw w hτ hΦ0 hΦ n).1,
    (sizeConditionedLaw_tiltedLaw w hτ hΦ0 hΦ n).2.1⟩

end TauCeti.Probability
