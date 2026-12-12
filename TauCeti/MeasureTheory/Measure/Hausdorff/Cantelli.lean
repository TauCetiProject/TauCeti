/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# A Hausdorff–Cantelli covering criterion

A point in infinitely many levels belongs to the union of every tail. Flattening
the tail into one countable cover gives a diameter bound tending to zero and a
cost bounded by the corresponding series tail.
-/

public section

open Metric Set Filter MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {ι : ℕ → Type*} [∀ n, Countable (ι n)]

/-- If the diameters at level `n` are bounded by `r n → 0` and the sum of all
diameter costs is finite, the limsup of the level unions is null for `mkMetric m`.
No measurability of the covering sets or regularity of the gauge is needed. -/
theorem mkMetric_limsup_iUnion_eq_zero {m : ℝ≥0∞ → ℝ≥0∞} {r : ℕ → ℝ≥0∞}
    {t : ∀ n, ι n → Set X} (hr : Tendsto r atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, ∀ i, ediam (t n i) ≤ r n)
    (hs : ∑' n, ∑' i, m (ediam (t n i)) ≠ ∞) :
    mkMetric m (limsup (fun n ↦ ⋃ i, t n i) atTop) = 0 := by
  let R (N : ℕ) := ⨆ n ≥ N, r n
  have hR : Tendsto R atTop (𝓝 0) := by
    have ha : Antitone R := by
      intro N M h
      exact iSup₂_le fun n hn ↦ le_iSup₂_of_le n (h.trans hn) le_rfl
    have he : (⨅ N, R N) = 0 := by
      simpa only [limsup_eq_iInf_iSup_of_nat, R] using hr.limsup_eq
    exact he ▸ tendsto_atTop_iInf ha
  let T (N : ℕ) (j : Σ n, ι (n + N)) := t (j.1 + N) j.2
  have hT : ∀ᶠ N in atTop, ∀ j, ediam (T N j) ≤ R N := by
    obtain ⟨N₀, h⟩ := eventually_atTop.1 hd
    filter_upwards [eventually_ge_atTop N₀] with N hN j
    have hn := Nat.le_add_left N j.1
    exact (h _ (hN.trans hn) j.2).trans (le_iSup₂_of_le _ hn le_rfl)
  have hc : ∀ᶠ N in atTop, limsup (fun n ↦ ⋃ i, t n i) atTop ⊆ ⋃ j, T N j := by
    refine Eventually.of_forall fun N x hx ↦ ?_
    obtain ⟨n, hn, hx⟩ := frequently_atTop.1 (mem_limsup_iff_frequently_mem.1 hx) N
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨⟨k, i⟩, hi⟩
  refine nonpos_iff_eq_zero.1 ((mkMetric_le_liminf_tsum _ R hR T hT hc m).trans ?_)
  simp only [tsum_sigma', T]
  exact (ENNReal.tendsto_sum_nat_add _ hs).liminf_eq.le

/-- For finite families of balls of a common radius at each level, it suffices to sum
the number of balls times the gauge of twice the radius. -/
theorem mkMetric_limsup_iUnion_closedEBall_eq_zero {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    {m : ℝ≥0∞ → ℝ≥0∞} (hm : Monotone m) {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (c : ∀ n, κ n → X) (hs : ∑' n, Fintype.card (κ n) * m (2 * r n) ≠ ∞) :
    mkMetric m (limsup (fun n ↦ ⋃ i, closedEBall (c n i) (r n)) atTop) = 0 := by
  have h : Tendsto (fun n ↦ 2 * r n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := 2) hr (Or.inr (by simp))
  refine mkMetric_limsup_iUnion_eq_zero h
    (Eventually.of_forall fun _ _ ↦ ediam_closedEBall_le) (ne_top_of_le_ne_top hs ?_)
  refine tsum_le_tsum fun n ↦ ?_
  simpa only [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
    (tsum_le_tsum fun i : κ n ↦ hm (ediam_closedEBall_le (x := c n i) (r := r n)))

end MeasureTheory.Measure
