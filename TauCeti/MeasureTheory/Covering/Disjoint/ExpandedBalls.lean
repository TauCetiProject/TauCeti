/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.LiminfLimsup
public import TauCeti.MeasureTheory.Covering.FiniteApproximation

/-!
# Finite disjoint expanded balls

A sequence of shrinking closed balls whose limsup covers almost every point
of an open set of finite measure admits a finite disjoint subfamily inside it at
any index cutoff. The measure fraction is uniform in the parent and cutoff.

## References

* V. Beresnevich and S. Velani, *A Mass Transference Principle and the
  Duffin–Schaeffer conjecture for Hausdorff measures*, Annals of Mathematics
  **164** (2006), Lemma 5.
-/

public section

open Set Filter Metric MeasureTheory MeasureTheory.Measure Finset
open scoped Topology ENNReal

namespace MeasureTheory

/-- In a finite-dimensional real normed space with Haar measure, finite pairwise disjoint
closed balls beyond any cutoff capture at least the fraction `1 / (2 * 4 ^ dim)` of the
open parent set `U` of finite measure. The radii must tend to zero and the limsup must cover
almost every point of `U`. No further conditions on the centers or radii are required. -/
theorem exists_finset_disjoint_closedBall_of_limsup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {c : ℕ → E} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (U : Set E) (hU : IsOpen U) (hfin : μ U ≠ ∞) (G : ℕ)
    (hf : ∀ᵐ x ∂μ, x ∈ U → x ∈ limsup (fun n ↦ closedBall (c n) (r n)) atTop) :
    ∃ s : Finset ℕ, (∀ n ∈ s, G ≤ n ∧ closedBall (c n) (r n) ⊆ U) ∧
      (s : Set ℕ).PairwiseDisjoint (fun n ↦ closedBall (c n) (r n)) ∧
      μ U / 2 / 4 ^ Module.finrank ℝ E ≤ μ (⋃ n ∈ s, closedBall (c n) (r n)) := by
  classical
  by_cases hzero : μ U = 0
  · exact ⟨∅, by simp, by simp, by simp [hzero]⟩
  have ha : ∀ᵐ x ∂μ, x ∈ U → ∃ᶠ n in atTop, x ∈ closedBall (c n) (r n) := by
    filter_upwards [hf] with x h hx
    exact mem_limsup_iff_frequently_mem.mp (h hx)
  obtain ⟨t, ht, hmass⟩ :=
    exists_finset_closedBall_half_lt_of_frequently_mem μ hr U hU G ha hzero hfin
  obtain ⟨v, hvt, hd, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (t : Set ℕ) c r (t.sup' (by
      by_contra! h
      simp [h] at hmass) r) (fun n hn ↦ Finset.le_sup' r hn) 4 (by norm_num)
  have hfinite := t.finite_toSet.subset hvt
  let s := hfinite.toFinset
  have hs : (s : Set ℕ) = v := hfinite.coe_toFinset
  refine ⟨s, fun n hn ↦ ht n (hvt (by simpa only [← hs, Finset.mem_coe] using hn)), hs ▸ hd, ?_⟩
  have hcover : (⋃ n ∈ t, closedBall (c n) (r n)) ⊆ ⋃ n ∈ s, closedBall (c n) (4*r n) := by
    intro x hx
    obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨j, hj, hj'⟩ := hc n hn
    exact Set.mem_iUnion₂.mpr ⟨j, by simpa only [← hs, Finset.mem_coe] using hj, hj' hx⟩
  have hscale (n : ℕ) : μ (closedBall (c n) (4*r n)) =
      (4 : ℝ≥0∞) ^ Module.finrank ℝ E * μ (closedBall (c n) (r n)) := by
    rw [addHaar_closedBall_mul_of_pos μ _ (by norm_num : (0 : ℝ) < 4)]
    rw [addHaar_closedBall_center μ (c n)]
    norm_num
  have hsum := (hmass.le.trans (measure_mono hcover)).trans (measure_biUnion_finset_le _ _)
  simp_rw [hscale] at hsum
  rw [← Finset.mul_sum,
    ← measure_biUnion_finset (hs ▸ hd) (fun _ _ ↦ measurableSet_closedBall)] at hsum
  exact (ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (by finiteness))).mpr
    (by simpa [mul_comm] using hsum)

end MeasureTheory
