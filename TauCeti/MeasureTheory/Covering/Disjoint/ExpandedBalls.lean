/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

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

private theorem exists_small_ball_inside {E : Type*} [PseudoMetricSpace E]
    {c : ℕ → E} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) {x : E} {U : Set E} (hU : IsOpen U)
    (hx : x ∈ U) (hf : ∃ᶠ n in atTop, x ∈ closedBall (c n) (r n)) (G : ℕ) :
    ∃ n, G ≤ n ∧ x ∈ closedBall (c n) (r n) ∧ closedBall (c n) (r n) ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  have hm : 0 < ε / 2 := half_pos hε
  obtain ⟨n, hn, hG, hs⟩ :=
    (hf.and_eventually ((eventually_ge_atTop G).and (hr.eventually (gt_mem_nhds hm)))).exists
  refine ⟨n, hG, hn, fun y hy ↦ ?_⟩
  have h₁ := mem_closedBall.mp hn
  have h₂ := mem_closedBall.mp hy
  rw [dist_comm x (c n)] at h₁
  exact hsub (mem_ball.mpr (by linarith [dist_triangle y (c n) x]))

private theorem exists_finite_inside {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) {c : ℕ → E} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (U : Set E) (hU : IsOpen U) (G : ℕ)
    (hf : ∀ᵐ x ∂μ, x ∈ U → ∃ᶠ n in atTop, x ∈ closedBall (c n) (r n))
    (hpos : μ U ≠ 0) (hfin : μ U ≠ ∞) :
    ∃ t : Finset ℕ, (∀ n ∈ t, G ≤ n ∧ closedBall (c n) (r n) ⊆ U) ∧
      μ U / 2 < μ (⋃ n ∈ t, closedBall (c n) (r n)) := by
  classical
  let t (N : ℕ) := (Finset.range N).filter
    (fun n ↦ G ≤ n ∧ closedBall (c n) (r n) ⊆ U)
  let partialUnion (N : ℕ) := ⋃ n ∈ t N, closedBall (c n) (r n)
  have hmono : Monotone partialUnion := by
    intro N M h x hx
    obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_filter.mpr
      ⟨Finset.range_mono h (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩, hx⟩
  have hae : U ≤ᵐ[μ] ⋃ N, partialUnion N := by
    filter_upwards [hf] with x h hx
    obtain ⟨n, hG, hin, hsub⟩ := exists_small_ball_inside hr hU hx (h hx) G
    exact Set.mem_iUnion.mpr ⟨n+1, Set.mem_iUnion₂.mpr
      ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hG, hsub⟩, hin⟩⟩
  have hl := (ENNReal.half_lt_self hpos hfin).trans_le (measure_mono_ae hae)
  rw [hmono.measure_iUnion] at hl
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp hl
  exact ⟨t N, fun n hn ↦ (Finset.mem_filter.mp hn).2, hN⟩

/-- In a finite-dimensional real normed space with Haar measure, finite pairwise disjoint
closed balls beyond any cutoff capture at least the fraction `1 / (2 * 4 ^ dim)` of the
open parent set, assuming it has finite measure. The centers and expanded radii may be arbitrary. -/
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
  obtain ⟨t, ht, hmass⟩ := exists_finite_inside μ hr U hU G ha hzero hfin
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
