/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Volume estimates on real intervals

Positive volume gives separated samples. Bisection extends a volume estimate
from short subintervals to the starting interval.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {s : Set ℝ} {d : ℕ} {r a b ε : ℝ}

private theorem separated_of_pos (hr : 0 < r)
    (h : ENNReal.ofReal (d * (2 * r)) < volume s) :
    ∃ S : Finset ℝ, S.card = d + 1 ∧ (∀ x ∈ S, x ∈ s) ∧
      (S : Set ℝ).Pairwise fun x y ↦ r ≤ |x - y| := by
  classical
  induction d with
  | zero =>
    have hpos : 0 < volume s := by simpa using h
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hpos.ne'
    exact ⟨{x}, rfl, by simpa, by simp⟩
  | succ d ih =>
    have h' : ENNReal.ofReal (d * (2 * r)) < volume s :=
      lt_of_le_of_lt (ENNReal.ofReal_mono (by push_cast; linarith)) h
    obtain ⟨S, hcard, hs, hsep⟩ := ih h'
    let V := fun y : ℝ ↦ Metric.ball y r
    have hvol : volume (⋃ y ∈ S, V y) ≤ ENNReal.ofReal (↑(d + 1) * (2 * r)) := by
      apply (measure_biUnion_finset_le S V).trans
      have he (y : ℝ) : volume (V y) = ENNReal.ofReal (2 * r) := Real.volume_ball y r
      simp_rw [he]
      rw [Finset.sum_const, hcard, nsmul_eq_mul,
        ENNReal.ofReal_mul (p := ((d + 1 : ℕ) : ℝ)) (by positivity),
        ENNReal.ofReal_natCast]
    have hsub : ¬ s ⊆ ⋃ y ∈ S, V y := fun hh ↦ h.not_ge ((measure_mono hh).trans hvol)
    obtain ⟨x, hx, hx'⟩ := not_subset.mp hsub
    have hdist (y : ℝ) (hy : y ∈ S) : r ≤ |x - y| := by
      by_contra! hlt
      apply hx'
      exact mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr (by rwa [Real.dist_eq])⟩
    have hn : x ∉ S := fun hh ↦ hr.not_ge (by simpa using hdist x hh)
    refine ⟨insert x S, by rw [Finset.card_insert_of_notMem hn, hcard], ?_, ?_⟩
    · simpa only [Finset.forall_mem_insert] using And.intro hx hs
    rw [Finset.coe_insert, Set.pairwise_insert_of_notMem hn]
    refine ⟨hsep, fun y hy ↦ ⟨hdist y hy, ?_⟩⟩
    rw [abs_sub_comm]
    exact hdist y hy

/-- Select `d + 1` distinct points with pairwise distance at least `r`. -/
theorem exists_separated_finset
    (h : ENNReal.ofReal (d * (2 * r)) < volume s) :
    ∃ S : Finset ℝ, S.card = d + 1 ∧ (∀ x ∈ S, x ∈ s) ∧
      (S : Set ℝ).Pairwise fun x y ↦ r ≤ |x - y| := by
  classical
  by_cases hr : 0 < r
  · exact separated_of_pos hr h
  have hi : s.Infinite := fun hf ↦ (ne_of_gt (bot_le.trans_lt h)) (hf.measure_zero volume)
  obtain ⟨S, hs, he⟩ := hi.exists_subset_card_eq (d + 1)
  exact ⟨S, he, fun _ hx ↦ hs hx, fun _ _ _ _ _ ↦ (not_lt.mp hr).trans (abs_nonneg _)⟩

/-- A bisection argument for a set `K`. For each admissible interval, either
the estimate holds or both halves are admissible. Sufficiently short
admissible intervals miss `K`. Then `P a b` implies
`volume (K ∩ Icc a b) ≤ ENNReal.ofReal (ε * (b - a))`. -/
theorem volume_inter_Icc_le_of_bisection (K : Set ℝ) (P : ℝ → ℝ → Prop)
    {η : ℝ} (hη : 0 < η)
    (hshort : ∀ a b, a < b → P a b → b - a < η → K ∩ Icc a b = ∅)
    (hstep : ∀ a b, a < b → P a b →
      ENNReal.ofReal (ε * (b - a)) < volume (K ∩ Icc a b) →
      P a ((a + b) / 2) ∧ P ((a + b) / 2) b)
    (hp : P a b) :
    volume (K ∩ Icc a b) ≤ ENNReal.ofReal (ε * (b - a)) := by
  by_cases hab : a < b
  swap
  · refine (measure_mono inter_subset_right).trans ?_
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (not_lt.mp hab))]
    exact bot_le
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / η)
  have hlen := (div_lt_iff₀ hη).mp hn
  clear hn
  induction n generalizing a b with
  | zero => simp at hlen; linarith
  | succ n ih =>
    by_cases hs : b - a < η
    · rw [hshort a b hab hp hs, measure_empty]
      exact zero_le
    have hn : 1 ≤ (n : ℝ) := by
      have hn : 0 < n := by
        by_contra! hn
        have := Nat.eq_zero_of_le_zero hn
        exact hs (by simpa [this] using hlen)
      exact_mod_cast hn
    rw [Nat.cast_succ, add_mul, one_mul] at hlen
    have hη' : η ≤ n * η := le_mul_of_one_le_left hη.le hn
    let c := (a + b) / 2
    have hac : a < c := by unfold c; linarith
    have hcb : c < b := by unfold c; linarith
    by_contra! hv
    obtain ⟨hl, hr⟩ := hstep a b hab hp hv
    have h₁ := ih hl hac (by linarith)
    have h₂ := ih hr hcb (by linarith)
    apply hv.not_ge
    rw [← Icc_union_Icc_eq_Icc hac.le hcb.le, inter_union_distrib_left]
    apply ((measure_union_le _ _).trans (add_le_add h₁ h₂)).trans
    rcases le_total 0 ε with hε | hε
    · rw [← ENNReal.ofReal_add (mul_nonneg hε (sub_nonneg.mpr hac.le))
        (mul_nonneg hε (sub_nonneg.mpr hcb.le)), ← mul_add, sub_add_sub_cancel']
    · rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hε (sub_nonneg.mpr hac.le)),
        ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hε (sub_nonneg.mpr hcb.le)),
        zero_add]
      exact bot_le

end TauCeti
