/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# Volume estimates on real intervals

A set of volume greater than `ENNReal.ofReal (2 * d * r)` contains `d + 1` points
at pairwise distance at least `r`. Bisection extends a volume estimate from short
subintervals to the starting interval. A positive lower bound on length at
each point suffices for `volume_inter_Icc_le_of_local_bisection`.
The lemma `exists_pos_le_sub_of_continuousAt_of_lt` gives this lower bound
when a continuous function must reach a threshold on the interval.
By `exists_le_of_volume_lt`, a subinterval
of greater volume than the sublevel set contains a point at or above the threshold.

Against Lebesgue measure on `(0, ∞)`, the levels `s` with `ENNReal.ofReal s < a` form a set of
measure `a` (`ENNReal.volume_restrict_Ioi_setOf_ofReal_lt`), for every `a : ℝ≥0∞`; this is the
basic computation behind layer-cake and tail-integral formulas.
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
    exact ⟨{x}, Finset.card_singleton _, by simpa, by simp⟩
  | succ d ih =>
    have h' : ENNReal.ofReal (d * (2 * r)) < volume s :=
      lt_of_le_of_lt (ENNReal.ofReal_mono (by push_cast; linarith)) h
    obtain ⟨S, hcard, hs, hsep⟩ := ih h'
    let V := fun y : ℝ ↦ Metric.ball y r
    have hvol : volume (⋃ y ∈ S, V y) ≤ ENNReal.ofReal (↑(d + 1) * (2 * r)) := by
      apply (measure_biUnion_finset_le S V).trans
      have he (y : ℝ) : volume (V y) = ENNReal.ofReal (2 * r) := Real.volume_ball y r
      simp_rw [he]
      simp [hcard, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity : 0 ≤ (d : ℝ) + 1),
        ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one]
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

/-- If `volume s > d * (2 * r)`, then `s` contains `d + 1` points at pairwise distance
at least `r`. -/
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

private theorem ofReal_mul_sub_add {a b c ε : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    ENNReal.ofReal (ε * (c - a)) + ENNReal.ofReal (ε * (b - c)) =
      ENNReal.ofReal (ε * (b - a)) := by
  have hl := sub_nonneg.mpr hac
  have hr := sub_nonneg.mpr hcb
  rw [ENNReal.ofReal_mul' hl, ENNReal.ofReal_mul' hr, ← mul_add,
    ← ENNReal.ofReal_add hl hr, sub_add_sub_cancel',
    ENNReal.ofReal_mul' (sub_nonneg.mpr (hac.trans hcb))]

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
  | zero => simp only [Nat.cast_zero, zero_mul] at hlen; linarith
  | succ n ih =>
    by_cases hs : b - a < η
    · rw [hshort a b hab hp hs, measure_empty]
      exact zero_le
    have hn : 1 ≤ (n : ℝ) := by
      have hn : 0 < n := Nat.pos_of_ne_zero (by
        rintro rfl
        exact hs (by simpa using hlen))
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
    exact (ofReal_mul_sub_add hac.le hcb.le).le

/-- If `f` is continuous at `t` and `f t < r`, every interval that contains `t`
and a point where `f` reaches `r` has length at least some fixed `η > 0`. -/
theorem exists_pos_le_sub_of_continuousAt_of_lt {f : ℝ → ℝ} {t r : ℝ}
    (hc : ContinuousAt f t) (ht : f t < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ c d : ℝ, t ∈ Icc c d → (∃ u ∈ Icc c d, r ≤ f u) → η ≤ d - c := by
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds (Iio_mem_nhds ht))
  refine ⟨η, hη, ?_⟩
  rintro c d ht' ⟨u, hu, hu'⟩
  by_contra! hlen
  exact hu'.not_gt (hball (Metric.mem_ball.mpr ((Real.dist_le_of_mem_Icc hu ht').trans_lt hlen)))

/-- Suppose admissible intervals through each point of `K` have a positive local
lower bound on length. If both halves of every admissible interval with excess
volume are admissible, `K` occupies at most a fraction `ε` of each admissible interval. -/
theorem volume_inter_Icc_le_of_local_bisection (K : Set ℝ) (P : ℝ → ℝ → Prop)
    (hlocal : ∀ t ∈ K, ∃ η : ℝ, 0 < η ∧
      ∀ c d, c < d → P c d → t ∈ Icc c d → η ≤ d - c)
    (hstep : ∀ c d, c < d → P c d →
      ENNReal.ofReal (ε * (d - c)) < volume (K ∩ Icc c d) →
      P c ((c + d) / 2) ∧ P ((c + d) / 2) d)
    (hp : P a b) :
    volume (K ∩ Icc a b) ≤ ENNReal.ofReal (ε * (b - a)) := by
  let E (n : ℕ) := {t ∈ K | ∀ c d, c < d → P c d → t ∈ Icc c d → 1 / (n + 1 : ℝ) ≤ d - c}
  have hm : Monotone (fun n ↦ E n ∩ Icc a b) := by
    intro m n h t ht
    refine ⟨⟨ht.1.1, fun c d hcd hP ht' ↦ ?_⟩, ht.2⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr h) 1)).trans (ht.1.2 c d hcd hP ht')
  have he : K ∩ Icc a b ⊆ ⋃ n, E n ∩ Icc a b := by
    intro t ht
    obtain ⟨η, hη, h⟩ := hlocal t ht.1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    exact mem_iUnion.mpr ⟨n, ⟨ht.1, fun c d hcd hP ht' ↦
      hn.le.trans (h c d hcd hP ht')⟩, ht.2⟩
  apply (measure_mono he).trans
  rw [hm.measure_iUnion]
  refine iSup_le fun n ↦ TauCeti.volume_inter_Icc_le_of_bisection (E n) P
    (show 0 < 1 / (n + 1 : ℝ) by positivity) ?_ ?_ hp
  · intro c d hcd hP hlen
    exact eq_empty_of_forall_notMem fun t ht ↦ hlen.not_ge (ht.1.2 c d hcd hP ht.2)
  intro c d hcd hP hv
  exact hstep c d hcd hP (hv.trans_le (measure_mono fun _ ht ↦ ⟨ht.1.1, ht.2⟩))

/-- A function reaches `r` on each subinterval of greater volume than its sublevel set. -/
theorem exists_le_of_volume_lt {f : ℝ → ℝ} {c d : ℝ}
    (hv : volume {t ∈ Icc a b | f t < r} < ENNReal.ofReal (d - c))
    (hsub : Icc c d ⊆ Icc a b) : ∃ t ∈ Icc c d, r ≤ f t := by
  by_contra! hsmall
  rw [← Real.volume_Icc] at hv
  exact hv.not_ge (measure_mono fun t ht ↦ ⟨hsub ht, hsmall t ht⟩)

end TauCeti

/-- Against Lebesgue measure on `(0, ∞)`, the set of levels `s` with `ofReal s < a` has measure
`a`. -/
theorem ENNReal.volume_restrict_Ioi_setOf_ofReal_lt (a : ℝ≥0∞) :
    volume.restrict (Ioi (0 : ℝ)) {s : ℝ | ENNReal.ofReal s < a} = a := by
  rw [Measure.restrict_apply (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  · have hset : {s : ℝ | ENNReal.ofReal s < a} ∩ Ioi 0 = Ioo 0 a.toReal := by
      ext s
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨hs, h0⟩
        exact ⟨h0, (ENNReal.ofReal_lt_iff_lt_toReal h0.le ha).1 hs⟩
      · rintro ⟨h0, hs⟩
        exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h0.le ha).2 hs, h0⟩
    rw [hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]
