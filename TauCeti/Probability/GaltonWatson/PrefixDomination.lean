/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.ConditionedTree.Basic
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.GaltonWatson.TailBounds
import TauCeti.Probability.ProductMeasure

/-!
# Prefixes of the size-conditioned tree have bounded density

Let `ν` be a critical offspring law of finite variance and let `x 0, x 1, …` be independent of law
`ν`. The walk `S` with steps `x i - 1` codes the Bienaymé–Galton–Watson (BGW) tree in depth-first
order, and the tree has `n` vertices when `S` first equals `-1` at time `n`. So the depth-first word
of the tree conditioned to have `n` vertices is a prefix of `x` conditioned on this event
(`MeasureTheory.Measure.sizeConditionedLaw_degrees_mem`). For `ν` other than `δ₁` and `k` of order
`n`, the density of the first `k` letters with respect to independent letters is not bounded
uniformly in `n`. This file compares it with the law of `x` conditioned on `S ≥ 0` before time `n`,
that is, on the tree having at least `n` vertices. For an event `A` on the first `k` letters,

`(n - k) P(A | |T| = n) ≤ C n P(A | |T| ≥ n)`,

with a constant `C` that does not depend on `n`, `k` or `A`. In particular, for every `a < 1`, the
density of the first `a n` letters is bounded uniformly in `n`, and events on these letters whose
probability tends to `0` when conditioning on at least `n` vertices also have probability tending to
`0` when conditioning on exactly `n`.

The proof reads the first `k` letters and then applies to the trees that remain to be read the
bound `m P(|F_r| = m) ≤ C P(|F_r| ≥ m)` for forests. As this bound is uniform in the number `r` of
trees, the value of `S` at time `k` need not be restricted to a window of order `√n`, as is done in
the reference.

## Main results

* `MeasureTheory.Measure.exists_natCast_sub_mul_infinitePi_prefix_le`: the comparison before
  normalization, for a forest of any number of trees and `ν` of mean at least `1`.
* `MeasureTheory.Measure.exists_natCast_sub_mul_sizeConditionedLaw_take_le`: the displayed bound.
* `MeasureTheory.Measure.exists_sizeConditionedLaw_take_le`: the bounded density of the first `a n`
  letters.
* `MeasureTheory.Measure.tendsto_sizeConditionedLaw_take`: the transfer of convergence to `0` in
  probability.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, arXiv:1109.4138v3, Lemma 2, (5), p. 7 (credited there to Le Gall and
  Miermont), and the proof of Lemma 4, pp. 10–11.
-/

public section

open Filter ProbabilityTheory TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-! ### Forests -/

/-- The comparison for one prefix `w`, from the comparison `hC` for the trees that remain after
reading it. -/
private theorem natCast_mul_infinitePi_wordCylinder_inter_le {C : ℝ≥0}
    (hC : ∀ r n : ℕ, n * bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} ≤
      C * bgwForestLaw ν r {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount})
    (r m : ℕ) (w : List ℕ) :
    m * infinitePi (fun _ : ℕ ↦ ν) (PiNat.wordCylinder w ∩
        {x | Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 = (w.length + m : ℕ)}) ≤
      C * infinitePi (fun _ : ℕ ↦ ν) (PiNat.wordCylinder w ∩
        {x | ∀ j < w.length + m, -(r : ℤ) < forestWalk x j}) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  by_cases hw : ∀ j ≤ w.length, -(r : ℤ) < w.lukasiewiczPath j
  · -- After the prefix `w`, `s` trees remain to be read.
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (a := w.lukasiewiczPath w.length + r)
      (by linarith [hw _ le_rfl])
    have hk {x : ℕ → ℕ} (hx : x ∈ PiNat.wordCylinder w) :
        ∀ j < w.length, -(r : ℤ) < forestWalk x j := fun j hj ↦ by
      rw [← lukasiewiczPath_eq_forestWalk hx hj.le]
      exact hw j hj.le
    have hks {x : ℕ → ℕ} (hx : x ∈ PiNat.wordCylinder w) : forestWalk x w.length = s - r := by
      rw [← lukasiewiczPath_eq_forestWalk hx le_rfl]
      omega
    have hhit : PiNat.wordCylinder w ∩
        {x | Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 = (w.length + m : ℕ)} =
        PiNat.wordCylinder w ∩ (fun x i ↦ x (w.length + i)) ⁻¹'
          {x | Function.hittingAfter (forestWalk x) {-(s : ℤ)} 0 = m} :=
      Set.ext fun x ↦ and_congr_right fun hx ↦ hittingAfter_forestWalk_eq_add_iff (hk hx) (hks hx) m
    have hsurv : PiNat.wordCylinder w ∩ {x | ∀ j < w.length + m, -(r : ℤ) < forestWalk x j} =
        PiNat.wordCylinder w ∩ (fun x i ↦ x (w.length + i)) ⁻¹'
          {x | ∀ j < m, -(s : ℤ) < forestWalk x j} :=
      Set.ext fun x ↦ and_congr_right fun hx ↦
        forall_lt_add_neg_lt_forestWalk_iff (hk hx) (hks hx) m
    rw [hhit, hsurv, infinitePi_wordCylinder_inter_preimage_shift,
      infinitePi_wordCylinder_inter_preimage_shift, mul_left_comm, mul_left_comm (C : ℝ≥0∞),
      ← bgwForestLaw_sum_vertexCount_eq_hittingAfter, ← bgwForestLaw_setOf_le_sum_vertexCount]
    exact mul_le_mul_right (hC s m) _
  · -- The walk of `w` has already reached `-r`.
    push Not at hw
    obtain ⟨j, hj, hjr⟩ := hw
    have hempty : PiNat.wordCylinder w ∩
        {x | Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 = (w.length + m : ℕ)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
      have h := (hittingAfter_forestWalk_eq_natCast_iff_forestWalk.1 hx.2).1 j (by omega)
      rw [← lukasiewiczPath_eq_forestWalk hx.1 hj] at h
      omega
    rw [hempty, measure_empty, mul_zero]
    exact zero_le

/-- **Prefixes of a forest with exactly `n` vertices.** Let `ν` be an offspring law of mean at least
`1` and finite variance, let `x` be a sequence of independent letters of law `ν` and let `S` be the
walk with steps `x i - 1`. There is a constant `C` such that, for all `r`, `n`, `k` and every set
`A` of words, `(n - k) P(S first equals -r at time n, x 0 ⋯ x (k - 1) ∈ A)` is at most
`C P(S > -r before time n, x 0 ⋯ x (k - 1) ∈ A)`. For `k ≥ n` the left side is `0`. -/
theorem exists_natCast_sub_mul_infinitePi_prefix_le (hmean : 1 ≤ ν.offspringMean)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∃ C : ℝ≥0, ∀ (r n k : ℕ) (A : Set (List ℕ)),
      (n - k : ℕ) * infinitePi (fun _ : ℕ ↦ ν)
          {x | Function.hittingAfter (forestWalk x) {-(r : ℤ)} 0 = n ∧ (List.range k).map x ∈ A} ≤
        C * infinitePi (fun _ : ℕ ↦ ν)
          {x | (∀ j < n, -(r : ℤ) < forestWalk x j) ∧ (List.range k).map x ∈ A} := by
  obtain ⟨C, hC⟩ := exists_natCast_mul_bgwForestLaw_sum_vertexCount_le hmean hν
  refine ⟨C, fun r n k A ↦ ?_⟩
  rcases le_total n k with hnk | hkn
  · simp [Nat.sub_eq_zero_of_le hnk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [Nat.add_sub_cancel_left]
  have hsum (E : Set (ℕ → ℕ)) : infinitePi (fun _ : ℕ ↦ ν) (E ∩ {x | (List.range k).map x ∈ A}) =
      ∑' w : A, infinitePi (fun _ : ℕ ↦ ν)
        ((fun x : ℕ → ℕ ↦ (List.range k).map x) ⁻¹' {(w : List ℕ)} ∩ E) := by
    have hmeas (B : Set (List ℕ)) :
        MeasurableSet ((fun x : ℕ → ℕ ↦ (List.range k).map x) ⁻¹' B) :=
      measurable_list_map (List.range k) .of_discrete
    simp only [← restrict_apply (hmeas _)]
    rw [tsum_measure_preimage_singleton (Set.to_countable _) fun _ _ ↦ hmeas _,
      restrict_apply (hmeas _), Set.inter_comm, Set.preimage]
  rw [Set.ofPred_and, Set.ofPred_and, hsum, hsum, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun w ↦ ?_
  obtain ⟨w, hw⟩ := w
  by_cases hk : w.length = k
  · subst hk
    have hfib : (fun x : ℕ → ℕ ↦ (List.range w.length).map x) ⁻¹' {w} = PiNat.wordCylinder w :=
      Set.ext fun x ↦ PiNat.map_range_length_eq_iff_mem_wordCylinder
    rw [hfib]
    exact natCast_mul_infinitePi_wordCylinder_inter_le hC r m w
  · have hfib : (fun x : ℕ → ℕ ↦ (List.range k).map x) ⁻¹' {w} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hk (by simp [← Set.mem_singleton_iff.1 hx])
    simp [hfib]

/-! ### The conditioned tree -/

/-- **Prefixes of the conditioned tree.** Let `ν` be a critical offspring law of finite variance.
There is a constant `C` such that, for all `n` and `k` and every set `A` of words, `n - k` times the
probability that the first `k` letters of the depth-first word of the tree conditioned to have `n`
vertices form a word of `A` is at most `C n` times the probability of this event for independent
letters conditioned on their walk being nonnegative before time `n`. For `k ≥ n` the left side is
`0`. The left side is also `0` when the tree has `n` vertices with probability `0`. -/
theorem exists_natCast_sub_mul_sizeConditionedLaw_take_le (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∃ C : ℝ≥0, ∀ (n k : ℕ) (A : Set (List ℕ)),
      (n - k : ℕ) * ν.sizeConditionedLaw n {t | t.degrees.take k ∈ A} ≤
        C * (n * (infinitePi fun _ : ℕ ↦ ν)[|{x | ∀ j < n, 0 ≤ forestWalk x j}]
          {x | (List.range k).map x ∈ A}) := by
  obtain ⟨C₁, hC₁⟩ := exists_natCast_sub_mul_infinitePi_prefix_le hcrit.ge hν
  obtain ⟨C₂, hC₂⟩ := exists_bgwLaw_setOf_le_vertexCount_le hcrit hν
  refine ⟨C₁ * C₂, fun n k A ↦ ?_⟩
  rcases le_total n k with hnk | hkn
  · simp [Nat.sub_eq_zero_of_le hnk]
  set P := infinitePi fun _ : ℕ ↦ ν
  set E := {x : ℕ → ℕ | Function.hittingAfter (forestWalk x) {-1} 0 = n}
  set F := {x : ℕ → ℕ | ∀ j < n, 0 ≤ forestWalk x j}
  set t := {x : ℕ → ℕ | (List.range k).map x ∈ A}
  have ht : MeasurableSet t := measurable_list_map (List.range k) (.of_discrete (s := A))
  have hlt (z : ℤ) : -1 < z ↔ 0 ≤ z := by omega
  have hEF : (n - k : ℕ) * P (E ∩ t) ≤ C₁ * P (F ∩ t) := by
    have h := hC₁ 1 n k A
    simpa only [Nat.cast_one, hlt, Set.ofPred_and] using h
  have hlaw : ν.sizeConditionedLaw n {t | t.degrees.take k ∈ A} = P[|E] t := by
    simpa only [Set.mem_ofPred_eq, ← List.map_take, List.take_range, min_eq_left hkn] using
      sizeConditionedLaw_degrees_mem ν n {w | w.take k ∈ A}
  rw [hlaw]
  by_cases hE : P E = 0
  · simp [cond_eq_zero_of_meas_eq_zero hE]
  have hF : P F ≤ C₂ * (n * P E) := by
    rw [← bgwLaw_setOf_le_vertexCount, ← bgwLaw_vertexCount_eq_hittingAfter]
    exact hC₂ n (by rwa [bgwLaw_vertexCount_eq_hittingAfter])
  have hFt : P (F ∩ t) = P F * P[|F] t := by
    rw [Set.inter_comm, ← restrict_apply ht, ← measure_smul_cond (measure_ne_top P F),
      _root_.smul_apply, smul_eq_mul]
  calc (n - k : ℕ) * P[|E] t = (P E)⁻¹ * ((n - k : ℕ) * P (E ∩ t)) := by
        rw [cond_apply' ht, mul_left_comm]
    _ ≤ (P E)⁻¹ * (C₁ * (C₂ * (n * P E) * P[|F] t)) := by
        refine mul_le_mul_right (hEF.trans (mul_le_mul_right (hFt.trans_le ?_) _)) _
        gcongr
    _ = (P E)⁻¹ * P E * (C₁ * C₂ * (n * P[|F] t)) := by ring
    _ = (C₁ * C₂ : ℝ≥0) * (n * P[|F] t) := by
        rw [ENNReal.inv_mul_cancel hE (measure_ne_top _ _), one_mul, ENNReal.coe_mul]

/-- **The first `a n` letters of the conditioned tree have bounded density.** Let `ν` be a critical
offspring law of finite variance and let `a < 1`. For `k ≤ a n`, the law of the first `k` letters of
the depth-first word of the tree conditioned to have `n` vertices is at most `C` times the law of
the first `k` independent letters conditioned on their walk being nonnegative before time `n`, with
a constant `C` that does not depend on `n` and `k`. For `a = 1` and `ν` other than `δ₁` this fails:
at `k = n` the word of the tree ends with the walk at `-1`. -/
theorem exists_sizeConditionedLaw_take_le (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) {a : ℝ} (ha : a < 1) :
    ∃ C : ℝ≥0, ∀ n k : ℕ, (k : ℝ) ≤ a * n → ∀ A : Set (List ℕ),
      ν.sizeConditionedLaw n {t | t.degrees.take k ∈ A} ≤
        C * (infinitePi fun _ : ℕ ↦ ν)[|{x | ∀ j < n, 0 ≤ forestWalk x j}]
          {x | (List.range k).map x ∈ A} := by
  obtain ⟨C, hC⟩ := exists_natCast_sub_mul_sizeConditionedLaw_take_le hcrit hν
  have ha' : 0 < 1 - a := sub_pos.2 ha
  refine ⟨(1 - a).toNNReal⁻¹ * C, fun n k hk A ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by simpa using hn.ne'
  have hc : ((1 - a).toNNReal : ℝ≥0∞) ≠ 0 := by simpa using ha
  have hsub : ((1 - a).toNNReal : ℝ≥0∞) * n ≤ (n - k : ℕ) := by
    have hkn : k ≤ n := by exact_mod_cast hk.trans (mul_le_of_le_one_left n.cast_nonneg ha.le)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal,
      ← ENNReal.ofReal_mul ha'.le, Nat.cast_sub hkn]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h := (mul_le_mul_left hsub _).trans (hC n k A)
  rw [mul_assoc, mul_left_comm, mul_left_comm (C : ℝ≥0∞),
    ENNReal.mul_le_mul_iff_right hn0 (ENNReal.natCast_ne_top n)] at h
  rwa [ENNReal.coe_mul, ENNReal.coe_inv (by simpa using ha), mul_assoc,
    ← ENNReal.mul_le_iff_le_inv hc ENNReal.coe_ne_top]

/-- **Transfer from at least `n` vertices to exactly `n` vertices.** Let `ν` be a critical offspring
law of finite variance and let `a < 1`. If `k ≤ a n` along `l`, and the events `A` on the first `k`
letters have probability tending to `0` for independent letters conditioned on their walk being
nonnegative before time `n`, then they have probability tending to `0` for the depth-first word of
the tree conditioned to have `n` vertices. The sizes `n` need not tend to infinity. -/
theorem tendsto_sizeConditionedLaw_take (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) {a : ℝ} (ha : a < 1) {ι : Type*} {l : Filter ι}
    {n k : ι → ℕ} (hk : ∀ᶠ i in l, (k i : ℝ) ≤ a * n i) {A : ι → Set (List ℕ)}
    (h : Tendsto (fun i ↦ (infinitePi fun _ : ℕ ↦ ν)[|{x | ∀ j < n i, 0 ≤ forestWalk x j}]
      {x | (List.range (k i)).map x ∈ A i}) l (𝓝 0)) :
    Tendsto (fun i ↦ ν.sizeConditionedLaw (n i) {t | t.degrees.take (k i) ∈ A i}) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_sizeConditionedLaw_take_le hcrit hν ha
  have hlim := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h (.inr ENNReal.coe_ne_top)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) (hk.mono fun i hi ↦ hC _ _ hi _)

end MeasureTheory.Measure
