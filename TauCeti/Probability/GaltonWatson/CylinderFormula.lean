/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.SubtreesAtDepth
public import TauCeti.Probability.GaltonWatson.ConditionedTree
public import TauCeti.Topology.Instances.CantorSpace
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure

import TauCeti.Combinatorics.Tree.Plane.CylinderWeight
import TauCeti.Probability.Condensation.SumConditioning
import TauCeti.Probability.ProductMeasure
import TauCeti.Topology.Instances.ENNReal

/-!
# Truncations of size-conditioned Bienaymé–Galton–Watson trees

Let `T_n` be a Bienaymé–Galton–Watson (BGW) tree with offspring law `ν` conditioned to have `n`
vertices. This file computes the probability that the truncation of `T_n` at height `h` is a given
plane tree `t` of height at most `h`, when `n` is larger than the number `ℓ` of vertices of `t` of
depth less than `h`. A tree `t` of height larger than `h` is not a truncation at height `h`.

Let `d = (d_1, …, d_ℓ)` be the numbers of children of the vertices of `t` of depth less than `h`,
and let `r` be the number of vertices of `t` at depth `h`. Then
`P(T_n has truncation t) = (r n / (n - ℓ)) P(ξ_1 = d_1, …, ξ_ℓ = d_ℓ | ξ_1 + ⋯ + ξ_n = n - 1)`
for `n > ℓ`, where `ξ_1, ξ_2, …` are independent of law `ν` (Janson, Lemma 14.9). The local limit
of `T_n` as `n → ∞` is therefore read off from the first conditioned offspring numbers.

The formula is first proved with `n = ℓ + m` and multiplied by `m`, which avoids subtraction. At
`m = 0` this form reads `0 = 0` and does not give the probability. It is the case of the weights
`ν {k}` of `TauCeti.PlaneTree.mul_simplyGeneratedLaw_truncate_eq`.

## Main results

* `MeasureTheory.Measure.infinitePi_setOf_sum_range_add_one_inter_wordCylinder`: the probability
  that a sequence of offspring numbers starts with a given word and has a given partial sum.
* `MeasureTheory.Measure.mul_sizeConditionedLaw_truncate_eq` and
  `MeasureTheory.Measure.sizeConditionedLaw_truncate_eq`: **the cylinder formula** for `t` of
  height at most `h`, in multiplied form and, for `n > ℓ`, in divided form.
* `MeasureTheory.Measure.tendsto_sizeConditionedLaw_truncate`: if the probability that the
  conditioned offspring numbers start with `d` converges to `c` along sizes tending to infinity,
  then the probability of the truncation `t`, of height at most `h`, converges to `r * c`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Lemma 14.9, p. 65, and §15, pp. 67–69.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace MeasureTheory.Measure

open TauCeti TauCeti.PlaneTree

/-- For independent variables `x 0, x 1, …` of law `ν` on `ℕ`, the probability that the sequence
starts with the word `d` and that its first `d.length + m` terms have sum `d.length + m - 1`. The
hypothesis determines `r` from `d`: it is one more than the sum of the steps `k - 1` over the
letters `k` of `d`. -/
theorem infinitePi_setOf_sum_range_add_one_inter_wordCylinder (ν : Measure ℕ) {d : List ℕ} {r : ℕ}
    (hd : d.sum + 1 = d.length + r) (m : ℕ) :
    infinitePi (fun _ : ℕ ↦ ν)
        ({x | ∑ i ∈ Finset.range (d.length + m), x i + 1 = d.length + m} ∩ PiNat.wordCylinder d) =
      (d.map fun k ↦ ν {k}).prod *
        infinitePi (fun _ : ℕ ↦ ν) {x | ∑ i ∈ Finset.range m, x i + r = m} := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  have hprefix (l : ℕ) := measurePreserving_infinitePi_comp_of_injective (fun _ : ℕ ↦ ν)
    (Fin.val_injective (n := l))
  simp only [infinitePi_eq_pi] at hprefix
  -- Both events are read off finite words, to which the prefix formula applies.
  have hset : {x : ℕ → ℕ | ∑ i ∈ Finset.range (d.length + m), x i + 1 = d.length + m} ∩
      PiNat.wordCylinder d = (fun x (i : Fin (d.length + m)) ↦ x i) ⁻¹'
        {w | Fin.take d.length (Nat.le_add_right _ m) w = d.get ∧
          ∑ i, w i + 1 = d.length + m} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, PiNat.mem_wordCylinder_iff,
      Finset.sum_range, funext_iff, Fin.forall_iff, Fin.take_apply, Fin.val_castLE,
      List.get_eq_getElem]
    exact and_comm
  have hset' : {x : ℕ → ℕ | ∑ i ∈ Finset.range m, x i + r = m} =
      (fun x (i : Fin m) ↦ x i) ⁻¹' {w | ∑ i, w i + r = m} := by
    simp only [Finset.sum_range, Set.preimage_ofPred_eq]
  rw [hset, hset', (hprefix _).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    (hprefix _).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  obtain hn | hn := Nat.eq_zero_or_pos (d.length + m)
  · -- For the empty word both events are empty.
    obtain ⟨hd₀, rfl⟩ := Nat.add_eq_zero_iff.1 hn
    obtain rfl := List.length_eq_zero_iff.1 hd₀
    obtain rfl : r = 1 := by simpa using hd.symm
    simp
  have key := Condensation.wordLaw_take_sum (μ := ν) (Nat.le_add_right d.length m)
    (d.length + m - 1) d.get
  rw [Nat.add_sub_cancel_left] at key
  have hsum : ∑ i, d.get i = d.sum := by simp
  have hprod : ∏ i, ν {d.get i} = (d.map fun k ↦ ν {k}).prod :=
    Fin.prod_univ_fun_getElem d fun k ↦ ν {k}
  rw [hsum, hprod] at key
  rw [show {w : Fin (d.length + m) → ℕ | Fin.take d.length (Nat.le_add_right _ m) w = d.get ∧
      ∑ i, w i + 1 = d.length + m} = {w | Fin.take d.length (Nat.le_add_right _ m) w = d.get ∧
        ∑ i, w i = d.length + m - 1} from Set.ext fun w ↦ and_congr_right fun _ ↦ by omega,
    show {w : Fin m → ℕ | ∑ i, w i + r = m} = {w | d.sum + ∑ i, w i = d.length + m - 1} from
      Set.ext fun w ↦ by simp only [Set.mem_ofPred_eq]; omega]
  exact key

/-- **The cylinder formula for size-conditioned BGW trees** (Janson, Lemma 14.9). Let `t` be a plane
tree of height at most `h`, let `d` be the word of the numbers of children of its vertices of depth
less than `h`, and let `n = d.length + m`. The probability that the BGW tree conditioned to have `n`
vertices has truncation `t` at height `h`, multiplied by `m`, is `t.generationSize h * n` times the
probability that `n` independent offspring numbers conditioned on adding up to `n - 1` start with
the word `d`. When the conditioning event has probability zero, both sides are zero. The case
`h = 0`, where `d` is empty, is allowed. -/
theorem mul_sizeConditionedLaw_truncate_eq (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {t : PlaneTree Unit} {h : ℕ} (ht : t.height ≤ h) (m : ℕ) :
    (m : ℝ≥0∞) * ν.sizeConditionedLaw ((t.degreesDepthLT h).length + m)
        {s | s.toLocallyFinite.truncate h = t} =
      t.generationSize h * ((t.degreesDepthLT h).length + m : ℕ) *
        (infinitePi fun _ : ℕ ↦ ν)[|{x : ℕ → ℕ |
          ∑ i ∈ Finset.range ((t.degreesDepthLT h).length + m), x i + 1 =
            (t.degreesDepthLT h).length + m}] (PiNat.wordCylinder (t.degreesDepthLT h)) := by
  have hmeas : MeasurableSet {x : ℕ → ℕ |
      ∑ i ∈ Finset.range ((t.degreesDepthLT h).length + m), x i + 1 =
        (t.degreesDepthLT h).length + m} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hsum := t.sum_degreesDepthLT_add_one h
  have hZ : ∑' x : {x : Fin ((t.degreesDepthLT h).length + m) → ℕ //
      (∑ i, x i) + 1 = (t.degreesDepthLT h).length + m}, ∏ i, ν {x.val i} =
        ((t.degreesDepthLT h).length + m : ℕ) *
          partitionFunction (fun k ↦ ν {k}) ((t.degreesDepthLT h).length + m) :=
    (mul_partitionFunction_eq_tsum_prod (fun k ↦ ν {k}) _).symm
  rw [sizeConditionedLaw_def, mul_simplyGeneratedLaw_truncate_eq _ ht, cond_apply hmeas,
    infinitePi_setOf_sum_range_add_one_inter_wordCylinder ν hsum,
    infinitePi_setOf_sum_range_add_eq, infinitePi_setOf_sum_range_add_eq, hZ]
  obtain hn | hn := eq_or_ne ((t.degreesDepthLT h).length + m) 0
  · -- Without vertices there is no tree, and no word of length `0` has the required sum.
    obtain rfl : m = 0 := by omega
    have : IsEmpty {x : Fin 0 → ℕ // (∑ i, x i) + t.generationSize h = 0} :=
      ⟨fun x ↦ by
        have := x.property
        omega⟩
    simp
  · have hn' : (((t.degreesDepthLT h).length + m : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [ENNReal.mul_inv (.inl hn') (.inl (ENNReal.natCast_ne_top _)), div_eq_mul_inv,
      ← one_mul (_ * _⁻¹), ← ENNReal.mul_inv_cancel hn' (ENNReal.natCast_ne_top _)]
    ring

/-- The cylinder formula in divided form (Janson, Lemma 14.9). Let `t` be a plane tree of height at
most `h`, with `ℓ` vertices of depth less than `h`. For `n > ℓ` the BGW tree conditioned to have
`n` vertices has truncation `t` at height `h` with probability `r * n / (n - ℓ)` times the
probability that `n` independent offspring numbers conditioned on adding up to `n - 1` start with
the degrees of these `ℓ` vertices, where `r = t.generationSize h`. -/
theorem sizeConditionedLaw_truncate_eq (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {t : PlaneTree Unit} {h : ℕ} (ht : t.height ≤ h) {n : ℕ}
    (hn : (t.degreesDepthLT h).length < n) :
    ν.sizeConditionedLaw n {s | s.toLocallyFinite.truncate h = t} =
      t.generationSize h * (n / (n - (t.degreesDepthLT h).length : ℕ)) *
        (infinitePi fun _ : ℕ ↦ ν)[|{x : ℕ → ℕ | ∑ i ∈ Finset.range n, x i + 1 = n}]
          (PiNat.wordCylinder (t.degreesDepthLT h)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have hm : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
  have key := mul_sizeConditionedLaw_truncate_eq ν ht (m + 1)
  rw [add_assoc, Nat.add_sub_cancel_left]
  rw [← ENNReal.mul_right_inj hm (ENNReal.natCast_ne_top _), key, div_eq_mul_inv,
    ← one_mul (_ * _ * _), ← ENNReal.mul_inv_cancel hm (ENNReal.natCast_ne_top _)]
  ring

/-- Let `t` be a plane tree of height at most `h`. If, along sizes `n i → ∞`, the probability that
the offspring numbers conditioned on adding up to `n i - 1` start with the degrees of the vertices
of `t` of depth less than `h` converges to `c`, then the probability that the BGW tree conditioned
to have `n i` vertices has truncation `t` at height `h` converges to `t.generationSize h * c`
(Janson, §15). -/
theorem tendsto_sizeConditionedLaw_truncate {ι : Type*} {l : Filter ι} (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {t : PlaneTree Unit} {h : ℕ} (ht : t.height ≤ h) {n : ι → ℕ}
    (hn : Tendsto n l atTop) {c : ℝ≥0∞}
    (hc : Tendsto (fun i ↦ (infinitePi fun _ : ℕ ↦ ν)[|{x : ℕ → ℕ |
      ∑ j ∈ Finset.range (n i), x j + 1 = n i}] (PiNat.wordCylinder (t.degreesDepthLT h))) l
        (𝓝 c)) :
    Tendsto (fun i ↦ ν.sizeConditionedLaw (n i) {s | s.toLocallyFinite.truncate h = t}) l
      (𝓝 (t.generationSize h * c)) := by
  have hratio : Tendsto (fun k : ℕ ↦ (k : ℝ≥0∞) / (k - (t.degreesDepthLT h).length : ℕ)) atTop
      (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat (t.degreesDepthLT h).length]
    have h₀ : Tendsto (fun k : ℕ ↦ 1 + ((t.degreesDepthLT h).length : ℝ≥0∞) / k) atTop
        (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add
        (ENNReal.tendsto_const_div_atTop_nhds_zero_nat (ENNReal.natCast_ne_top _))
    rw [add_zero] at h₀
    refine h₀.congr' ((eventually_ne_atTop 0).mono fun k hk ↦ ?_)
    dsimp only
    rw [Nat.add_sub_cancel, Nat.cast_add, ENNReal.add_div,
      ENNReal.div_self (Nat.cast_ne_zero.2 hk) (ENNReal.natCast_ne_top _)]
  have hmul := ENNReal.Tendsto.const_mul (a := (t.generationSize h : ℝ≥0∞))
    (ENNReal.Tendsto.mul (hratio.comp hn) (.inl one_ne_zero) hc (.inr ENNReal.one_ne_top))
    (.inr (ENNReal.natCast_ne_top _))
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [hn.eventually_gt_atTop (t.degreesDepthLT h).length] with i hi
  rw [sizeConditionedLaw_truncate_eq ν ht hi, Function.comp_apply, mul_assoc]

end MeasureTheory.Measure
