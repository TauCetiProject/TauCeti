/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.WalkRecords
public import TauCeti.Probability.GaltonWatson.Kernel
import TauCeti.Algebra.Order.Floor.GridComparison
import TauCeti.Algebra.Order.Group.Finset
import TauCeti.Probability.GaltonWatson.CriticalPGF
import TauCeti.Probability.GaltonWatson.HeightMaximum
import TauCeti.Probability.GaltonWatson.HeightProcess
import TauCeti.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.RandomWalk.Modulus

/-!
# The maximal distance between the height process and the walk of a critical forest

Let `x 0, x 1, …` be independent offspring numbers of a law `ν` on `ℕ` of mean `1` and finite
variance `σ²`, let `S k = TauCeti.forestWalk x k` be their walk, with steps `x i - 1`, let
`I k = min_{j ≤ k} S j`, and let `H k = TauCeti.forestHeight x k` be the height of the vertex `k`.
This file compares `H` with `c (S - I)`, for a real number `c`, uniformly over the vertices
`k ≤ A n` and at the scale `√n`.

The probability that `|H k - c (S k - I k)| > ε √n` for some `k ≤ A n` is, up to an arbitrarily
small error, at most the sum of the probabilities that `|H k - c (S k - I k)| > (ε / 2) √n` over the
vertices `k = ⌊t n⌋`, where `t` ranges over a finite set of times that does not depend on `n`. So if
`(H - c (S - I)) / √n` tends to `0` in probability at each fixed time `t`, it does so uniformly on
`[0, A]`. For `σ² > 0` and `c = 2 / σ²` the convergence at fixed times is
`MeasureTheory.Measure.tendstoInMeasure_forestHeight_sub`, so the convergence is uniform on
`[0, A]`.

The statements hold for every measure `ν` on `ℕ`: unless `ν` is a probability measure, the product
measure is `0` and there is nothing to prove.

The proof uses that `H` rarely rises quickly, by regeneration and Kolmogorov's estimate
(`MeasureTheory.Measure.exists_infinitePi_real_exists_add_mul_sqrt_le_forestHeight_add_le`), and
that `S`, hence `S - I`, rarely moves quickly, by Donsker's theorem. The descents of `H` need no
separate estimate: if `H` falls far below `c (S - I)` between two times of the finite set, it has to
rise quickly before the second one. For `σ² = 0` every offspring number is `1`, and `H k = k` and
`S k = 0`, so that one fixed time is enough.

## Main results

In the namespace `MeasureTheory.Measure`:

* `exists_infinitePi_real_exists_le_abs_forestWalk_sub_le`: the modulus of continuity of the
  walk of a critical forest.
* `exists_finset_infinitePi_real_exists_lt_abs_forestHeight_sub_le`: the bound by finitely
  many fixed times.
* `tendsto_infinitePi_exists_lt_abs_forestHeight_sub`: convergence at fixed times implies uniform
  convergence.
* `tendsto_infinitePi_exists_lt_abs_forestHeight_sub_two_div_variance`: uniform convergence for
  `σ² > 0` and `c = 2 / σ²`.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), Theorem 1.8 and its
  proof, pp. 254–257, for the convergence at fixed times.
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281 (2002), proof of Theorem 2.3.1, for the tightness of the height
  process. The comparison with the walk replaces the bound on its descents there.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti
open TauCeti.Probability (partialSum partialSum_apply)
open scoped NNReal Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ}

/-- **The modulus of continuity of the walk of a critical forest.** For independent offspring
numbers of mean `1` and finite variance, and for all `A`, `ε > 0` and `δ > 0`, there is `η > 0` such
that, for all `n ≥ 1`, the walk moves by at least `ε √n` within `η n` steps after some time
`i ≤ A n` with probability at most `δ`. -/
theorem exists_infinitePi_real_exists_le_abs_forestWalk_sub_le
    (hcrit : ν.offspringMean = 1) (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (A : ℝ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∀ n : ℕ, 0 < n →
      (infinitePi fun _ : ℕ ↦ ν).real {x | ∃ i k : ℕ, i ≤ A * n ∧ k ≤ η * n ∧
        ε * √n ≤ |(forestWalk x (i + k) : ℝ) - forestWalk x i|} ≤ δ := by
  by_cases hprob : IsProbabilityMeasure ν
  swap
  · exact ⟨1, one_pos, fun n _ ↦ by
      simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
        (μ := fun _ : ℕ ↦ ν) fun h ↦ hprob (h 0), hδ.le]⟩
  have heval := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0
  have hmean : ∫ x, (x 0 : ℝ) ∂infinitePi (fun _ : ℕ ↦ ν) = 1 := by
    rw [integral_natCast_eval_infinitePi ν 0, integral_natCast_eq_toReal_lintegral,
      ← offspringMean_def, hcrit, ENNReal.toReal_one]
  have hiid := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := fun k : ℕ ↦ (k : ℝ)) (by fun_prop)
  obtain ⟨η, hη, h⟩ := hiid.iIndepFun.exists_measure_exists_le_abs_partialSum_sub_le
    (fun i ↦ hiid.identDistrib i 0) (hν.comp_measurePreserving heval) A hε (ENNReal.ofReal_pos.2 hδ)
  refine ⟨η, hη, fun n hn ↦ ENNReal.toReal_le_of_le_ofReal hδ.le ((h n hn).trans' ?_)⟩
  -- The walk of the forest is the walk with steps `x i`, centred.
  have hS (x : ℕ → ℕ) (k : ℕ) :
      (forestWalk x k : ℝ) = partialSum (fun i x ↦ (x i : ℝ)) k x - k := by
    simp [forestWalk_eq_sum, partialSum_apply]
  refine measure_mono fun x ⟨i, k, hi, hk, hle⟩ ↦ ⟨i, k, hi, hk, hle.trans_eq (congrArg _ ?_)⟩
  simp only [Function.comp_def, hmean, hS]
  push_cast
  ring

/-- Let `η > 0` and `2 |c| w ≤ ε / 4`. A vertex `k ≤ A n` with `|H k - c (S k - I k)| > ε √n`
requires a rise of `H` by `(ε / 4) √n` or a move of `S` by `w √n`, within `2 η n` steps after some
time `i ≤ A n`, or a time `t = j η` with `j ≤ ⌊A / η⌋₊ + 1` such that
`|H l - c (S l - I l)| > (ε / 2) √n` at the vertex `l = ⌊t n⌋`. -/
private theorem setOf_exists_lt_abs_forestHeight_sub_subset {c A ε w : ℝ} {η : ℝ≥0} {n : ℕ}
    (hη : 0 < η) (hcw : |c| * (2 * w) ≤ ε / 4) :
    {x : ℕ → ℕ | ∃ k : ℕ, k ≤ A * n ∧ ε * √n < |forestHeight x k -
      c * (forestWalk x k - (range (k + 1)).inf' nonempty_range_add_one (forestWalk x))|} ⊆
    {x | ∃ i k : ℕ, i ≤ A * n ∧ (k : ℝ) ≤ 2 * η * n ∧
      forestHeight x i + ε / 4 * √n ≤ forestHeight x (i + k)} ∪
    {x | ∃ i k : ℕ, i ≤ A * n ∧ (k : ℝ) ≤ 2 * η * n ∧
      w * √n ≤ |(forestWalk x (i + k) : ℝ) - forestWalk x i|} ∪
    ⋃ t ∈ (range (⌊A / η⌋₊ + 2)).image fun j : ℕ ↦ j * η, {x | ε / 2 * √n <
      |forestHeight x ⌊t * n⌋₊ - c * (forestWalk x ⌊t * n⌋₊ -
        (range (⌊t * n⌋₊ + 1)).inf' nonempty_range_add_one (forestWalk x))|} := by
  rintro x ⟨k, hkA, hk⟩
  by_contra hx
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_and,
    not_le, not_lt, forall_mem_image, mem_range] at hx
  obtain ⟨⟨hH, hS⟩, hD⟩ := hx
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain rfl : k = 0 := by simpa using hkA
    simp at hk
  have hη' : (0 : ℝ) < η := hη
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hA (i : ℕ) (hi : i ≤ ⌊A * n⌋₊) : (i : ℝ) ≤ A * n :=
    (Nat.le_floor_iff (k.cast_nonneg.trans hkA)).1 hi
  have hl {i l : ℕ} (hil : i ≤ l) (h : (l : ℝ≥0) ≤ i + 2 * (η * n)) :
      ((l - i : ℕ) : ℝ) ≤ 2 * η * n := by
    have h' : (l : ℝ) ≤ i + 2 * (η * n) := by exact_mod_cast h
    rw [Nat.cast_sub hil]
    linarith
  refine hk.not_ge ((abs_sub_le_of_abs_floor_sub_le (y := η * n) (by positivity)
    (K := ⌊A * n⌋₊) (r := ε / 4 * √n) (w := ε / 4 * √n) (u := ε / 2 * √n)
    (f := fun k ↦ (forestHeight x k : ℝ))
    (g := fun k ↦ c * (forestWalk x k -
      (range (k + 1)).inf' nonempty_range_add_one (forestWalk x)))
    (fun i l hil hi h ↦ ?_) (fun i l hil hi h ↦ ?_) (fun j hj ↦ ?_)
    (Nat.le_floor hkA)).trans_eq (by ring))
  · simpa only [Nat.add_sub_cancel' hil] using (hH i (l - i) (hA i hi) (hl hil h)).le
  · -- `S - I` moves at most twice as much as `S`.
    have hR := abs_sub_inf'_range_sub_le hil (f := fun k ↦ (forestWalk x k : ℝ)) (c := w * √n)
      fun m him hml ↦ by
        simpa only [Nat.add_sub_cancel' him] using (hS i (m - i) (hA i hi)
          (hl him ((Nat.cast_le.2 hml).trans h))).le
    simp only [← forestWalkInf_def, intCast_forestWalkInf]
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left hR (abs_nonneg c)).trans ?_
    rw [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc 2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcw (Real.sqrt_nonneg n)
  · have hj' : (j : ℝ) * (η * n) ≤ ⌊A * n⌋₊ + η * n := by exact_mod_cast hj
    have hjA : (j : ℝ) ≤ A / η + 1 := by
      rw [div_add_one hη'.ne', le_div_iff₀ hη']
      refine le_of_mul_le_mul_right ?_ hn0
      linarith [hA _ le_rfl]
    have hlt : (j : ℝ) < ⌊A / η⌋₊ + 2 := by linarith [Nat.lt_floor_add_one (A / η)]
    simpa only [mul_assoc] using hD (by exact_mod_cast hlt)

/-- If every offspring number is `1`, then `H k = k` and `S k = 0`, so that `|H k - c (S k - I k)|`
is at most its value at the vertex `⌊max A 0 * n⌋`, for every `k ≤ A n`. -/
private theorem infinitePi_real_exists_lt_abs_forestHeight_sub_le
    (hν : ν {1} = 1) (c A ε : ℝ) (n : ℕ) :
    (infinitePi fun _ : ℕ ↦ ν).real {x | ∃ k : ℕ, k ≤ A * n ∧ ε * √n < |forestHeight x k -
        c * (forestWalk x k - (range (k + 1)).inf' nonempty_range_add_one (forestWalk x))|} ≤
      (infinitePi fun _ : ℕ ↦ ν).real {x | ε / 2 * √n < |forestHeight x ⌊A.toNNReal * n⌋₊ -
        c * (forestWalk x ⌊A.toNNReal * n⌋₊ -
          (range (⌊A.toNNReal * n⌋₊ + 1)).inf' nonempty_range_add_one (forestWalk x))|} := by
  by_cases hprob : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hprob (h 0)]
  have hone : ∀ᵐ x ∂infinitePi fun _ : ℕ ↦ ν, ∀ i, x i = 1 := ae_all_iff.2 fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).quasiMeasurePreserving.ae
      (mem_ae_iff_prob_eq_one (measurableSet_singleton 1) |>.2 hν)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hone] with x hx ⟨k, hkA, hk⟩
  have hH (l : ℕ) : forestHeight x l = l := forestHeight_eq_self_iff.2 fun i _ ↦ by simp [hx i]
  have hS : forestWalk x = 0 := funext fun l ↦ by simp [forestWalk_eq_sum, hx]
  have hkl : k ≤ ⌊A.toNNReal * n⌋₊ := Nat.le_floor <| by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact hkA.trans (by gcongr; exact Real.le_coe_toNNReal A)
  have hkl' : (k : ℝ) ≤ ⌊A.toNNReal * n⌋₊ := Nat.cast_le.2 hkl
  simp only [hH, hS, Pi.zero_apply, inf'_const, Int.cast_zero, sub_self, mul_zero, sub_zero,
    Nat.abs_cast] at hk ⊢
  linarith [k.cast_nonneg (α := ℝ)]

/-- **The maximal distance between the height process and the walk, from finitely many times.** Let
`x` be a sequence of independent offspring numbers of mean `1` and finite variance, let `S` be its
walk, `I` the running minimum of `S` and `H` its height process. For all `c`, `A`, `ε > 0` and
`δ > 0` there is a finite set `s` of times such that, for all `n`, the probability that
`|H k - c (S k - I k)| > ε √n` for some `k ≤ A n` is at most `δ` plus the sum over `t ∈ s` of the
probabilities that `|H k - c (S k - I k)| > (ε / 2) √n` at the single vertex `k = ⌊t n⌋`. -/
theorem exists_finset_infinitePi_real_exists_lt_abs_forestHeight_sub_le
    (hcrit : ν.offspringMean = 1) (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (c A : ℝ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ s : Finset ℝ≥0, ∀ n : ℕ,
      (infinitePi fun _ : ℕ ↦ ν).real {x | ∃ k : ℕ, k ≤ A * n ∧ ε * √n < |forestHeight x k -
          c * (forestWalk x k - (range (k + 1)).inf' nonempty_range_add_one (forestWalk x))|} ≤
        δ + ∑ t ∈ s, (infinitePi fun _ : ℕ ↦ ν).real {x | ε / 2 * √n <
          |forestHeight x ⌊t * n⌋₊ - c * (forestWalk x ⌊t * n⌋₊ -
            (range (⌊t * n⌋₊ + 1)).inf' nonempty_range_add_one (forestWalk x))|} := by
  by_cases hprob : IsProbabilityMeasure ν
  swap
  · exact ⟨∅, fun n ↦ by
      simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
        (μ := fun _ : ℕ ↦ ν) fun h ↦ hprob (h 0), hδ.le]⟩
  by_cases h1 : ν {1} = 1
  · refine ⟨{A.toNNReal}, fun n ↦ ?_⟩
    rw [sum_singleton]
    exact (infinitePi_real_exists_lt_abs_forestHeight_sub_le h1 c A ε n).trans
      (le_add_of_nonneg_left hδ.le)
  have hvar := TauCeti.Probability.variance_pos_of_offspringMean_eq_one hcrit hν h1
  -- If the walk moves by at most `w √n`, then `c (S - I)` moves by at most `(ε / 4) √n`.
  obtain ⟨w, hw, hcw⟩ : ∃ w > 0, |c| * (2 * w) ≤ ε / 4 := by
    refine ⟨ε / (8 * (|c| + 1)), by positivity, ?_⟩
    rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg c]
  obtain ⟨η₁, hη₁, hrise⟩ := exists_infinitePi_real_exists_add_mul_sqrt_le_forestHeight_add_le
    hcrit hvar A (ε := ε / 4) (by positivity) (half_pos hδ)
  obtain ⟨η₂, hη₂, hwalk⟩ := exists_infinitePi_real_exists_le_abs_forestWalk_sub_le
    hcrit hν A hw (half_pos hδ)
  lift min η₁ η₂ / 2 to ℝ≥0 using (by positivity) with η hηdef
  have hη : (0 : ℝ) < η := by rw [hηdef]; positivity
  -- The times are the multiples `j η` with `j ≤ ⌊A / η⌋₊ + 1`.
  refine ⟨(range (⌊A / η⌋₊ + 2)).image fun j : ℕ ↦ j * η, fun n ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn0
  · simp [hδ.le]
  refine (measureReal_mono (setOf_exists_lt_abs_forestHeight_sub_subset (NNReal.coe_pos.1 hη) hcw)
    (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans ?_) (measureReal_biUnion_finset_le _ _)))
  have h₁ : 2 * (η : ℝ) ≤ η₁ := by linarith [min_le_left η₁ η₂]
  have h₂ : 2 * (η : ℝ) ≤ η₂ := by linarith [min_le_right η₁ η₂]
  refine (add_le_add ((measureReal_mono ?_ (measure_ne_top _ _)).trans (hrise n hn0))
    ((measureReal_mono ?_ (measure_ne_top _ _)).trans (hwalk n hn0))).trans_eq (add_halves δ)
  · exact fun x ⟨i, k, hi, hk, h⟩ ↦ ⟨i, k, hi, hk.trans (by gcongr), h⟩
  · exact fun x ⟨i, k, hi, hk, h⟩ ↦ ⟨i, k, hi, hk.trans (by gcongr), h⟩

/-- **The height process of a critical forest is uniformly close to the walk above its running
minimum**, at the scale `√n`, if it is close at fixed times. Let `x` be a sequence of independent
offspring numbers of mean `1` and finite variance, let `S` be its walk, `I` the running minimum of
`S` and `H` its height process. If `(H k - c (S k - I k)) / √n` tends to `0` in probability for
`k = ⌊t n⌋` and every fixed `t ≥ 0`, then for all `A` and `ε > 0` the probability that
`|H k - c (S k - I k)| > ε √n` for some `k ≤ A n` tends to `0`. -/
theorem tendsto_infinitePi_exists_lt_abs_forestHeight_sub (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) {c : ℝ}
    (h : ∀ t : ℝ≥0, TendstoInMeasure (infinitePi fun _ : ℕ ↦ ν)
      (fun (n : ℕ) x ↦ (forestHeight x ⌊t * n⌋₊ - c * (forestWalk x ⌊t * n⌋₊ -
        (range (⌊t * n⌋₊ + 1)).inf' nonempty_range_add_one (forestWalk x))) / √n) atTop 0)
    (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k : ℕ, k ≤ A * n ∧ ε * √n <
      |forestHeight x k - c *
        (forestWalk x k - (range (k + 1)).inf' nonempty_range_add_one (forestWalk x))|})
      atTop (𝓝 0) := by
  by_cases hprob : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hprob (h 0)]
  refine (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) ENNReal.zero_ne_top).1 ?_
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le measureReal_nonneg,
    fun a ha ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_finset_infinitePi_real_exists_lt_abs_forestHeight_sub_le
    hcrit hν c A hε (half_pos ha)
  have hsum := tendsto_finsetSum s fun t _ ↦
    tendstoInMeasure_iff_measureReal_norm.1 (h t) (ε / 2) (half_pos hε)
  rw [sum_const_zero] at hsum
  filter_upwards [hsum.eventually_lt_const (half_pos ha), eventually_gt_atTop 0]
    with n hsn hn0
  have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn0)
  refine ((hs n).trans (add_le_add_right (sum_le_sum fun t _ ↦
    measureReal_mono (fun x hx ↦ ?_)) _)).trans_lt
    ((add_lt_add_right hsn _).trans_eq (add_halves a))
  rw [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, norm_div, Real.norm_eq_abs,
    Real.norm_of_nonneg hsqrt.le, le_div_iff₀ hsqrt]
  exact hx.le

/-- **The height process of a critical forest is uniformly close to a multiple of the walk above its
running minimum.** Let `x` be a sequence of independent offspring numbers of mean `1` and variance
`σ² ∈ (0, ∞)`, let `S` be its walk, `I` the running minimum of `S` and `H` its height process. For
all `A` and `ε > 0`, the probability that `|H k - (2 / σ²) (S k - I k)| > ε √n` for some `k ≤ A n`
tends to `0`. The hypothesis `0 < Var` includes that the variance is finite, as the variance is `0`
by convention otherwise. -/
theorem tendsto_infinitePi_exists_lt_abs_forestHeight_sub_two_div_variance
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (A : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k : ℕ, k ≤ A * n ∧ ε * √n <
      |forestHeight x k - 2 / Var[fun k : ℕ ↦ (k : ℝ); ν] *
        (forestWalk x k - forestWalkInf x k)|}) atTop (𝓝 0) := by
  by_cases hprob : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hprob (h 0)]
  simp only [forestWalkInf_def]
  refine tendsto_infinitePi_exists_lt_abs_forestHeight_sub hcrit
    (memLp_two_of_variance_ne_zero .of_discrete hvar.ne') (fun t ↦ ?_) A hε
  simp only [← forestWalkInf_def]
  refine tendstoInMeasure_forestHeight_sub hcrit hvar (.of_bound t (.of_forall fun n ↦ ?_))
  simpa using mod_cast Nat.floor_le (zero_le (a := t * n))

end MeasureTheory.Measure
