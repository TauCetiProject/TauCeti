/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Probability.GaltonWatson.Forest
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.PSeries.Tail
import TauCeti.Analysis.Real.Sum.InvSqrt
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.GaltonWatson.SeveralAncestors
import TauCeti.Probability.GaltonWatson.VertexCount
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.LocalLimit.Lattice.Bound

/-!
# Tail bounds for the size of Bienaymé–Galton–Watson trees and forests

Let `ν` be a critical offspring law of finite variance and let `|F_r|` be the total number of
vertices of `r` independent Bienaymé–Galton–Watson (BGW) trees, possibly infinite. Kemperman's
formula expresses `P(|F_r| = n)` through a sum of `n` offspring numbers. Together with bounds for
the point probabilities of this sum that are uniform in `n` and `r`, it gives estimates that hold
for every `r` and every `n ≥ 1`, not only in the limit, with constants that depend only on `ν`:

* `P(|F_r| = n) ≤ C r n^(-3/2) exp (-c r² / n)` with `c > 0`, hence
  `P(|F_r| = n) ≤ C r / (√n (n + r²))`, and, for one tree, `P(|T| ≥ n) ≥ c / √n` with `c > 0`;
* `n P(|F_r| = n) ≤ C P(|F_r| ≥ n)`, and for one tree the converse `P(|T| ≥ n) ≤ C n P(|T| = n)`
  at the sizes `n` that `T` has with positive probability.

The last two compare conditioning a forest on having exactly `n` vertices with conditioning it on
having at least `n`. Except for the converse, criticality can be weakened to a mean at least `1`.
For one tree, `P(|T| = n) ≤ C / (n √n)` holds for every offspring law, and
`P(|T| ≥ n) ≤ C / √n` for every offspring law of mean at most `1` other than `δ₁`. For finite
variance and mean at least `1`, the mean of `min |T| n` is at most `C n P(|T| ≥ n)`.

For an offspring law outside this setting, a lower bound for `P(|T| = n)` along a residue class
still gives one for `P(|T| > n)`, for large `n`, when the bound is regularly varying.

## Main results

* `MeasureTheory.Measure.exists_natCast_mul_sqrt_mul_bgwForestLaw_real_sum_vertexCount_le_mul_exp`
  and `MeasureTheory.Measure.exists_add_sq_mul_natCast_mul_bgwForestLaw_real_sum_vertexCount_le`:
  the upper bounds for `P(|F_r| = n)`.
* `MeasureTheory.Measure.exists_mul_sqrt_mul_bgwLaw_real_vertexCount_le`: the upper bound for
  `P(|T| = n)`, for every offspring law.
* `MeasureTheory.Measure.exists_le_sqrt_mul_bgwLaw_real_setOf_le_vertexCount` and
  `MeasureTheory.Measure.exists_sqrt_mul_bgwLaw_real_setOf_le_vertexCount_le`: the lower and upper
  bounds for `P(|T| ≥ n)`.
* `MeasureTheory.Measure.exists_eventually_le_mul_bgwLaw_real_setOf_lt_vertexCount`: for a general
  offspring law, a lower bound of order `1 / a n` for `P(|T| > n)`, if `P(|T| = n)` is at least of
  order `1 / (n a n)` along a residue class and `a` is regularly varying.
* `MeasureTheory.Measure.bgwForestLaw_real_setOf_sum_vertexCount_lt_le_pow`:
  `P(|F_r| < n) ≤ (1 - P(|T| ≥ n)) ^ r`.
* `MeasureTheory.Measure.exists_sqrt_mul_bgwLaw_real_setOf_mul_le_vertexCount_le`: for critical `ν`
  of finite variance other than `δ₁`, `√A P(|T| ≥ A n) ≤ C P(|T| ≥ n)` for `n ≥ 1`.
* `MeasureTheory.Measure.exists_sum_range_bgwLaw_setOf_le_vertexCount_le`: for mean at least `1` and
  finite variance, the mean of `min |T| n` is at most `C n P(|T| ≥ n)`.
* `MeasureTheory.Measure.exists_natCast_mul_bgwForestLaw_sum_vertexCount_le`: exactly `n` vertices
  against at least `n` vertices, for a forest of any number of trees.
* `MeasureTheory.Measure.exists_bgwLaw_setOf_le_vertexCount_le`: at least `n` vertices against
  exactly `n` vertices, for one tree.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, arXiv:1109.4138v3, Lemma 3 and (12), p. 10, for the limits of these ratios
  when the number of trees is of order `√n` (there for a stable domain of attraction).
* L. Addario-Berry, L. Devroye and S. Janson, *Sub-Gaussian tail bounds for the width and height of
  conditioned Galton–Watson trees*, arXiv:1011.4121v1, (2.3) and Lemma 2.1, p. 6,
  for the exponential bound for `P(|F_r| = n)`.
-/

public section

open Filter Finset ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-! ### Exactly `n` vertices -/

/-- For `r ≤ n`, `n` offspring numbers add up to `n - r` with probability at most
`(C / √n) exp (-c r² / n)`: as the mean is at least `1`, the value `n - r` is at least `r` below
the mean of the sum. -/
private theorem exists_convolutionPower_real_sub_le_mul_exp (hmean : 1 ≤ ν.offspringMean)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (h0 : ν {0} ≠ 0) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ n r : ℕ, r ≤ n →
      √(n : ℝ) * (ν.convolutionPower n).real {n - r} ≤ C * Real.exp (-(c * r ^ 2 / n)) := by
  have hcast := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := (Nat.cast : ℕ → ℤ)) .of_discrete
  obtain ⟨C, hC⟩ := exists_sqrt_mul_measureReal_sum_le_mul_exp
    (P := infinitePi fun _ : ℕ ↦ ν) (fun i ω ↦ (ω i : ℤ))
    hcast.iIndepFun (fun i ↦ hcast.identDistrib i 0)
    (hasMaximalSpan_map_natCast_eval_infinitePi h0
      (offspringSpan_pos_of_offspringMean_ne_zero (one_pos.trans_le hmean).ne').ne' 0)
    (.of_forall fun ω ↦ Int.natCast_nonneg _)
  have h1 : 1 ≤ ∫ k, (k : ℝ) ∂ν := by
    rwa [offspringMean_eq_ofReal_integral (hν.integrable one_le_two), ENNReal.one_le_ofReal]
      at hmean
  -- On `ℕ` the second moment is at least the mean.
  have hM : 0 < ∫ k, (k : ℝ) ^ 2 ∂ν := by
    refine (one_pos.trans_le h1).trans_le (integral_mono (hν.integrable one_le_two)
      hν.integrable_sq fun k ↦ ?_)
    exact_mod_cast Nat.le_self_pow two_ne_zero k
  have hsq : ∫ ω : ℕ → ℕ, (ω 0 : ℝ) ^ 2 ∂infinitePi (fun _ : ℕ ↦ ν) = ∫ k, (k : ℝ) ^ 2 ∂ν :=
    ((ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).hasLaw 0).integral_comp
      (f := fun k : ℕ ↦ (k : ℝ) ^ 2) .of_discrete
  have hC0 : 0 ≤ C := by simpa using hC 0 0 (by simp)
  refine ⟨C, 1 / (8 * ∫ k, (k : ℝ) ^ 2 ∂ν), hC0, by positivity, fun n r hr ↦ ?_⟩
  have hdist : (r : ℝ) ≤ n * ∫ k, (k : ℝ) ∂ν - (n - r) := by
    linarith [le_mul_of_one_le_right (n.cast_nonneg (α := ℝ)) h1]
  have h := hC n ((n - r : ℕ) : ℤ)
  rw [infinitePi_real_setOf_sum_natCast_eq, card_range] at h
  simp only [Int.cast_natCast, integral_natCast_eval_infinitePi, hsq, Nat.cast_sub hr,
    Int.cast_sub] at h
  refine (h (by linarith [r.cast_nonneg (α := ℝ)])).trans ?_
  gcongr
  calc -(n * ∫ k, (k : ℝ) ∂ν - (n - r)) ^ 2 / (8 * n * ∫ k, (k : ℝ) ^ 2 ∂ν)
      ≤ -(r : ℝ) ^ 2 / (8 * n * ∫ k, (k : ℝ) ^ 2 ∂ν) := by gcongr
    _ = -(1 / (8 * ∫ k, (k : ℝ) ^ 2 ∂ν) * r ^ 2 / n) := by ring

/-- **The size of a forest has Gaussian decay in the number of trees.** For an offspring law of mean
at least `1` and finite variance, a forest of `r` independent BGW trees has `n ≥ 1` vertices with
probability at most `C r n^(-3/2) exp (-c r² / n)`, where `c > 0`. -/
theorem exists_natCast_mul_sqrt_mul_bgwForestLaw_real_sum_vertexCount_le_mul_exp
    (hmean : 1 ≤ ν.offspringMean) (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ n r : ℕ,
      n * √(n : ℝ) * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} ≤
        C * r * Real.exp (-(c * r ^ 2 / n)) := by
  by_cases h0 : ν {0} = 0
  · refine ⟨0, 1, le_rfl, one_pos, fun n r ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [measureReal_def, bgwForestLaw_sum_vertexCount_eq_zero_of_apply_zero_of_ne_zero h0 r hn]
  obtain ⟨C, c, hC0, hc, hC⟩ := exists_convolutionPower_real_sub_le_mul_exp hmean hν h0
  refine ⟨C, c, hC0, hc, fun n r ↦ ?_⟩
  rcases le_or_gt r n with hr | hr
  · have hK := congrArg ENNReal.toReal (natCast_mul_bgwForestLaw_sum_vertexCount ν hr)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at hK
    calc _ = r * (√(n : ℝ) * (ν.convolutionPower n).real {n - r}) := by
          rw [mul_right_comm, hK]
          ring
      _ ≤ r * (C * Real.exp (-(c * r ^ 2 / n))) :=
          mul_le_mul_of_nonneg_left (hC n r hr) r.cast_nonneg
      _ = _ := by ring
  · rw [measureReal_def, bgwForestLaw_sum_vertexCount_eq_zero_of_lt _ hr]
    simp only [ENNReal.toReal_zero, mul_zero]
    positivity

/-- For an offspring law of mean at least `1` and finite variance, a forest of `r` independent BGW
trees has `n ≥ 1` vertices with probability at most `C r / (√n (n + r²))`. -/
theorem exists_add_sq_mul_natCast_mul_bgwForestLaw_real_sum_vertexCount_le
    (hmean : 1 ≤ ν.offspringMean) (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∃ C : ℝ, ∀ n r : ℕ,
      (n + (r : ℝ) ^ 2) * (n * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n}) ≤
        C * r * √(n : ℝ) := by
  obtain ⟨C, c, hC0, hc, hC⟩ :=
    exists_natCast_mul_sqrt_mul_bgwForestLaw_real_sum_vertexCount_le_mul_exp hmean hν
  refine ⟨C * (1 + 1 / c), fun n r ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  set p := (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n}
  set u := (r : ℝ) ^ 2 / n with hu
  have hu0 : 0 ≤ u := by positivity
  -- `(1 + u) exp (-c u)` is bounded.
  have hexp : (1 + u) * Real.exp (-(c * u)) ≤ 1 + 1 / c := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc 1 + u ≤ (1 + 1 / c) * (c * u + 1) := by
          have : 0 ≤ 1 / c := by positivity
          have hexpand : (1 + 1 / c) * (c * u + 1) = 1 + u + (c * u + 1 / c) := by
            field_simp
            ring
          rw [hexpand]
          linarith [mul_nonneg hc.le hu0]
      _ ≤ (1 + 1 / c) * Real.exp (c * u) := by gcongr; exact Real.add_one_le_exp _
  calc (n + (r : ℝ) ^ 2) * (n * p) = (1 + u) * √(n : ℝ) * (n * √(n : ℝ) * p) := by
        have hn' : (n : ℝ) ≠ 0 := by positivity
        rw [show (n : ℝ) + r ^ 2 = (1 + u) * (√(n : ℝ) * √(n : ℝ)) by
          rw [Real.mul_self_sqrt n.cast_nonneg, hu]; field_simp]
        ring
    _ ≤ (1 + u) * √(n : ℝ) * (C * r * Real.exp (-(c * r ^ 2 / n))) :=
        mul_le_mul_of_nonneg_left (hC n r) (by positivity)
    _ = C * r * √(n : ℝ) * ((1 + u) * Real.exp (-(c * u))) := by rw [hu, mul_div_assoc]; ring
    _ ≤ C * r * √(n : ℝ) * (1 + 1 / c) := by gcongr
    _ = C * (1 + 1 / c) * r * √(n : ℝ) := by ring

/-! ### One tree -/

/-- For every offspring law, the BGW tree has `n ≥ 1` vertices with probability at most
`C n^(-3/2)`. Nothing is assumed on the mean or the variance. -/
theorem exists_mul_sqrt_mul_bgwLaw_real_vertexCount_le (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∃ C : ℝ, ∀ n : ℕ, n * √(n : ℝ) * (bgwLaw ν).real {T | T.vertexCount = n} ≤ C := by
  -- If `n ≥ 2` is a possible size, `ν` charges `0` and some `k ≠ 0`.
  have hpos {n : ℕ} (hn : 2 ≤ n) (h : bgwLaw ν {T | T.vertexCount = n} ≠ 0) :
      ν {0} ≠ 0 ∧ ν.offspringMean ≠ 0 := by
    refine ⟨fun h0 ↦ h (bgwLaw_vertexCount_eq_zero_of_apply_zero h0 n), fun h0 ↦ ?_⟩
    obtain ⟨x, hx, hxν⟩ := (bgwLaw_vertexCount_ne_zero_iff ν).1 h
    rw [← offspringSpan_eq_zero_iff_offspringMean_eq_zero, offspringSpan_eq_zero_iff] at h0
    rw [Finset.sum_eq_zero fun i _ ↦ h0 _ (hxν i)] at hx
    omega
  by_cases hν : ν {0} ≠ 0 ∧ ν.offspringMean ≠ 0
  · have hcast := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
      (f := (Nat.cast : ℕ → ℤ)) .of_discrete
    obtain ⟨C, hC⟩ := exists_sqrt_mul_measureReal_sum_le
      (P := infinitePi fun _ : ℕ ↦ ν) (fun i ω ↦ (ω i : ℤ))
      hcast.iIndepFun (fun i ↦ hcast.identDistrib i 0)
      (hasMaximalSpan_map_natCast_eval_infinitePi hν.1
        (offspringSpan_pos_of_offspringMean_ne_zero hν.2).ne' 0)
    refine ⟨C, fun n ↦ ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using hC 0 1
    have hK := congrArg ENNReal.toReal (natCast_mul_bgwLaw_vertexCount ν hn)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at hK
    have h := hC n ((n - 1 : ℕ) : ℤ)
    rw [infinitePi_real_setOf_sum_natCast_eq, card_range] at h
    rwa [mul_right_comm, hK, mul_comm]
  · refine ⟨1, fun n ↦ ?_⟩
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp
    · rw [measureReal_def, not_not.1 (mt (hpos hn) hν)]
      simp

omit [IsProbabilityMeasure ν] in
private theorem bgwLaw_real_setOf_le_vertexCount_antitone :
    Antitone fun n : ℕ ↦ (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount} := by
  intro m n hmn
  refine measureReal_mono fun T hT ↦ ?_
  rw [Set.mem_ofPred_eq] at hT ⊢
  exact (Nat.cast_le.2 hmn).trans hT

omit [IsProbabilityMeasure ν] in
private theorem bgwLaw_real_setOf_le_vertexCount_sub_succ (n : ℕ) :
    (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount} -
      (bgwLaw ν).real {T | ((n + 1 : ℕ) : ℕ∞) ≤ T.vertexCount} =
        (bgwLaw ν).real {T | T.vertexCount = n} := by
  have hset : {T : LocallyFiniteTree | (n : ℕ∞) ≤ T.vertexCount} =
      {T | ((n + 1 : ℕ) : ℕ∞) ≤ T.vertexCount} ∪ {T | T.vertexCount = (n : ℕ∞)} := by
    ext T
    induction h : T.vertexCount using ENat.recTopCoe
    · simp [h]
    · simp only [Set.mem_union, Set.mem_ofPred_eq, h, Nat.cast_le, Nat.cast_inj]
      omega
  have hdisj : Disjoint {T : LocallyFiniteTree | ((n + 1 : ℕ) : ℕ∞) ≤ T.vertexCount}
      {T | T.vertexCount = (n : ℕ∞)} := Set.disjoint_left.2 fun T hT hT' ↦ by
    rw [Set.mem_ofPred_eq, hT'.out, Nat.cast_le] at hT
    omega
  rw [hset, measureReal_union hdisj
    (LocallyFiniteTree.measurable_vertexCount (measurableSet_singleton _)), add_sub_cancel_left]

private theorem tendsto_bgwLaw_real_setOf_le_vertexCount (hmean : ν.offspringMean ≤ 1)
    (h1 : ν {1} ≠ 1) :
    Tendsto (fun n : ℕ ↦ (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : MeasurableSet {T : LocallyFiniteTree | (n : ℕ∞) ≤ T.vertexCount} :=
    LocallyFiniteTree.measurable_vertexCount (.of_discrete (s := Set.Ici (n : ℕ∞)))
  have hinter : ⋂ n : ℕ, {T : LocallyFiniteTree | (n : ℕ∞) ≤ T.vertexCount} =
      {T | ¬T.IsFinite} := by
    ext T
    simp [← LocallyFiniteTree.vertexCount_ne_top_iff, ENat.eq_top_iff_forall_ge]
  have h := tendsto_measure_iInter_atTop (μ := bgwLaw ν)
    (fun n ↦ (hmeas n).nullMeasurableSet) (fun m n hmn T hT ↦ (Nat.cast_le.2 hmn).trans hT.out)
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, ae_iff.1 ((ae_isFinite_bgwLaw_iff ν).2 ⟨hmean, h1⟩)] at h
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- The constant of the local limit theorem for the number of vertices is positive. -/
private theorem offspringSpan_div_sqrt_variance_pos (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (h0 : ν {0} ≠ 0) :
    0 < ν.offspringSpan / √(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν]) := by
  have hd := offspringSpan_pos_of_offspringMean_ne_zero (ν := ν) (by simp [hcrit])
  have hv : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν] := by
    simpa using
      (hasMaximalSpan_map_natCast_offspringSpan h0 hd.ne').variance_pos (by simpa using hν)
  positivity

omit [IsProbabilityMeasure ν] in
/-- **A lower bound for the tail of the size from its point probabilities.** Let `a` be regularly
varying, and suppose that `n * a n * P(|T| = n) ≥ L > 0` for the large `n` in one residue class
modulo `d ≠ 0`. Then `a n * P(|T| > n)` is bounded below by a positive constant for large `n`. -/
theorem exists_eventually_le_mul_bgwLaw_real_setOf_lt_vertexCount {a : ℕ → ℝ} {ρ : ℝ}
    (ha : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) {m d : ℕ} (hd : d ≠ 0) {L : ℝ} (hL : 0 < L)
    (h : ∀ᶠ n in atTop ⊓ 𝓟 {n : ℕ | n ≡ m [MOD d]},
      L ≤ n * a n * (bgwLaw ν).real {T | T.vertexCount = n}) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c ≤ a n * (bgwLaw ν).real {T | (n : ℕ∞) < T.vertexCount} := by
  obtain ⟨c, hc, K, hK⟩ :=
    ha.exists_eventually_le_mul_sum_Ioc_of_natCeil (fun _ ↦ measureReal_nonneg) hd hL h
  refine ⟨c, hc, ?_⟩
  filter_upwards [hK, tendsto_natCast_atTop_atTop.eventually ha.eventually_pos] with n hn han
  rw [Nat.ceil_natCast] at han
  refine hn.trans (mul_le_mul_of_nonneg_left ?_ han.le)
  refine ((Finset.sum_map _ Nat.castEmbedding fun k : ℕ∞ ↦
    (bgwLaw ν).real (LocallyFiniteTree.vertexCount ⁻¹' {k})).symm.trans <|
      sum_measureReal_preimage_singleton _ fun _ _ ↦
        LocallyFiniteTree.measurable_vertexCount (measurableSet_singleton _)).trans_le ?_
  refine measureReal_mono fun T hT ↦ ?_
  obtain ⟨k, hk, hkT⟩ := Finset.mem_map.1 (Finset.mem_coe.1 (Set.mem_preimage.1 hT))
  exact (Nat.cast_lt.2 (Finset.mem_Ioc.1 hk).1).trans_eq hkT

/-- The lower bound `P(|T| ≥ n) ≥ c / √n` for large `n`, from the local limit theorem. -/
private theorem exists_eventually_le_sqrt_mul_bgwLaw_real_setOf_le_vertexCount
    (hcrit : ν.offspringMean = 1) (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (h0 : ν {0} ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ √(n : ℝ) * (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount} := by
  have hd := offspringSpan_pos_of_offspringMean_ne_zero (ν := ν) (by simp [hcrit])
  have hL := offspringSpan_div_sqrt_variance_pos hcrit hν h0
  have hreg : IsRegularlyVarying (1 / 2) fun x ↦ √(⌈x⌉₊ : ℝ) := by
    simpa only [Real.sqrt_eq_rpow] using isRegularlyVarying_natCeil_rpow (1 / 2)
  have hlim := tendsto_mul_sqrt_mul_bgwForestLaw_sum_vertexCount ν hcrit 1
  have hone (n : ℕ) : bgwForestLaw ν 1 {F | ∑ i, (F i).vertexCount = n} =
      bgwLaw ν {T | T.vertexCount = n} := by
    simpa using bgwForestLaw_one_preimage ν {T | T.vertexCount = n}
  simp only [measureReal_def, hone, Nat.cast_one, one_mul] at hlim
  obtain ⟨c, hc, hlow⟩ := exists_eventually_le_mul_bgwLaw_real_setOf_lt_vertexCount (ν := ν)
    (a := fun n ↦ √(n : ℝ)) hreg hd.ne' (half_pos hL) (hlim.eventually_const_le (half_lt_self hL))
  exact ⟨c, hc, hlow.mono fun n hn ↦ hn.trans <|
    mul_le_mul_of_nonneg_left (measureReal_mono fun T hT ↦ hT.out.le) (by positivity)⟩

/-- For an offspring law of mean at least `1` and finite variance, the BGW tree has at least `n`
vertices with probability at least `c / √n`, for some `c > 0` and every `n ≥ 1`. -/
theorem exists_le_sqrt_mul_bgwLaw_real_setOf_le_vertexCount (hmean : 1 ≤ ν.offspringMean)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, n ≠ 0 →
      c ≤ √(n : ℝ) * (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount} := by
  by_cases hfin : ∀ᵐ T ∂bgwLaw ν, T.IsFinite
  swap
  · -- The tree is infinite with positive probability.
    refine ⟨(bgwLaw ν).real {T | ¬T.IsFinite},
      ENNReal.toReal_pos (mt ae_iff.2 hfin) (measure_ne_top _ _), fun n hn ↦ ?_⟩
    have hroot : 1 ≤ √(n : ℝ) :=
      Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
    refine le_trans (measureReal_mono fun T hT ↦ ?_)
      (le_mul_of_one_le_left measureReal_nonneg hroot)
    rw [Set.mem_ofPred_eq, ← LocallyFiniteTree.vertexCount_ne_top_iff, not_not] at hT
    simp [hT]
  -- Otherwise the law is critical and charges `0`.
  obtain ⟨hle, h1⟩ := (ae_isFinite_bgwLaw_iff ν).1 hfin
  have hcrit := hle.antisymm hmean
  have h0 : ν {0} ≠ 0 := fun h0 ↦ h1 (by simp [eq_dirac_one_of_offspringMean_le_one hle h0])
  obtain ⟨c, hc, hlarge⟩ :=
    exists_eventually_le_sqrt_mul_bgwLaw_real_setOf_le_vertexCount hcrit hν h0
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge
  set q : ℕ → ℝ := fun n ↦ (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}
  have hq : Antitone q := bgwLaw_real_setOf_le_vertexCount_antitone
  refine ⟨c / √((N + 1 : ℕ) : ℝ), by positivity, fun n hn ↦ ?_⟩
  rw [div_le_iff₀ (by positivity)]
  calc c ≤ √((n * (N + 1) : ℕ) : ℝ) * q (n * (N + 1)) :=
        hN _ (by nlinarith [Nat.pos_of_ne_zero hn])
    _ ≤ √((n * (N + 1) : ℕ) : ℝ) * q n := by
        gcongr
        exact hq (Nat.le_mul_of_pos_right _ N.succ_pos)
    _ = _ := by rw [Nat.cast_mul, Real.sqrt_mul n.cast_nonneg]; ring

/-- The upper bound `P(|T| ≥ n + 1) ≤ C n^(-1/2)` for `n ≥ 1`, obtained by summing the bound for
`P(|T| = m)` over `m > n`. -/
private theorem exists_bgwLaw_real_setOf_succ_le_vertexCount_le (hmean : ν.offspringMean ≤ 1)
    (h1 : ν {1} ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 →
      (bgwLaw ν).real {T | ((n + 1 : ℕ) : ℕ∞) ≤ T.vertexCount} ≤
        C * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  set q : ℕ → ℝ := fun n ↦ (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}
  obtain ⟨C, hC⟩ := exists_mul_sqrt_mul_bgwLaw_real_vertexCount_le ν
  have hC0 : 0 ≤ C := by simpa using hC 0
  have hP (n : ℕ) : (bgwLaw ν).real {T | T.vertexCount = (n + 1 : ℕ)} ≤
      C * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
    have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [Real.rpow_neg hN.le, ← div_eq_mul_inv, le_div_iff₀' (by positivity),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hN.ne', ← Real.sqrt_eq_rpow,
      mul_comm (√_)]
    exact hC (n + 1)
  have hsum : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))
  refine ⟨2 * C, by positivity, fun n hn ↦ ?_⟩
  have hlim : Tendsto (fun m ↦ q (n + 1) - q (n + 1 + m)) atTop
      (𝓝 (q (n + 1))) := by
    have hq : Tendsto q atTop (𝓝 0) := tendsto_bgwLaw_real_setOf_le_vertexCount hmean h1
    simpa using (hq.comp (tendsto_atTop_mono (fun m ↦ Nat.le_add_left m (n + 1))
      tendsto_id)).const_sub (q (n + 1))
  refine le_of_tendsto' hlim fun m ↦ ?_
  calc q (n + 1) - q (n + 1 + m)
      = ∑ i ∈ range m, (q (n + 1 + i) - q (n + 1 + i + 1)) :=
        (sum_range_sub' (fun i ↦ q (n + 1 + i)) m).symm
    _ ≤ ∑ i ∈ range m, C * ((i + n + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [show n + 1 + i = i + n + 1 by ring]
        exact (bgwLaw_real_setOf_le_vertexCount_sub_succ _).trans_le (hP _)
    _ ≤ C * ∑' i : ℕ, ((i + n + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
        rw [← mul_sum]
        gcongr
        exact ((summable_nat_add_iff n).2 hsum).sum_le_tsum _ fun _ _ ↦ by positivity
    _ ≤ C * ((n : ℝ) ^ (1 - 3 / 2 : ℝ) / (3 / 2 - 1)) := by
        gcongr
        exact tsum_natCast_add_rpow_neg_le (by norm_num) (Nat.pos_of_ne_zero hn)
    _ = 2 * C * (n : ℝ) ^ (-(1 / 2) : ℝ) := by norm_num; ring

/-- For an offspring law of mean at most `1` other than `δ₁`, the BGW tree has at least `n` vertices
with probability at most `C / √n`, for some `C` and every `n ≥ 1`. No variance is assumed. -/
theorem exists_sqrt_mul_bgwLaw_real_setOf_le_vertexCount_le (hmean : ν.offspringMean ≤ 1)
    (h1 : ν {1} ≠ 1) :
    ∃ C : ℝ, ∀ n : ℕ,
      √(n : ℝ) * (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount} ≤ C := by
  obtain ⟨C, _hC0, htail⟩ := exists_bgwLaw_real_setOf_succ_le_vertexCount_le hmean h1
  set q : ℕ → ℝ := fun n ↦ (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}
  refine ⟨max 1 (2 * C), fun n ↦ ?_⟩
  rcases n with _ | _ | n
  · simp
  · refine le_max_of_le_left ?_
    simp
  refine le_max_of_le_right ?_
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hrpow : ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) = (√((n + 1 : ℕ) : ℝ))⁻¹ := by
    rw [Real.rpow_neg hn.le, Real.sqrt_eq_rpow]
  have h := htail (n + 1) n.succ_ne_zero
  rw [hrpow] at h
  have hroot : √((n + 1 + 1 : ℕ) : ℝ) ≤ 2 * √((n + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hn.le]
    push_cast
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  calc √((n + 1 + 1 : ℕ) : ℝ) * q (n + 1 + 1)
      ≤ 2 * √((n + 1 : ℕ) : ℝ) * (C * (√((n + 1 : ℕ) : ℝ))⁻¹) :=
        mul_le_mul hroot h measureReal_nonneg (by positivity)
    _ = 2 * C := by field_simp

omit [IsProbabilityMeasure ν] in
/-- For a critical offspring law of finite variance other than `δ₁`, there is a constant `C` such
that `√A P(|T| ≥ A n) ≤ C P(|T| ≥ n)` for all `A` and all `n ≥ 1`. So, for `A ≥ 1`, a tree
conditioned to have at least `n` vertices has at least `A n` vertices with probability at most
`C / √A`. -/
theorem exists_sqrt_mul_bgwLaw_real_setOf_mul_le_vertexCount_le (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (h1 : ν {1} ≠ 1) :
    ∃ C : ℝ, ∀ A n : ℕ, n ≠ 0 →
      √(A : ℝ) * (bgwLaw ν).real {T | ((A * n : ℕ) : ℕ∞) ≤ T.vertexCount} ≤
        C * (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount} := by
  by_cases hP : IsProbabilityMeasure ν
  swap
  · exact ⟨0, fun A n _ ↦ by simp [bgwLaw_of_not_isProbabilityMeasure hP]⟩
  obtain ⟨c, hc0, hc⟩ := exists_le_sqrt_mul_bgwLaw_real_setOf_le_vertexCount hcrit.ge hν
  obtain ⟨C, hC⟩ := exists_sqrt_mul_bgwLaw_real_setOf_le_vertexCount_le hcrit.le h1
  have hC0 : 0 ≤ C := by simpa using hC 0
  refine ⟨C / c, fun A n hn ↦ ?_⟩
  have hn' : 0 < √(n : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hn'
  calc _ = √((A * n : ℕ) : ℝ) * (bgwLaw ν).real {T | ((A * n : ℕ) : ℕ∞) ≤ T.vertexCount} := by
        rw [Nat.cast_mul (α := ℝ), Real.sqrt_mul A.cast_nonneg]
        ring
    _ ≤ C / c * c := by simpa [hc0.ne'] using hC (A * n)
    _ ≤ C / c * (√(n : ℝ) * (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}) := by
        gcongr
        exact hc n hn
    _ = _ := by ring

omit [IsProbabilityMeasure ν] in
/-- **The truncated mean size against the tail of the size.** For an offspring law of mean at least
`1` and finite variance there is a constant `C` such that, for every `n`, the mean of `min |T| n`,
which is the sum of `P(|T| ≥ k + 1)` over `k < n`, is at most `C n P(|T| ≥ n)`, where `|T|` is the
number of vertices, possibly infinite, of the BGW tree. -/
theorem exists_sum_range_bgwLaw_setOf_le_vertexCount_le (hmean : 1 ≤ ν.offspringMean)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∃ C : ℝ≥0, ∀ n : ℕ, ∑ k ∈ range n, bgwLaw ν {T | ((k + 1 : ℕ) : ℕ∞) ≤ T.vertexCount} ≤
      C * (n * bgwLaw ν {T | (n : ℕ∞) ≤ T.vertexCount}) := by
  by_cases hP : IsProbabilityMeasure ν
  swap
  · exact ⟨0, fun n ↦ by simp [bgwLaw_of_not_isProbabilityMeasure hP]⟩
  by_cases h1 : ν.offspringMean ≤ 1 ∧ ν {1} ≠ 1
  swap
  · -- The tree is infinite with positive probability, and each term of the sum is at most `1`.
    have hinf : bgwLaw ν {T | ¬T.IsFinite} ≠ 0 :=
      fun h ↦ h1 ((ae_isFinite_bgwLaw_iff ν).1 (ae_iff.2 h))
    refine ⟨(bgwLaw ν {T | ¬T.IsFinite}).toNNReal⁻¹, fun n ↦ ?_⟩
    rw [ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.2 ⟨hinf, measure_ne_top _ _⟩),
      ENNReal.coe_toNNReal (measure_ne_top _ _), mul_left_comm]
    calc _ ≤ ∑ _k ∈ range n, 1 := sum_le_sum fun _ _ ↦ prob_le_one
      _ = n * ((bgwLaw ν {T | ¬T.IsFinite})⁻¹ * bgwLaw ν {T | ¬T.IsFinite}) := by
          rw [ENNReal.inv_mul_cancel hinf (measure_ne_top _ _)]
          simp
      _ ≤ _ := by
          gcongr with T
          intro hT
          rw [← LocallyFiniteTree.vertexCount_ne_top_iff, not_not] at hT
          simp [hT]
  obtain ⟨K, hK⟩ := exists_sqrt_mul_bgwLaw_real_setOf_le_vertexCount_le h1.1 h1.2
  obtain ⟨c, hc0, hc⟩ := exists_le_sqrt_mul_bgwLaw_real_setOf_le_vertexCount hmean hν
  have hK0 : 0 ≤ K := by simpa using hK 0
  set q : ℕ → ℝ := fun n ↦ (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}
  refine ⟨(2 * K / c).toNNReal, fun n ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hreal : ∑ k ∈ range n, q (k + 1) ≤ 2 * K / c * (n * q n) := by
    calc _ ≤ ∑ k ∈ range n, K * (√((k : ℝ) + 1))⁻¹ := sum_le_sum fun k _ ↦ by
          rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
          exact_mod_cast hK (k + 1)
      _ = K * ∑ k ∈ range n, (√((k : ℝ) + 1))⁻¹ := (mul_sum ..).symm
      _ ≤ K * (2 * √(n : ℝ)) := by gcongr; exact Real.sum_range_inv_sqrt_succ_le n
      _ = 2 * K / c * (√(n : ℝ) * c) := by field_simp
      _ ≤ 2 * K / c * (√(n : ℝ) * (√(n : ℝ) * q n)) := by
          gcongr
          exact hc n hn.ne'
      _ = _ := by rw [← mul_assoc (√(n : ℝ)), Real.mul_self_sqrt n.cast_nonneg]
  have := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul n.cast_nonneg, ofReal_measureReal,
    ENNReal.ofReal_natCast] at this
  simp only [ofReal_measureReal (measure_ne_top _ _)] at this
  exact this

/-! ### Forests -/

omit [IsProbabilityMeasure ν] in
/-- A forest of `r` independent BGW trees has fewer than `n` vertices with probability at most
`(1 - P(|T| ≥ n)) ^ r`, since each of its trees then has fewer than `n` vertices. -/
theorem bgwForestLaw_real_setOf_sum_vertexCount_lt_le_pow (r : ℕ) (n : ℕ∞) :
    (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount < n} ≤
      (1 - (bgwLaw ν).real {T | n ≤ T.vertexCount}) ^ r := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [bgwLaw_of_not_isProbabilityMeasure hν]
  have hmeas : MeasurableSet {T : LocallyFiniteTree | n ≤ T.vertexCount} :=
    LocallyFiniteTree.measurable_vertexCount (.of_discrete (s := Set.Ici n))
  calc _ ≤ (bgwForestLaw ν r).real
        (Set.univ.pi fun _ ↦ {T : LocallyFiniteTree | n ≤ T.vertexCount}ᶜ) :=
        measureReal_mono fun F hF i _ ↦ not_le.2 <| (single_le_sum_of_canonicallyOrdered
          (f := fun i ↦ (F i).vertexCount) (mem_univ i)).trans_lt hF
    _ = _ := by
      rw [← probReal_compl_eq_one_sub hmeas]
      simp [measureReal_def, bgwForestLaw_def, pi_pi]

/-- A forest of `r` independent BGW trees has at least `n` vertices as soon as one of its trees
does, which has probability `1 - (1 - P(|T| ≥ n)) ^ r`. -/
private theorem one_sub_pow_le_bgwForestLaw_real (r n : ℕ) :
    1 - (1 - (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}) ^ r ≤
      (bgwForestLaw ν r).real {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount} := by
  have hpow := bgwForestLaw_real_setOf_sum_vertexCount_lt_le_pow (ν := ν) r n
  have huniv := measureReal_union_le (μ := bgwForestLaw ν r)
    {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount} {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount}ᶜ
  rw [Set.union_compl_self, probReal_univ, Set.compl_ofPred] at huniv
  simp only [not_le] at huniv
  linarith

/-- A forest of `r` independent BGW trees has at least `n` vertices with probability at least
`r x / (1 + r x)`, if one tree does with probability at least `x`. -/
private theorem div_one_add_le_bgwForestLaw_real (r n : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}) :
    r * x / (1 + r * x) ≤ (bgwForestLaw ν r).real {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount} := by
  refine le_trans ?_ (one_sub_pow_le_bgwForestLaw_real r n)
  set p := (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}
  have hp1 : p ≤ 1 := measureReal_le_one
  have _hp0 : 0 ≤ p := measureReal_nonneg
  have hbern : (1 + r * x) * (1 - p) ^ r ≤ 1 := by
    calc (1 + r * x) * (1 - p) ^ r ≤ (1 + r * p) * (1 - p) ^ r := by gcongr
      _ ≤ (1 + p) ^ r * (1 - p) ^ r := by
          gcongr
          exact one_add_mul_le_pow (by linarith) r
      _ = (1 - p ^ 2) ^ r := by rw [← mul_pow]; ring
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **A forest with exactly `n` vertices against a forest with at least `n` vertices.** For an
offspring law of mean at least `1` and finite variance there is a constant `C` such that, for all
`r` and `n`, `n P(|F_r| = n) ≤ C P(|F_r| ≥ n)`, where `|F_r|` is the total number of vertices,
possibly infinite, of `r` independent BGW trees. -/
theorem exists_natCast_mul_bgwForestLaw_sum_vertexCount_le (hmean : 1 ≤ ν.offspringMean)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∃ C : ℝ≥0, ∀ r n : ℕ, n * bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} ≤
      C * bgwForestLaw ν r {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount} := by
  obtain ⟨C, hC⟩ := exists_add_sq_mul_natCast_mul_bgwForestLaw_real_sum_vertexCount_le hmean hν
  have hC0 : 0 ≤ C := by
    simpa using (mul_nonneg (by positivity) (by positivity)).trans (hC 1 1)
  obtain ⟨c, hc0, hc⟩ := exists_le_sqrt_mul_bgwLaw_real_setOf_le_vertexCount hmean hν
  refine ⟨(C * (1 / c + 1)).toNNReal, fun r n ↦ ?_⟩
  suffices h : n * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} ≤
      C * (1 / c + 1) * (bgwForestLaw ν r).real {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount} by
    have := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_mul (by positivity), ofReal_measureReal,
      ofReal_measureReal, ENNReal.ofReal_natCast] at this
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  have hu : 0 < √(n : ℝ) := by positivity
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt n.cast_nonneg
  set u := √(n : ℝ)
  have hlow : r * c / (u + r * c) ≤
      (bgwForestLaw ν r).real {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount} := by
    convert div_one_add_le_bgwForestLaw_real r n (by positivity)
      ((div_le_iff₀' hu).2 (hc n hn.ne')) using 1
    field_simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity))
  refine le_of_mul_le_mul_left ((hC n r).trans ?_) (by positivity : (0 : ℝ) < n + r ^ 2)
  have hfrac : u ≤ (n + r ^ 2) * (1 + c) / (u + r * c) := by
    rw [le_div_iff₀ (by positivity), ← hsq]
    nlinarith [mul_nonneg hc0.le (sq_nonneg (u - r)), mul_nonneg hc0.le (sq_nonneg (u + r)),
      sq_nonneg (r : ℝ)]
  calc C * r * u ≤ C * r * ((n + r ^ 2) * (1 + c) / (u + r * c)) := by gcongr
    _ = _ := by field_simp

/-- For the large sizes `n = d j + 1`, the ratio of `P(|T| ≥ n)` and `n P(|T| = n)` is bounded: the
first is `O(n^(-1/2))` and the second is of order `n^(-1/2)` by the local limit theorem. -/
private theorem exists_forall_ge_bgwLaw_real_setOf_le_vertexCount_le (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (h0 : ν {0} ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ j ≥ N,
      (bgwLaw ν).real {T | ((ν.offspringSpan * j + 1 : ℕ) : ℕ∞) ≤ T.vertexCount} ≤
        K * ((ν.offspringSpan * j + 1 : ℕ) *
          (bgwLaw ν).real {T | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)}) := by
  obtain ⟨C, hC⟩ := exists_sqrt_mul_bgwLaw_real_setOf_le_vertexCount_le hcrit.le
    fun h ↦ h0 (by simp [eq_dirac_of_measure_singleton_eq_one h])
  have hC0 : 0 ≤ C := by simpa using hC 0
  have hL := offspringSpan_div_sqrt_variance_pos hcrit hν h0
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_bgwLaw_vertexCount ν hcrit).eventually (lt_mem_nhds (half_lt_self hL)))
  set L : ℝ := ν.offspringSpan / √(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν])
  refine ⟨2 * C / L, by positivity, N, fun j hj ↦ ?_⟩
  have h := (hN j hj).le
  set n := ν.offspringSpan * j + 1
  have hn : (0 : ℝ) < n := by positivity
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = √(n : ℝ) * n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hn.ne']
    norm_num
  rw [hpow, mul_assoc] at h
  refine le_of_mul_le_mul_left ((hC n).trans ?_) (Real.sqrt_pos.2 hn)
  calc C = 2 * C / L * (L / 2) := by field_simp
    _ ≤ 2 * C / L * (√(n : ℝ) * (n * (bgwLaw ν).real {T | T.vertexCount = n})) := by gcongr
    _ = _ := by ring

/-- **A tree with at least `n` vertices against a tree with exactly `n` vertices.** For a critical
offspring law of finite variance there is a constant `C` such that `P(|T| ≥ n) ≤ C n P(|T| = n)`
for every `n` for which the BGW tree `T` can have `n` vertices. -/
theorem exists_bgwLaw_setOf_le_vertexCount_le (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∃ C : ℝ≥0, ∀ n : ℕ, bgwLaw ν {T | T.vertexCount = n} ≠ 0 →
      bgwLaw ν {T | (n : ℕ∞) ≤ T.vertexCount} ≤ C * (n * bgwLaw ν {T | T.vertexCount = n}) := by
  by_cases h0 : ν {0} = 0
  · exact ⟨0, fun n hn ↦ (hn (bgwLaw_vertexCount_eq_zero_of_apply_zero h0 n)).elim⟩
  obtain ⟨K, hK0, N, hK⟩ := exists_forall_ge_bgwLaw_real_setOf_le_vertexCount_le hcrit hν h0
  set d := ν.offspringSpan
  set P : ℕ → ℝ := fun n ↦ (bgwLaw ν).real {T | T.vertexCount = n}
  -- The first term bounds the large sizes, the sum the finitely many others.
  have hinv (j : ℕ) : 0 ≤ (P (d * j + 1))⁻¹ := inv_nonneg.2 measureReal_nonneg
  have hS : 0 ≤ ∑ j ∈ range N, (P (d * j + 1))⁻¹ := sum_nonneg fun j _ ↦ hinv j
  refine ⟨(K + ∑ j ∈ range N, (P (d * j + 1))⁻¹).toNNReal, fun n hn ↦ ?_⟩
  suffices h : (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount} ≤
      (K + ∑ j ∈ range N, (P (d * j + 1))⁻¹) * (n * P n) by
    have := ENNReal.ofReal_le_ofReal h
    rwa [ENNReal.ofReal_mul (add_nonneg hK0 hS), ENNReal.ofReal_mul n.cast_nonneg,
      ofReal_measureReal, ofReal_measureReal, ENNReal.ofReal_natCast] at this
  have hPn : 0 < P n := ENNReal.toReal_pos hn (measure_ne_top _ _)
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
    simpa [h] using (bgwLaw_vertexCount_ne_zero_iff _).1 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  obtain ⟨j, hj⟩ : d ∣ n - 1 :=
    (Nat.modEq_iff_dvd' hn0).1 (modEq_offspringSpan_of_bgwLaw_vertexCount_ne_zero hn).symm
  obtain rfl : n = d * j + 1 := by omega
  rw [add_mul]
  rcases le_or_gt N j with hNj | hNj
  · exact le_add_of_le_of_nonneg (hK j hNj) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) (measureReal_le_one.trans ?_)
    calc 1 = (P (d * j + 1))⁻¹ * (1 * P (d * j + 1)) := by rw [one_mul, inv_mul_cancel₀ hPn.ne']
      _ ≤ _ := by
        gcongr
        exact single_le_sum (f := fun j ↦ (P (d * j + 1))⁻¹) (fun j _ ↦ hinv j)
          (mem_range.2 hNj)

end MeasureTheory.Measure
