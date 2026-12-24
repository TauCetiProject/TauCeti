/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Forest
public import TauCeti.Probability.GaltonWatson.Kernel
import TauCeti.Analysis.PSeries.Tail
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.LocalLimit
import TauCeti.Probability.GaltonWatson.VertexCount
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.LocalLimit.LatticeBound

/-!
# Tail bounds for the size of critical Bienaymé–Galton–Watson trees and forests

Let `ν` be a critical offspring law of finite variance and let `|F_r|` be the total number of
vertices of `r` independent Bienaymé–Galton–Watson (BGW) trees, possibly infinite. Kemperman's
formula expresses `P(|F_r| = n)` through a sum of `n` offspring numbers. Together with bounds for
the point probabilities of this sum that are uniform in `n` and `r`, it gives estimates that hold
for every `r` and every `n ≥ 1`, not only in the limit, with constants that depend only on `ν`:

* `P(|F_r| = n) ≤ C r / (√n (n + r²))` and, for one tree, `P(|T| ≥ n) ≥ c / √n` with `c > 0`;
* `n P(|F_r| = n) ≤ C P(|F_r| ≥ n)`, and for one tree the converse `P(|T| ≥ n) ≤ C n P(|T| = n)`
  at the sizes `n` that `T` has with positive probability.

The last two compare conditioning a forest on having exactly `n` vertices with conditioning it on
having at least `n`. For one tree, `P(|T| = n) ≤ C / (n √n)` holds for every offspring law, and
`P(|T| ≥ n) ≤ C / √n` for every offspring law of mean at most `1` other than `δ₁`.

## Main results

* `MeasureTheory.Measure.exists_bgwForestLaw_real_sum_vertexCount_le`: the upper bound for
  `P(|F_r| = n)`.
* `MeasureTheory.Measure.exists_mul_sqrt_mul_bgwLaw_real_vertexCount_le`: the upper bound for
  `P(|T| = n)`, for every offspring law.
* `MeasureTheory.Measure.exists_le_sqrt_mul_bgwLaw_le_vertexCount` and
  `MeasureTheory.Measure.exists_sqrt_mul_bgwLaw_le_vertexCount_le`: the lower and upper bounds for
  `P(|T| ≥ n)`.
* `MeasureTheory.Measure.exists_natCast_mul_bgwForestLaw_sum_vertexCount_le`: exactly `n` vertices
  against at least `n` vertices, for a forest of any number of trees.
* `MeasureTheory.Measure.exists_bgwLaw_le_vertexCount_le`: at least `n` vertices against exactly
  `n` vertices, for one tree.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, arXiv:1109.4138v3, Lemma 3 and (12), p. 10, for the limits of these ratios
  when the number of trees is of order `√n` (there for a stable domain of attraction).
-/

public section

open Filter Finset ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-! ### Exactly `n` vertices -/

/-- The law of the letters, as integers, has the span of `ν` as maximal span. -/
private theorem hasMaximalSpan_map_natCast_eval_infinitePi (h0 : ν {0} ≠ 0)
    (hm : ν.offspringMean ≠ 0) :
    ((infinitePi fun _ : ℕ ↦ ν).map fun ω ↦ (ω 0 : ℤ)).HasMaximalSpan 0 ν.offspringSpan := by
  have hlaw : (infinitePi fun _ : ℕ ↦ ν).map (fun ω ↦ (ω 0 : ℤ)) = ν.map (Nat.cast : ℕ → ℤ) :=
    ((ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
      (f := (Nat.cast : ℕ → ℤ)) .of_discrete).map_eq 0
  rw [hlaw]
  exact hasMaximalSpan_map_natCast_offspringSpan h0
    (offspringSpan_pos_of_offspringMean_ne_zero hm).ne'

/-- The probability that `n` offspring numbers add up to `n - r`, on the space of sequences of
letters and with integer values. -/
private theorem infinitePi_real_setOf_sum_natCast_eq {n r : ℕ} (hr : r ≤ n) :
    (infinitePi fun _ : ℕ ↦ ν).real {ω | ∑ i ∈ range n, (ω i : ℤ) = (n : ℤ) - r} =
      (ν.convolutionPower n).real {n - r} := by
  have hset : {ω : ℕ → ℕ | ∑ i ∈ range n, (ω i : ℤ) = (n : ℤ) - r} =
      {ω | ∑ i ∈ range n, ω i ∈ ({n - r} : Set ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← Nat.cast_sum]
    omega
  rw [hset, measureReal_def, infinitePi_setOf_sum_mem ν (range n)
    MeasurableSet.of_discrete.nullMeasurableSet, card_range, ← measureReal_def]

/-- For `n ≥ 1` and `r ≤ n`, `n` offspring numbers add up to `n - r` with probability at most
`C √n / (n + r²)`. -/
private theorem exists_convolutionPower_real_sub_le (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (h0 : ν {0} ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n r : ℕ, r ≤ n →
      (n + (r : ℝ) ^ 2) * (ν.convolutionPower n).real {n - r} ≤ C * √(n : ℝ) := by
  have hiid := ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hcast := hiid.comp (f := (Nat.cast : ℕ → ℤ)) .of_discrete
  obtain ⟨C, hC⟩ := exists_add_sq_mul_measureReal_sum_le
    (P := infinitePi fun _ : ℕ ↦ ν) (fun i ω ↦ (ω i : ℤ))
    hcast.iIndepFun (fun i ↦ hcast.identDistrib i 0)
    (hasMaximalSpan_map_natCast_eval_infinitePi h0 (by simp [hcrit]))
    (by simpa using! hν.comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ ↦ ν) 0))
  have hint : ∫ k, (k : ℝ) ∂ν = 1 := by
    rw [integral_natCast_eq_toReal_lintegral, ← offspringMean_def, hcrit, ENNReal.toReal_one]
  have hmean : ∫ ω : ℕ → ℕ, (((ω 0 : ℕ) : ℤ) : ℝ) ∂infinitePi (fun _ : ℕ ↦ ν) = 1 := by
    simpa [hint] using
      (hiid.hasLaw 0).integral_comp (f := fun k : ℕ ↦ (k : ℝ)) .of_discrete
  refine ⟨C, by simpa using (mul_nonneg (by positivity) measureReal_nonneg).trans (hC 1 0),
    fun n r hr ↦ ?_⟩
  have h := hC n (n - r)
  rw [infinitePi_real_setOf_sum_natCast_eq hr, hmean] at h
  simpa using h

/-- A critical forest whose trees have no leaf does not have `n ≥ 1` vertices: the offspring number
is almost surely `1`, and every tree is infinite. -/
private theorem natCast_mul_bgwForestLaw_sum_vertexCount_eq_zero (hcrit : ν.offspringMean = 1)
    (h0 : ν {0} = 0) (r n : ℕ) :
    n * bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} = 0 := by
  obtain rfl := eq_dirac_one_of_offspringMean_le_one hcrit.le h0
  rcases le_or_gt r n with hr | hr
  · rw [natCast_mul_bgwForestLaw_sum_vertexCount _ hr, convolutionPower_dirac]
    rcases r.eq_zero_or_pos with rfl | hr0
    · simp
    · simp [show n ≠ n - r by omega]
  · simp [bgwForestLaw_sum_vertexCount_eq_zero_of_lt _ hr]

/-- For a critical offspring law of finite variance, a forest of `r` independent BGW trees has
`n ≥ 1` vertices with probability at most `C r / (√n (n + r²))`. -/
theorem exists_bgwForestLaw_real_sum_vertexCount_le (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∃ C : ℝ, ∀ n r : ℕ,
      (n + (r : ℝ) ^ 2) * (n * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n}) ≤
        C * r * √(n : ℝ) := by
  by_cases h0 : ν {0} = 0
  · refine ⟨0, fun n r ↦ ?_⟩
    have h := congrArg ENNReal.toReal
      (natCast_mul_bgwForestLaw_sum_vertexCount_eq_zero hcrit h0 r n)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at h
    simp [h]
  obtain ⟨C, hC0, hC⟩ := exists_convolutionPower_real_sub_le hcrit hν h0
  refine ⟨C, fun n r ↦ ?_⟩
  rcases le_or_gt r n with hr | hr
  · have hK := congrArg ENNReal.toReal (natCast_mul_bgwForestLaw_sum_vertexCount ν hr)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at hK
    calc _ = r * ((n + (r : ℝ) ^ 2) * (ν.convolutionPower n).real {n - r}) := by rw [hK]; ring
      _ ≤ r * (C * √(n : ℝ)) := mul_le_mul_of_nonneg_left (hC n r hr) r.cast_nonneg
      _ = C * r * √(n : ℝ) := by ring
  · rw [measureReal_def, bgwForestLaw_sum_vertexCount_eq_zero_of_lt _ hr]
    simp only [ENNReal.toReal_zero, mul_zero]
    positivity

/-! ### One tree -/

/-- A finite tree has a leaf, so the BGW tree has `n` vertices with probability `0` when the
offspring law does not charge `0`. -/
private theorem bgwLaw_vertexCount_eq_zero_of_apply_zero (h0 : ν {0} = 0) (n : ℕ) :
    bgwLaw ν {T | T.vertexCount = n} = 0 := by
  by_contra h
  obtain ⟨x, hx, hxν⟩ := (bgwLaw_vertexCount_ne_zero_iff ν).1 h
  have hle : ∑ _i : Fin n, 1 ≤ ∑ i, x i :=
    sum_le_sum fun i _ ↦ Nat.one_le_iff_ne_zero.2 fun hi ↦ hxν i (hi ▸ h0)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  omega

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
      (hasMaximalSpan_map_natCast_eval_infinitePi hν.1 hν.2)
    refine ⟨C, fun n ↦ ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using hC 0 1
    have hK := congrArg ENNReal.toReal (natCast_mul_bgwLaw_vertexCount ν hn)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at hK
    rw [mul_right_comm, hK, mul_comm, ← infinitePi_real_setOf_sum_natCast_eq hn]
    exact hC n _
  · refine ⟨1, fun n ↦ ?_⟩
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp
    · rw [measureReal_def, not_not.1 (mt (hpos hn) hν)]
      simp

/-- The number of vertices is a measurable function of the tree: it is infinite except at the finite
trees, and there are countably many of them. -/
private theorem measurable_vertexCount_locallyFiniteTree :
    Measurable LocallyFiniteTree.vertexCount := by
  refine measurable_const.measurable_of_countable_ne (f := fun _ ↦ ⊤) ?_
  simp only [ne_comm (a := (⊤ : ℕ∞)), LocallyFiniteTree.vertexCount_ne_top_iff]
  rw [← PlaneTree.range_toLocallyFinite]
  exact Set.countable_range _

private theorem bgwLaw_real_le_vertexCount_antitone :
    Antitone fun n : ℕ ↦ (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount} := by
  intro m n hmn
  refine measureReal_mono fun T hT ↦ ?_
  rw [Set.mem_ofPred_eq] at hT ⊢
  exact (Nat.cast_le.2 hmn).trans hT

private theorem bgwLaw_real_le_vertexCount_sub_succ (n : ℕ) :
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
    (measurable_vertexCount_locallyFiniteTree (measurableSet_singleton _)), add_sub_cancel_left]

private theorem tendsto_bgwLaw_real_le_vertexCount (hmean : ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) :
    Tendsto (fun n : ℕ ↦ (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : MeasurableSet {T : LocallyFiniteTree | (n : ℕ∞) ≤ T.vertexCount} :=
    measurable_vertexCount_locallyFiniteTree (.of_discrete (s := Set.Ici (n : ℕ∞)))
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

/-- The lower bound `P(|T| ≥ n) ≥ c / √n` for large `n`: the sizes `d j + 1` with `n ≤ j < 2 n`,
where `d` is the span, contribute at least this much by the local limit theorem. -/
private theorem exists_eventually_le_sqrt_mul_bgwLaw_le_vertexCount (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (h0 : ν {0} ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ √(n : ℝ) * (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount} := by
  set d := ν.offspringSpan
  have hd : 0 < d := offspringSpan_pos_of_offspringMean_ne_zero (ν := ν) (by simp [hcrit])
  have hL := offspringSpan_div_sqrt_variance_pos hcrit hν h0
  set L : ℝ := d / √(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν])
  set q : ℕ → ℝ := fun n ↦ (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}
  have hq : Antitone q := bgwLaw_real_le_vertexCount_antitone
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_bgwLaw_vertexCount ν hcrit).eventually (lt_mem_nhds (half_lt_self hL)))
  set c : ℝ := L / 2 * (2 * d : ℝ) ^ (-(3 / 2) : ℝ)
  refine ⟨c, by positivity, eventually_atTop.2 ⟨N + 1, fun n hNn' ↦ ?_⟩⟩
  have hn : n ≠ 0 := by omega
  have hNn : N ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hterm (i : ℕ) (hi : i ∈ range n) : L / 2 * (2 * d * n : ℝ) ^ (-(3 / 2) : ℝ) ≤
      q (d * (n + i) + 1) - q (d * (n + (i + 1)) + 1) := by
    rw [mem_range] at hi
    set j := n + i with hj
    have h := (hN j (hNn.trans (by omega))).le
    have hle : ((d * j + 1 : ℕ) : ℝ) ≤ 2 * d * n := by
      have : d * j + 1 ≤ 2 * d * n := by nlinarith
      exact_mod_cast this
    calc _ ≤ L / 2 * ((d * j + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
          gcongr ?_ * ?_
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
      _ ≤ (bgwLaw ν).real {T | T.vertexCount = (d * j + 1 : ℕ)} := by
          rwa [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_iff₀' (by positivity)]
      _ = q (d * j + 1) - q (d * j + 1 + 1) := (bgwLaw_real_le_vertexCount_sub_succ _).symm
      _ ≤ _ := sub_le_sub_left (hq (by nlinarith)) _
  have hsum : n * (L / 2 * (2 * d * n : ℝ) ^ (-(3 / 2) : ℝ)) ≤ q n := by
    calc _ = ∑ _i ∈ range n, L / 2 * (2 * d * n : ℝ) ^ (-(3 / 2) : ℝ) := by simp
      _ ≤ ∑ i ∈ range n, (q (d * (n + i) + 1) - q (d * (n + (i + 1)) + 1)) :=
          sum_le_sum hterm
      _ = q (d * n + 1) - q (d * (n + n) + 1) :=
          sum_range_sub' (fun i ↦ q (d * (n + i) + 1)) n
      _ ≤ q (d * n + 1) := sub_le_self _ measureReal_nonneg
      _ ≤ q n := hq (by nlinarith)
  calc c = √(n : ℝ) * (n * (L / 2 * (2 * d * n : ℝ) ^ (-(3 / 2) : ℝ))) := by
        have : √(n : ℝ) * n * (n : ℝ) ^ (-(3 / 2) : ℝ) = 1 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hn0.ne', ← Real.rpow_add hn0]
          norm_num
        rw [Real.mul_rpow (by positivity) hn0.le]
        linear_combination (-c) * this
    _ ≤ _ := by gcongr

/-- For a critical offspring law of finite variance, the BGW tree has at least `n` vertices with
probability at least `c / √n`, for some `c > 0` and every `n ≥ 1`. -/
theorem exists_le_sqrt_mul_bgwLaw_le_vertexCount (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, n ≠ 0 →
      c ≤ √(n : ℝ) * (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount} := by
  by_cases h0 : ν {0} = 0
  · -- No tree is finite.
    have hone (n : ℕ) : (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount} = 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have h := bgwLaw_real_le_vertexCount_sub_succ (ν := ν) n
        rw [ih, (measureReal_eq_zero_iff).2 (bgwLaw_vertexCount_eq_zero_of_apply_zero h0 n)] at h
        linarith
    refine ⟨1, one_pos, fun n hn ↦ ?_⟩
    rw [hone, mul_one, Real.one_le_sqrt]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  obtain ⟨c, hc, hlarge⟩ := exists_eventually_le_sqrt_mul_bgwLaw_le_vertexCount hcrit hν h0
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge
  set q : ℕ → ℝ := fun n ↦ (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}
  have hq : Antitone q := bgwLaw_real_le_vertexCount_antitone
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
private theorem exists_bgwLaw_real_succ_le_vertexCount_le (hmean : ν.offspringMean ≤ 1)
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
    have hq : Tendsto q atTop (𝓝 0) := tendsto_bgwLaw_real_le_vertexCount hmean h1
    simpa using (hq.comp (tendsto_atTop_mono (fun m ↦ Nat.le_add_left m (n + 1))
      tendsto_id)).const_sub (q (n + 1))
  refine le_of_tendsto' hlim fun m ↦ ?_
  calc q (n + 1) - q (n + 1 + m)
      = ∑ i ∈ range m, (q (n + 1 + i) - q (n + 1 + i + 1)) :=
        (sum_range_sub' (fun i ↦ q (n + 1 + i)) m).symm
    _ ≤ ∑ i ∈ range m, C * ((i + n + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [show n + 1 + i = i + n + 1 by ring]
        exact (bgwLaw_real_le_vertexCount_sub_succ _).trans_le (hP _)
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
theorem exists_sqrt_mul_bgwLaw_le_vertexCount_le (hmean : ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) :
    ∃ C : ℝ, ∀ n : ℕ,
      √(n : ℝ) * (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount} ≤ C := by
  obtain ⟨C, _hC0, htail⟩ := exists_bgwLaw_real_succ_le_vertexCount_le hmean h1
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

/-! ### Forests -/

/-- A forest of `r` independent BGW trees has at least `n` vertices as soon as one of its trees
does, which has probability `1 - (1 - P(|T| ≥ n)) ^ r`. -/
private theorem one_sub_pow_le_bgwForestLaw_real (r n : ℕ) :
    1 - (1 - (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}) ^ r ≤
      (bgwForestLaw ν r).real {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount} := by
  set q : ℕ → ℝ := fun n ↦ (bgwLaw ν).real {T | (n : ℕ∞) ≤ T.vertexCount}
  have hlt : (bgwLaw ν).real {T | ¬(n : ℕ∞) ≤ T.vertexCount} = 1 - q n :=
    probReal_compl_eq_one_sub
      (measurable_vertexCount_locallyFiniteTree (.of_discrete (s := Set.Ici (n : ℕ∞))))
  have hpow : (bgwForestLaw ν r).real {F | ¬(n : ℕ∞) ≤ ∑ i, (F i).vertexCount} ≤
      (1 - q n) ^ r := by
    calc _ ≤ (bgwForestLaw ν r).real
          (Set.univ.pi fun _ ↦ {T : LocallyFiniteTree | ¬(n : ℕ∞) ≤ T.vertexCount}) :=
          measureReal_mono fun F hF i _ ↦ mt (fun hi ↦ hi.trans
            (single_le_sum_of_canonicallyOrdered (f := fun i ↦ (F i).vertexCount) (mem_univ i))) hF
      _ = (bgwLaw ν).real {T | ¬(n : ℕ∞) ≤ T.vertexCount} ^ r := by
          simp [measureReal_def, bgwForestLaw_def, pi_pi]
      _ = _ := by rw [hlt]
  have huniv := measureReal_union_le (μ := bgwForestLaw ν r)
    {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount} {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount}ᶜ
  rw [Set.union_compl_self, probReal_univ, Set.compl_ofPred] at huniv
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

/-- **A forest with exactly `n` vertices against a forest with at least `n` vertices.** For a
critical offspring law of finite variance there is a constant `C` such that, for all `r` and `n`,
`n P(|F_r| = n) ≤ C P(|F_r| ≥ n)`, where `|F_r|` is the total number of vertices, possibly
infinite, of `r` independent BGW trees. -/
theorem exists_natCast_mul_bgwForestLaw_sum_vertexCount_le (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∃ C : ℝ≥0, ∀ r n : ℕ, n * bgwForestLaw ν r {F | ∑ i, (F i).vertexCount = n} ≤
      C * bgwForestLaw ν r {F | (n : ℕ∞) ≤ ∑ i, (F i).vertexCount} := by
  by_cases h0 : ν {0} = 0
  · exact ⟨0, fun r n ↦ by simp [natCast_mul_bgwForestLaw_sum_vertexCount_eq_zero hcrit h0 r n]⟩
  obtain ⟨C, hC⟩ := exists_bgwForestLaw_real_sum_vertexCount_le hcrit hν
  have hC0 : 0 ≤ C := by
    simpa using (mul_nonneg (by positivity) (by positivity)).trans (hC 1 1)
  obtain ⟨c, hc0, hc⟩ := exists_le_sqrt_mul_bgwLaw_le_vertexCount hcrit hν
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
private theorem exists_forall_ge_bgwLaw_real_le_vertexCount_le (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (h0 : ν {0} ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ j ≥ N,
      (bgwLaw ν).real {T | ((ν.offspringSpan * j + 1 : ℕ) : ℕ∞) ≤ T.vertexCount} ≤
        K * ((ν.offspringSpan * j + 1 : ℕ) *
          (bgwLaw ν).real {T | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)}) := by
  obtain ⟨C, hC⟩ := exists_sqrt_mul_bgwLaw_le_vertexCount_le hcrit.le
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
theorem exists_bgwLaw_le_vertexCount_le (hcrit : ν.offspringMean = 1)
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    ∃ C : ℝ≥0, ∀ n : ℕ, bgwLaw ν {T | T.vertexCount = n} ≠ 0 →
      bgwLaw ν {T | (n : ℕ∞) ≤ T.vertexCount} ≤ C * (n * bgwLaw ν {T | T.vertexCount = n}) := by
  by_cases h0 : ν {0} = 0
  · exact ⟨0, fun n hn ↦ (hn (bgwLaw_vertexCount_eq_zero_of_apply_zero h0 n)).elim⟩
  obtain ⟨K, hK0, N, hK⟩ := exists_forall_ge_bgwLaw_real_le_vertexCount_le hcrit hν h0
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
