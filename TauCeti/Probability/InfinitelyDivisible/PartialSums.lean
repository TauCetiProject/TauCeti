/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Probability.InfinitelyDivisible.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Concentration
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Tight.Basic

/-!
# Partial sums of rows of independent draws with tight sums

Let `ρ i` be probability laws on a finite-dimensional real normed space `E` and `k i`
natural numbers such that the laws `TauCeti.iidSumLaw (ρ i) (k i)` of the sums of `k i` independent
draws from `ρ i` form a tight set. Then the sums of fewer draws are controlled as well, uniformly in
`i`:

* the laws of the sums of `j ≤ T k i` draws form a tight set, for every `T`
  (`MeasureTheory.IsTightMeasureSet.iidSumLaw_of_le_mul`);
* the sums of `j ≤ a k i` draws are small in probability when `a` is small
  (`MeasureTheory.IsTightMeasureSet.exists_forall_iidSumLaw_le`).

The index type is arbitrary and nothing is assumed of the numbers `k i`, so no limit theorem for
the sums is involved. The tightness of the laws of the paths of random walks rests on these
estimates.

The proof is through characteristic functions. Where the characteristic function `φ ^ k` of the sum
of `k` draws stays within `1/2` of `1` on the segment from `0` to `t`, that of the sum of `j` draws
satisfies `k ‖1 - φ(t) ^ j‖ ≤ 3/2 j ‖1 - φ(t) ^ k‖`
(`MeasureTheory.Measure.mul_norm_one_sub_charFun_pow_le`). This is done for inner product spaces,
and transferred to normed spaces by `toEuclidean`.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace MeasureTheory

/-- **Comparison of the numbers of draws.** Let `φ` be the characteristic function of a probability
measure on a real inner product space. If `φ ^ k` stays within `1/2` of `1` on the segment from `0`
to `t`, then `k ‖1 - φ(t) ^ j‖ ≤ 3/2 j ‖1 - φ(t) ^ k‖` for every `j`. -/
theorem Measure.mul_norm_one_sub_charFun_pow_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {k : ℕ} {t : E}
    (hk : ∀ s ∈ Icc (0 : ℝ) 1, ‖1 - charFun μ (s • t) ^ k‖ ≤ 1 / 2) (j : ℕ) :
    k * ‖1 - charFun μ t ^ j‖ ≤ 3 / 2 * j * ‖1 - charFun μ t ^ k‖ := by
  have hcont : Continuous fun s : ℝ ↦ charFun μ (s • t) :=
    continuous_charFun_of_opensMeasurableSpace.comp (by fun_prop)
  simpa using hcont.continuousOn.mul_norm_one_sub_pow_le (T := 1) (by simp)
    (norm_charFun_le_one _) (by simpa [uIcc_of_le] using hk) j

namespace IsTightMeasureSet

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {ρ : ι → Measure E}
  [∀ i, IsProbabilityMeasure (ρ i)] {k : ι → ℕ}

/-- If the sums of `k i` draws from `ρ i` have tight laws, then near the origin the characteristic
functions of the sums of `j ≤ a k i` draws are within `a` times a small constant of `1`. -/
private theorem exists_forall_norm_one_sub_charFun_iidSumLaw_le
    (h : IsTightMeasureSet (range fun i ↦ iidSumLaw (ρ i) (k i))) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ a ≥ 0, ∀ i, ∀ j : ℕ, (j : ℝ) ≤ a * k i → ∀ t : E, ‖t‖ ≤ r →
      ‖1 - charFun (iidSumLaw (ρ i) j) t‖ ≤ a * η := by
  obtain ⟨r, hr, hrS⟩ := h.exists_forall_norm_one_sub_charFun_le
    (forall_mem_range.2 fun i ↦ inferInstance) (η := min (1 / 2) (2 / 3 * η)) (by positivity)
  simp only [forall_mem_range, charFun_iidSumLaw, le_min_iff] at hrS
  refine ⟨r, hr, fun a ha i j hj t ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (k i) with hk | hk
  · obtain rfl : j = 0 := by simpa [hk] using hj
    simpa using mul_nonneg ha hη.le
  rw [charFun_iidSumLaw]
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ‖1 - charFun (ρ i) (s • t) ^ k i‖ ≤ 1 / 2 := fun s hs ↦ by
    refine (hrS i _ ?_).1
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg t) hs.2).trans ht
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk : (0 : ℝ) < k i)
  calc k i * ‖1 - charFun (ρ i) t ^ j‖ ≤ 3 / 2 * j * ‖1 - charFun (ρ i) t ^ k i‖ :=
        (ρ i).mul_norm_one_sub_charFun_pow_le hseg j
    _ ≤ 3 / 2 * (a * k i) * (2 / 3 * η) := by gcongr; exact (hrS i t ht).2
    _ = k i * (a * η) := by ring

/-- `MeasureTheory.IsTightMeasureSet.iidSumLaw_of_le_mul` for inner product spaces. -/
private theorem iidSumLaw_of_le_mul_of_innerProductSpace
    (h : IsTightMeasureSet (range fun i ↦ iidSumLaw (ρ i) (k i))) (T : ℝ) :
    IsTightMeasureSet {μ | ∃ i, ∃ j : ℕ, (j : ℝ) ≤ T * k i ∧ iidSumLaw (ρ i) j = μ} := by
  refine (isTightMeasureSet_iff_forall_norm_one_sub_charFun_le ?_).2 fun η hη ↦ ?_
  · rintro _ ⟨i, j, -, rfl⟩
    infer_instance
  obtain ⟨r, hr, hrS⟩ := h.exists_forall_norm_one_sub_charFun_iidSumLaw_le (η := η / (|T| + 1))
    (by positivity)
  refine ⟨r, hr, ?_⟩
  rintro _ ⟨i, j, hj, rfl⟩ t ht
  have hj' : (j : ℝ) ≤ (|T| + 1) * k i :=
    hj.trans (by gcongr; linarith [le_abs_self T])
  exact (hrS _ (by positivity) i j hj' t ht).trans_eq (by field_simp)

/-- `MeasureTheory.IsTightMeasureSet.exists_forall_iidSumLaw_le` for inner product spaces. -/
private theorem exists_forall_iidSumLaw_le_of_innerProductSpace
    (h : IsTightMeasureSet (range fun i ↦ iidSumLaw (ρ i) (k i)))
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ a > 0, ∀ i, ∀ j : ℕ, (j : ℝ) ≤ a * k i → iidSumLaw (ρ i) j {x | ε ≤ ‖x‖} ≤ η := by
  obtain ⟨r, hr, hrS⟩ := h.exists_forall_norm_one_sub_charFun_iidSumLaw_le one_pos
  -- the characteristic functions of the sums of `j ≤ a k i` draws tend to `1` as `a → 0`,
  -- uniformly in `i` and `j`, near the origin and hence everywhere
  have hlim (t : E) : Tendsto (fun a : ℝ ↦ ⨆ p : {p : ι × ℕ // (p.2 : ℝ) ≤ a * k p.1},
      ‖1 - charFun (iidSumLaw (ρ p.val.1) p.val.2) t‖) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖t‖ / r) one_lt_two
    have hbound : Tendsto (fun a : ℝ ↦ √(2 * 4 ^ n * a)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun a : ℝ ↦ √(2 * 4 ^ n * a) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun a ↦ Real.iSup_nonneg fun p ↦ norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun a (ha : 0 < a) ↦ ?_) hbound
    refine Real.iSup_le (fun ⟨⟨i, j⟩, hj⟩ ↦ Real.le_sqrt_of_sq_le ?_) (Real.sqrt_nonneg _)
    have ht : ‖(2 ^ n : ℝ)⁻¹ • t‖ ≤ r := by
      rw [norm_smul, norm_inv, norm_pow, Real.norm_two, inv_mul_le_iff₀ (by positivity)]
      exact ((div_lt_iff₀ hr).1 hn).le
    have hsmall := hrS a ha.le i j hj _ ht
    rw [mul_one] at hsmall
    have h2 := (iidSumLaw (ρ i) j).norm_one_sub_charFun_two_pow_smul_sq_le n ((2 ^ n : ℝ)⁻¹ • t)
    rw [smul_inv_smul₀ (by positivity)] at h2
    exact h2.trans (by gcongr)
  have htail := tendsto_iSup_measure_norm_gt_of_tendsto_iSup_norm_one_sub_charFun hlim
    (half_pos hε)
  obtain ⟨a, ha, ha0⟩ := ((htail.eventually_le_const hη).and self_mem_nhdsWithin).exists
  refine ⟨a, ha0, fun i j hj ↦ ?_⟩
  have hsub : {x : E | ε ≤ ‖x‖} ⊆ {x | ε / 2 < ‖x‖} := fun x hx ↦ (half_lt_self hε).trans_le hx
  exact (measure_mono hsub).trans <| (le_iSup (fun p : {p : ι × ℕ // (p.2 : ℝ) ≤ a * k p.1} ↦
    iidSumLaw (ρ p.val.1) p.val.2 {x | ε / 2 < ‖x‖}) ⟨(i, j), hj⟩).trans ha

end InnerProductSpace

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The coordinate map to the Euclidean space sends sums of draws to sums of draws. -/
private theorem iidSumLaw_map_toEuclidean (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) :
    iidSumLaw (μ.map toEuclidean) n = (iidSumLaw μ n).map toEuclidean := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  exact iidSumLaw_map μ (toEuclidean (E := E)).toLinearEquiv.toLinearMap.toAddMonoidHom
    toEuclidean.continuous.measurable n

variable {ι : Type*} {ρ : ι → Measure E} [∀ i, IsProbabilityMeasure (ρ i)] {k : ι → ℕ}

/-- The coordinate map to the Euclidean space preserves the tightness of the laws of the sums. -/
private theorem iidSumLaw_toEuclidean
    (h : IsTightMeasureSet (range fun i ↦ iidSumLaw (ρ i) (k i))) :
    IsTightMeasureSet (range fun i ↦ iidSumLaw ((ρ i).map toEuclidean) (k i)) := by
  simpa only [iidSumLaw_map_toEuclidean, ← range_comp, Function.comp_def]
    using h.map toEuclidean.continuous

/-- If the sums of `k i` draws from `ρ i` have tight laws, then for every `T` so do the sums of
`j ≤ T k i` draws, for all `i` and `j` together. -/
theorem iidSumLaw_of_le_mul (h : IsTightMeasureSet (range fun i ↦ iidSumLaw (ρ i) (k i)))
    (T : ℝ) :
    IsTightMeasureSet {μ | ∃ i, ∃ j : ℕ, (j : ℝ) ≤ T * k i ∧ iidSumLaw (ρ i) j = μ} := by
  refine ((h.iidSumLaw_toEuclidean.iidSumLaw_of_le_mul_of_innerProductSpace T).map
    toEuclidean.symm.continuous).subset ?_
  rintro _ ⟨i, j, hj, rfl⟩
  refine ⟨_, ⟨i, j, hj, rfl⟩, ?_⟩
  rw [iidSumLaw_map_toEuclidean, Measure.map_map toEuclidean.symm.continuous.measurable
    toEuclidean.continuous.measurable, toEuclidean.symm_comp_self, Measure.map_id]

/-- If the sums of `k i` draws from `ρ i` have tight laws, then the sums of `j ≤ a k i` draws are
small in probability for small `a`, uniformly in `i` and `j`: for all `ε, η > 0` there is `a > 0`
such that their norms are at least `ε` with probability at most `η`. -/
theorem exists_forall_iidSumLaw_le (h : IsTightMeasureSet (range fun i ↦ iidSumLaw (ρ i) (k i)))
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ a > 0, ∀ i, ∀ j : ℕ, (j : ℝ) ≤ a * k i → iidSumLaw (ρ i) j {x | ε ≤ ‖x‖} ≤ η := by
  obtain ⟨C, hC, hbound⟩ := (toEuclidean (E := E)).symm.toContinuousLinearMap.bound
  obtain ⟨a, ha, haS⟩ := h.iidSumLaw_toEuclidean.exists_forall_iidSumLaw_le_of_innerProductSpace
    (div_pos hε hC) hη
  refine ⟨a, ha, fun i j hj ↦ le_trans ?_ (haS i j hj)⟩
  rw [iidSumLaw_map_toEuclidean, Measure.map_apply toEuclidean.continuous.measurable
    (measurableSet_le measurable_const measurable_norm)]
  refine measure_mono fun x (hx : ε ≤ ‖x‖) ↦ (div_le_iff₀' hC).2 (hx.trans ?_)
  simpa using hbound (toEuclidean x)

end NormedSpace

end IsTightMeasureSet

end MeasureTheory
