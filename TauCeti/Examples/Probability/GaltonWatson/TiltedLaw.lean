/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.TiltedLaw.Critical
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.Poisson.SizeBias

/-!
# Examples: tilted laws of weight sequences and their critical tilts

Worked cases of `TauCeti.Probability.tiltedLaw` and of the criterion for a critical tilt.

* Poisson weights `w_k = 1/k!`: the tilted law at `r` has mean `r`, so the critical parameter is
  `1`, and all Poisson offspring laws of positive mean have the same size-conditioned trees. For
  mean `0` the size-conditioned law is zero from size `2` on.
* Constant weights: the critical parameter is `½`, and the critical law is geometric, with mass
  `2^(-k-1)` at `k`.
* `w_k = (k + 1)⁻²`: at the radius of convergence `1` the tilted law is a probability measure of
  infinite mean, and a critical tilt exists.
* `w_k = k!`: the radius of convergence is `0`, and no tilted law has a positive mean.
* `w_0 = w_1 = 1` and `w_k = 0` for `k ≥ 2`: the supremum of the means is `1`, but it is not
  attained. The hypothesis that `w` charges some `k ≥ 2` is needed for the existence.
* `w_2 = 1` and `w_k = 0` for `k ≠ 2`: the supremum of the means is `2`, but no tilted law has mean
  `1`. The hypothesis `w_0 ≠ 0` is needed for the existence.
* `w_1 = 1` and `w_k = 0` for `k ≠ 1`: every parameter `0 < t < ∞` is critical, and no tree has
  positive weight. When both hypotheses on the support of `w` are dropped, uniqueness can fail.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Examples 9.1, 9.2 and 9.8, pp. 26–31.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace TauCeti.Examples.TiltedLaw

/-! ### Poisson weights -/

/-- The Poisson weights tilted at `r` have mean `r`. -/
theorem offspringMean_tiltedLaw_inv_factorial (r : ℝ≥0) :
    (tiltedLaw (fun k ↦ (k ! : ℝ≥0∞)⁻¹) r).offspringMean = r := by
  rw [tiltedLaw_inv_factorial, Measure.offspringMean_def, lintegral_natCast_poissonMeasure]

/-- The critical parameter of the Poisson weights is `1`. -/
theorem offspringMean_tiltedLaw_inv_factorial_eq_one_iff {t : ℝ≥0∞} :
    (tiltedLaw (fun k ↦ (k ! : ℝ≥0∞)⁻¹) t).offspringMean = 1 ↔ t = 1 := by
  have h1 : (tiltedLaw (fun k ↦ (k ! : ℝ≥0∞)⁻¹) 1).offspringMean = 1 := by
    simpa using offspringMean_tiltedLaw_inv_factorial 1
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ h1⟩
  exact eq_of_offspringMean_tiltedLaw_eq zero_ne_one (by simp) (by simp) (h.trans h1.symm)
    (by simp [h])

/-- All Poisson offspring laws of positive mean have the same size-conditioned trees. -/
theorem sizeConditionedLaw_poissonMeasure {r : ℝ≥0} (hr : r ≠ 0) (n : ℕ) :
    (poissonMeasure r).sizeConditionedLaw n = (poissonMeasure 1).sizeConditionedLaw n := by
  have key (s : ℝ≥0) (hs : s ≠ 0) : (poissonMeasure s).sizeConditionedLaw n =
      PlaneTree.simplyGeneratedLaw (fun k ↦ (k ! : ℝ≥0∞)⁻¹) n := by
    obtain ⟨h0, hΦ, hΦ'⟩ := ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero
      ((offspringMean_tiltedLaw_inv_factorial s).trans_ne (ENNReal.coe_ne_zero.2 hs))
    rw [← tiltedLaw_inv_factorial, (sizeConditionedLaw_tiltedLaw _ h0 hΦ hΦ' n).2.1]
  rw [key r hr, key 1 one_ne_zero]

/-- The Poisson law of mean `0` is the point mass at `0`: its tree has one vertex, and the law
conditioned on a size `n ≥ 2`, for instance `n = 3`, is zero. -/
theorem sizeConditionedLaw_poissonMeasure_zero {n : ℕ} (hn : 2 ≤ n) :
    (poissonMeasure 0).sizeConditionedLaw n = 0 := by
  rw [Measure.sizeConditionedLaw_def, PlaneTree.simplyGeneratedLaw_eq_zero_iff]
  refine Or.inl ?_
  rw [PlaneTree.partitionFunction_def, tsum_eq_zero_iff]
  rintro ⟨t, ht⟩
  have hsum := t.sum_degrees_add_one
  obtain ⟨k, hk, hk0⟩ : ∃ k ∈ t.degrees, k ≠ 0 := by
    by_contra! h
    have := List.sum_eq_zero h
    lia
  rw [PlaneTree.weight_def]
  exact List.prod_eq_zero (List.mem_map.2 ⟨k, hk, by simp [poissonMeasure_singleton, hk0]⟩)

/-! ### Constant weights -/

/-- The constant weights tilted at `1 - p` give the geometric law of parameter `p`. -/
theorem tiltedLaw_one_eq_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    tiltedLaw (fun _ ↦ 1) (ENNReal.ofReal (1 - p)) = geometricMeasure p := by
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 (unitInterval.le_one p)
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [tiltedLaw_singleton, geometricMeasure_singleton hp]
  simp only [one_mul]
  rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp1, sub_sub_cancel,
    ENNReal.div_eq_inv_mul, inv_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hp1,
    mul_comm]

/-- The constant weights tilted at `½` have mass `2^(-k-1)` at `k`. -/
theorem tiltedLaw_one_half_singleton (k : ℕ) :
    tiltedLaw (fun _ ↦ 1) 2⁻¹ {k} = 2⁻¹ ^ (k + 1) := by
  rw [tiltedLaw_singleton]
  simp only [one_mul]
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, pow_succ, ENNReal.div_eq_inv_mul,
    mul_comm]

/-- The critical parameter of the constant weights is `½`. -/
theorem offspringMean_tiltedLaw_one_eq_one_iff {t : ℝ≥0∞} :
    (tiltedLaw (fun _ ↦ 1) t).offspringMean = 1 ↔ t = 2⁻¹ := by
  have h1 : (tiltedLaw (fun _ ↦ 1) 2⁻¹).offspringMean = 1 := by
    let p : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
    have hp : p ≠ 0 := by simp [p, ← unitInterval.coe_ne_zero]
    have h2 : ENNReal.ofReal (1 - p) = 2⁻¹ := by
      rw [show (1 - p : ℝ) = 2⁻¹ by norm_num [p], ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    rw [← h2, tiltedLaw_one_eq_geometricMeasure hp, Measure.offspringMean_def,
      lintegral_cast_geometricMeasure]
    norm_num [p]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ h1⟩
  exact eq_of_offspringMean_tiltedLaw_eq zero_ne_one (by simp) (by simp) (h.trans h1.symm)
    (by simp [h])

/-! ### An infinite mean at the radius of convergence -/

/-- For the weights `(k + 1)⁻²`, `Φ(1) = π² / 6`. -/
theorem tsum_inv_sq_mul_one_pow :
    ∑' k : ℕ, ((((k : ℝ≥0) + 1) ^ 2)⁻¹ : ℝ≥0) * (1 : ℝ≥0∞) ^ k =
      ENNReal.ofReal (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero] at h
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) h.summable]
  refine tsum_congr fun k ↦ ?_
  rw [one_pow, mul_one, ← ENNReal.ofReal_coe_nnreal]
  simp

-- For the weights `(k + 1)⁻²`, the tilted law at `1` is a probability measure.
example : IsProbabilityMeasure (tiltedLaw (fun k ↦ ((((k : ℝ≥0) + 1) ^ 2)⁻¹ : ℝ≥0)) 1) := by
  refine isProbabilityMeasure_tiltedLaw _ ?_ ?_ <;> rw [tsum_inv_sq_mul_one_pow]
  · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · exact ENNReal.ofReal_ne_top

/-- For the weights `(k + 1)⁻²`, the tilted law at `1` has infinite mean. -/
theorem offspringMean_tiltedLaw_inv_sq :
    (tiltedLaw (fun k ↦ ((((k : ℝ≥0) + 1) ^ 2)⁻¹ : ℝ≥0)) 1).offspringMean = ∞ := by
  have hdiv : ∑' k : ℕ, (((k : ℝ≥0) * (((k : ℝ≥0) + 1) ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞) = ∞ := by
    rw [ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
    intro h
    have h2 := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two |>.summable
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ((h.add h2).congr ?_))
    intro k
    push_cast
    field_simp
  rw [offspringMean_tiltedLaw, tsum_inv_sq_mul_one_pow]
  simp only [one_pow, mul_one]
  rw [show ∑' k : ℕ, (k : ℝ≥0∞) * ((((k : ℝ≥0) + 1) ^ 2)⁻¹ : ℝ≥0) = ∞ by
    simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using hdiv, ENNReal.top_div_of_ne_top
      ENNReal.ofReal_ne_top]

-- The weights `(k + 1)⁻²` have a unique critical tilt.
example : ∃! τ, (tiltedLaw (fun k ↦ ((((k : ℝ≥0) + 1) ^ 2)⁻¹ : ℝ≥0)) τ).offspringMean = 1 := by
  refine existsUnique_offspringMean_tiltedLaw_eq_one (by simp) le_rfl
    (ENNReal.coe_ne_zero.2 (by positivity)) ?_
  exact (offspringMean_tiltedLaw_inv_sq ▸ le_top).trans (le_iSup (fun t ↦ (tiltedLaw
    (fun k ↦ ((((k : ℝ≥0) + 1) ^ 2)⁻¹ : ℝ≥0)) t).offspringMean) 1)

/-! ### Radius of convergence zero -/

/-- For the weights `k!`, no tilted law has a positive mean. -/
theorem iSup_offspringMean_tiltedLaw_factorial :
    ⨆ t, (tiltedLaw (fun k ↦ ((k ! : ℝ≥0) : ℝ≥0∞)) t).offspringMean = 0 := by
  refine iSup_offspringMean_tiltedLaw_eq_zero_iff.2 (Or.inl ?_)
  refine FormalMultilinearSeries.ofScalars_radius_eq_zero_of_tendsto _ _ ?_
  refine (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  simp [Nat.factorial_succ, hn, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]

/-! ### The hypotheses of the criterion -/

/-- For `w_0 = w_1 = 1` and `w_k = 0` for `k ≥ 2`, the supremum of the means of the tilted laws
is `1`. -/
theorem iSup_offspringMean_tiltedLaw_ite_le_one :
    ⨆ t, (tiltedLaw (fun k ↦ if k ≤ 1 then 1 else 0) t).offspringMean = 1 := by
  rw [iSup_offspringMean_tiltedLaw_eq_iSup]
  · refine le_antisymm (iSup₂_le fun k hk ↦ ?_)
      (le_iSup₂_of_le 1 (by simp) (by simp))
    have : k ≤ 1 := by simpa using hk
    exact_mod_cast this
  · intro t ht
    rw [tsum_eq_sum (s := Finset.range 2) (by simp +contextual [Nat.lt_iff_add_one_le])]
    simp [Finset.sum_range_succ, ht]

/-- For `w_0 = w_1 = 1` and `w_k = 0` for `k ≥ 2`, no tilted law has mean one, although the
supremum of the means is `1`. -/
theorem offspringMean_tiltedLaw_ite_le_one_ne_one (t : ℝ≥0∞) :
    (tiltedLaw (fun k ↦ if k ≤ 1 then 1 else 0) t).offspringMean ≠ 1 := by
  intro h
  obtain ⟨-, -, hΦ⟩ := ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero
    (h.trans_ne one_ne_zero)
  have hΦ' : ∑' k, (if k ≤ 1 then 1 else 0) * t ^ k = 1 + t := by
    rw [tsum_eq_sum (s := Finset.range 2) (by simp +contextual [Nat.lt_iff_add_one_le])]
    simp [Finset.sum_range_succ]
  have hN : ∑' k : ℕ, (k : ℝ≥0∞) * (if k ≤ 1 then 1 else 0) * t ^ k = t := by
    rw [tsum_eq_single 1 (by intro k hk; rcases k with _ | _ | k <;> simp_all)]
    simp
  have ht : t ≠ ∞ := fun ht ↦ hΦ (by rw [hΦ', ht, add_top])
  rw [offspringMean_tiltedLaw, hΦ', hN, ENNReal.div_eq_one_iff (by simp) (by simp [ht])] at h
  exact (ENNReal.lt_add_right ht one_ne_zero).ne (h.trans (add_comm 1 t))

/-- For `w_m = 1` and `w_k = 0` for `k ≠ m`, the tilted law at every parameter `0 < t < ∞` has
mean `m`. For `m = 1`, every such parameter is critical. -/
theorem offspringMean_tiltedLaw_ite_eq (m : ℕ) {t : ℝ≥0∞} (ht0 : t ≠ 0) (ht : t ≠ ∞) :
    (tiltedLaw (fun k ↦ if k = m then 1 else 0) t).offspringMean = m := by
  rw [offspringMean_tiltedLaw, tsum_eq_single m (by simp +contextual),
    tsum_eq_single m (by simp +contextual)]
  simp [ENNReal.mul_div_cancel_right (pow_ne_zero m ht0) (ENNReal.pow_ne_top ht)]

/-- For `w_2 = 1` and `w_k = 0` for `k ≠ 2`, the supremum of the means of the tilted laws is
`2`. -/
theorem iSup_offspringMean_tiltedLaw_ite_eq_two :
    ⨆ t, (tiltedLaw (fun k ↦ if k = 2 then 1 else 0) t).offspringMean = 2 := by
  rw [iSup_offspringMean_tiltedLaw_eq_iSup]
  · simp
  · intro t ht
    rw [tsum_eq_single 2 (by simp +contextual)]
    simp [ht]

/-- For `w_2 = 1` and `w_k = 0` for `k ≠ 2`, no tilted law has mean one, although the supremum of
the means is `2`. -/
theorem offspringMean_tiltedLaw_ite_eq_two_ne_one (t : ℝ≥0∞) :
    (tiltedLaw (fun k ↦ if k = 2 then 1 else 0) t).offspringMean ≠ 1 := by
  intro h
  obtain ⟨ht0, -, hΦ⟩ := ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero
    (h.trans_ne one_ne_zero)
  have ht : t ≠ ∞ := by
    rintro rfl
    exact hΦ (tsum_eq_top_of_eq_top ⟨2, by simp⟩)
  rw [offspringMean_tiltedLaw_ite_eq 2 ht0 ht] at h
  norm_num at h

/-- For `w_1 = 1` and `w_k = 0` for `k ≠ 1`, every partition function vanishes, since a finite
tree has a leaf. -/
theorem partitionFunction_ite_eq_one (n : ℕ) :
    PlaneTree.partitionFunction (fun k ↦ if k = 1 then 1 else 0) n = 0 := by
  rw [PlaneTree.partitionFunction_def, tsum_eq_zero_iff]
  rintro ⟨t, -⟩
  have hleaf : 0 ∈ t.degrees := by
    by_contra h
    have h1 : t.degrees.length ≤ t.degrees.sum :=
      List.length_le_sum_of_one_le _ fun k hk ↦ Nat.one_le_iff_ne_zero.2 fun h0 ↦ h (h0 ▸ hk)
    have h2 := t.sum_degrees_add_one
    rw [t.length_degrees] at h1
    lia
  rw [PlaneTree.weight_def]
  exact List.prod_eq_zero (List.mem_map.2 ⟨0, hleaf, by simp⟩)

end TauCeti.Examples.TiltedLaw
