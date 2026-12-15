/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile

/-!
# The Fréchet–Hoeffding bounds

For a random vector with finitely many real coordinates, that is a probability measure `ν` on
`ι → ℝ` for a finite type `ι`, the joint distribution function `H x = ν.real (Set.Iic x)` is
squeezed between two functions of the marginal distribution functions
`F i = ProbabilityTheory.cdf (ν.map fun y ↦ y i)`:

`max (∑ i, F i (x i) - (d - 1)) 0 ≤ H x ≤ F i (x i)` for every `i`, where `d = Fintype.card ι`.

Both bounds are attained. The upper bound is attained, for any margins, by the *comonotone law*,
the joint law of the quantile functions of all margins read off one uniform variable; its joint
distribution function is the minimum of the marginal distribution functions. For two coordinates
the lower bound is attained by the *countermonotone law*, the joint law of the quantile of the
first margin at a uniform level `t` and the quantile of the second margin at `1 - t`.

These bounds are the starting point of the theory of copulas and of dependence bounds: the
comonotone law is the law of maximal positive dependence with given margins, and it reappears in
the characterisation of comonotonicity and in the covariance bounds of Hoeffding and Fréchet.

## Main definitions

* `TauCeti.frechetLower`: the Fréchet–Hoeffding lower bound
  `u ↦ max (∑ i, u i - (Fintype.card ι - 1)) 0`.
* `TauCeti.comonotoneLaw`: the joint law of `t ↦ ((μ i).quantile t)ᵢ` under the uniform law on
  the open unit interval.
* `TauCeti.countermonotoneLaw`: the joint law of `t ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)]`
  under the uniform law on the open unit interval.

## Main statements

* `MeasureTheory.Measure.measureReal_Iic_le_cdf_map`: the upper Fréchet–Hoeffding bound.
* `MeasureTheory.Measure.frechetLower_le_measureReal_Iic`: the lower Fréchet–Hoeffding bound.
* `TauCeti.comonotoneLaw_map_eval`, `TauCeti.comonotoneLaw_real_Iic`: the comonotone law has the
  prescribed margins and attains the upper bound.
* `TauCeti.countermonotoneLaw_map_eval_zero`, `TauCeti.countermonotoneLaw_map_eval_one`,
  `TauCeti.countermonotoneLaw_real_Iic`: the countermonotone law has the prescribed margins and
  attains the lower bound.

## References

* P. Embrechts, F. Lindskog and A. McNeil, *Modelling dependence with copulas and applications
  to risk management*, Handbook of Heavy Tailed Distributions in Finance, Elsevier, 2003,
  Theorem 2.3.
* P. Embrechts, A. McNeil and D. Straumann, *Correlation and dependency in risk management:
  properties and pitfalls*, preprint, ETH Zürich, 1998, equation (12) and Theorem 2.
-/

public section

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The **Fréchet–Hoeffding lower bound** `W u = max (∑ i, u i - (d - 1)) 0`, where
`d = Fintype.card ι`; the subtraction is computed in `ℝ`. -/
def frechetLower (u : ι → ℝ) : ℝ :=
  max (∑ i, u i - ((Fintype.card ι : ℝ) - 1)) 0

/-- The defining formula of `TauCeti.frechetLower`. The definition's body is not exposed, so this
is the lemma downstream modules should rewrite with. -/
theorem frechetLower_def (u : ι → ℝ) :
    frechetLower u = max (∑ i, u i - ((Fintype.card ι : ℝ) - 1)) 0 :=
  (rfl)

/-- The Fréchet–Hoeffding lower bound is nonnegative. -/
theorem frechetLower_nonneg (u : ι → ℝ) : 0 ≤ frechetLower u :=
  le_max_right _ _

/-- In two coordinates the Fréchet–Hoeffding lower bound is `max (u 0 + u 1 - 1) 0`. -/
theorem frechetLower_fin_two (u : Fin 2 → ℝ) : frechetLower u = max (u 0 + u 1 - 1) 0 := by
  rw [frechetLower_def, Fin.sum_univ_two, Fintype.card_fin]
  norm_num

end TauCeti

namespace MeasureTheory.Measure

variable {ι : Type*} (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]

/-- **The upper Fréchet–Hoeffding bound.** The joint distribution function of a law on `ι → ℝ`
lies below each of its marginal distribution functions. -/
theorem measureReal_Iic_le_cdf_map (x : ι → ℝ) (i : ι) :
    ν.real (Iic x) ≤ cdf (ν.map fun y ↦ y i) (x i) := by
  rw [cdf_map ν _ (measurable_pi_apply i).aemeasurable]
  exact measureReal_mono fun y hy ↦ hy i

/-- **The lower Fréchet–Hoeffding bound.** The joint distribution function of a law on `ι → ℝ`
lies above the Fréchet–Hoeffding lower bound of its marginal distribution functions. -/
theorem frechetLower_le_measureReal_Iic [Fintype ι] (x : ι → ℝ) :
    TauCeti.frechetLower (fun i ↦ cdf (ν.map fun y ↦ y i) (x i)) ≤ ν.real (Iic x) := by
  refine max_le ?_ measureReal_nonneg
  -- The complement of the orthant is the union of the half-spaces `{y | x i < y i}`, so the
  -- union bound gives `1 - H x ≤ ∑ i, (1 - F i (x i))`.
  have hcompl : (Iic x)ᶜ = ⋃ i, {y : ι → ℝ | x i < y i} := by
    ext y
    simp [Pi.le_def]
  have hslab (i : ι) :
      ν.real {y : ι → ℝ | x i < y i} = 1 - cdf (ν.map fun y ↦ y i) (x i) := by
    rw [cdf_map ν _ (measurable_pi_apply i).aemeasurable, ← probReal_compl_eq_one_sub
      (measurableSet_Iic.preimage (measurable_pi_apply i))]
    congr 1
    ext y
    simp
  have hunion := measureReal_iUnion_fintype_le (μ := ν) fun i ↦ {y : ι → ℝ | x i < y i}
  rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Iic] at hunion
  simp only [hslab, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hunion
  linarith

end MeasureTheory.Measure

namespace TauCeti

/-- The uniform law on the open unit interval gives a closed interval `[a, b]` with `0 ≤ a` and
`b ≤ 1` the mass `max (b - a) 0`; only the trace of the set on the open unit interval matters. -/
private theorem measureReal_restrict_Ioo_of_inter_eq {s : Set ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1) (hs : s ∩ Ioo 0 1 = Icc a b ∩ Ioo 0 1) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real s = max (b - a) 0 := by
  rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioo, hs, ← ENNReal.toReal_ofReal']
  congr 1
  refine le_antisymm ?_ ?_
  · exact (measure_mono inter_subset_left).trans Real.volume_Icc.le
  · rw [← Real.volume_Ioo]
    exact measure_mono fun t ht ↦
      ⟨Ioo_subset_Icc_self ht, ha.trans_lt ht.1, ht.2.trans_le hb⟩

variable {ι : Type*}

/-- The **comonotone law** with margins `μ i`: the joint law of the quantile functions
`(μ i).quantile`, all read off one uniform variable on the open unit interval. -/
def comonotoneLaw (μ : ι → Measure ℝ) : Measure (ι → ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map fun t i ↦ (μ i).quantile t

/-- The defining formula of `TauCeti.comonotoneLaw`. The definition's body is not exposed, so this
is the lemma downstream modules should rewrite with. -/
theorem comonotoneLaw_def (μ : ι → Measure ℝ) :
    comonotoneLaw μ = (volume.restrict (Ioo (0 : ℝ) 1)).map fun t i ↦ (μ i).quantile t :=
  (rfl)

private theorem measurable_quantile_pi (μ : ι → Measure ℝ) :
    Measurable fun t i ↦ (μ i).quantile t :=
  Measurable.of_eval fun i ↦ Measure.measurable_quantile (μ i)

/-- The comonotone law is a probability measure, whatever the measures `μ i`. -/
instance isProbabilityMeasure_comonotoneLaw (μ : ι → Measure ℝ) :
    IsProbabilityMeasure (comonotoneLaw μ) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact (Measure.isProbabilityMeasure_map_iff (measurable_quantile_pi μ).aemeasurable).2 this

/-- The `i`-th margin of the comonotone law with margins `μ` is `μ i`. -/
@[simp]
theorem comonotoneLaw_map_eval (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    (comonotoneLaw μ).map (fun y ↦ y i) = μ i := by
  rw [comonotoneLaw, Measure.map_map (measurable_pi_apply i) (measurable_quantile_pi μ)]
  exact Measure.map_quantile_volume_Ioo (μ i)

/-- **The comonotone law attains the upper Fréchet–Hoeffding bound.** The joint distribution
function of the comonotone law with margins `μ` is the minimum of the distribution functions
of the `μ i`. -/
@[simp]
theorem comonotoneLaw_real_Iic [Fintype ι] [Nonempty ι] (μ : ι → Measure ℝ) (x : ι → ℝ) :
    (comonotoneLaw μ).real (Iic x) =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ cdf (μ i) (x i) := by
  set m := Finset.univ.inf' Finset.univ_nonempty fun i ↦ cdf (μ i) (x i)
  have hm0 : 0 ≤ m := (Finset.le_inf'_iff _ _).2 fun i _ ↦ cdf_nonneg (μ i) (x i)
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hm1 : m ≤ 1 := (Finset.inf'_le _ (Finset.mem_univ j)).trans (cdf_le_one (μ j) (x j))
  rw [comonotoneLaw, map_measureReal_apply (measurable_quantile_pi μ) measurableSet_Iic]
  rw [measureReal_restrict_Ioo_of_inter_eq le_rfl hm1, sub_zero, max_eq_left hm0]
  -- For a level `t ∈ (0, 1)` the Galois property of the quantile turns `t` being sent into the
  -- orthant `Iic x` into `t ≤ cdf (μ i) (x i)` for every `i`, that is `t ≤ m`.
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_Ioo, Pi.le_def]
  constructor
  · rintro ⟨h, ht0, ht1⟩
    refine ⟨⟨ht0.le, (Finset.le_inf'_iff _ _).2 fun i _ ↦ ?_⟩, ht0, ht1⟩
    exact (Measure.quantile_le_iff (μ i) ht0 ht1).1 (h i)
  · rintro ⟨⟨-, htm⟩, ht0, ht1⟩
    refine ⟨fun i ↦ (Measure.quantile_le_iff (μ i) ht0 ht1).2 ?_, ht0, ht1⟩
    exact htm.trans (Finset.inf'_le _ (Finset.mem_univ i))

/-- The **countermonotone law** with margins `μ₁` and `μ₂`: the joint law of the quantile of
`μ₁` at a uniform level `t` on the open unit interval and the quantile of `μ₂` at `1 - t`. -/
def countermonotoneLaw (μ₁ μ₂ : Measure ℝ) : Measure (Fin 2 → ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map fun t ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)]

/-- The defining formula of `TauCeti.countermonotoneLaw`. The definition's body is not exposed, so
this is the lemma downstream modules should rewrite with. -/
theorem countermonotoneLaw_def (μ₁ μ₂ : Measure ℝ) :
    countermonotoneLaw μ₁ μ₂ =
      (volume.restrict (Ioo (0 : ℝ) 1)).map fun t ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)] :=
  (rfl)

private theorem measurable_countermonotone (μ₁ μ₂ : Measure ℝ) :
    Measurable fun t : ℝ ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)] := by
  refine Measurable.of_eval fun i ↦ ?_
  fin_cases i
  · exact Measure.measurable_quantile μ₁
  · exact (Measure.measurable_quantile μ₂).comp (measurable_const.sub measurable_id)

/-- The countermonotone law is a probability measure, whatever the measures `μ₁` and `μ₂`. -/
instance isProbabilityMeasure_countermonotoneLaw (μ₁ μ₂ : Measure ℝ) :
    IsProbabilityMeasure (countermonotoneLaw μ₁ μ₂) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact (Measure.isProbabilityMeasure_map_iff (measurable_countermonotone μ₁ μ₂).aemeasurable).2
    this

/-- The first margin of the countermonotone law with margins `μ₁` and `μ₂` is `μ₁`. -/
@[simp]
theorem countermonotoneLaw_map_eval_zero (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] :
    (countermonotoneLaw μ₁ μ₂).map (fun y ↦ y 0) = μ₁ := by
  rw [countermonotoneLaw, Measure.map_map (measurable_pi_apply 0)
    (measurable_countermonotone μ₁ μ₂)]
  exact Measure.map_quantile_volume_Ioo μ₁

/-- The second margin of the countermonotone law with margins `μ₁` and `μ₂` is `μ₂`: the
reflection `t ↦ 1 - t` preserves the uniform law on the open unit interval. -/
@[simp]
theorem countermonotoneLaw_map_eval_one (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₂] :
    (countermonotoneLaw μ₁ μ₂).map (fun y ↦ y 1) = μ₂ := by
  rw [countermonotoneLaw, Measure.map_map (measurable_pi_apply 1)
    (measurable_countermonotone μ₁ μ₂)]
  have hrefl : (volume.restrict (Ioo (0 : ℝ) 1)).map (fun t ↦ 1 - t) =
      volume.restrict (Ioo (0 : ℝ) 1) := by
    have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Ioo 0 1 = Ioo 0 1 := by
      ext t
      simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith
    have := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    rw [hpre] at this
    exact this.map_eq
  calc (volume.restrict (Ioo (0 : ℝ) 1)).map ((fun y : Fin 2 → ℝ ↦ y 1) ∘
        fun t ↦ ![μ₁.quantile t, μ₂.quantile (1 - t)])
      = ((volume.restrict (Ioo (0 : ℝ) 1)).map (fun t ↦ 1 - t)).map μ₂.quantile := by
        rw [Measure.map_map (Measure.measurable_quantile μ₂) (measurable_const_sub 1)]
        simp only [Function.comp_def, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    _ = μ₂ := by rw [hrefl, Measure.map_quantile_volume_Ioo]

/-- **The countermonotone law attains the lower Fréchet–Hoeffding bound.** The joint
distribution function of the countermonotone law with margins `μ₁` and `μ₂` is
`max (cdf μ₁ (x 0) + cdf μ₂ (x 1) - 1) 0`, the Fréchet–Hoeffding lower bound of the two
marginal distribution functions (`TauCeti.frechetLower_fin_two`). -/
@[simp]
theorem countermonotoneLaw_real_Iic (μ₁ μ₂ : Measure ℝ) (x : Fin 2 → ℝ) :
    (countermonotoneLaw μ₁ μ₂).real (Iic x) = max (cdf μ₁ (x 0) + cdf μ₂ (x 1) - 1) 0 := by
  rw [countermonotoneLaw, map_measureReal_apply (measurable_countermonotone μ₁ μ₂)
    measurableSet_Iic]
  rw [measureReal_restrict_Ioo_of_inter_eq (a := 1 - cdf μ₂ (x 1)) (b := cdf μ₁ (x 0))
    (sub_nonneg.2 (cdf_le_one μ₂ (x 1))) (cdf_le_one μ₁ (x 0))]
  · ring_nf
  -- For a level `t ∈ (0, 1)` also `1 - t ∈ (0, 1)`, and the Galois property of both quantiles
  -- turns `t` being sent into `Iic x` into `1 - cdf μ₂ (x 1) ≤ t ≤ cdf μ₁ (x 0)`.
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_Ioo, Pi.le_def, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨h0, h1⟩, ht0, ht1⟩
    rw [Measure.quantile_le_iff μ₁ ht0 ht1] at h0
    rw [Measure.quantile_le_iff μ₂ (by linarith) (by linarith)] at h1
    exact ⟨⟨by linarith, h0⟩, ht0, ht1⟩
  · rintro ⟨⟨h1, h0⟩, ht0, ht1⟩
    rw [Measure.quantile_le_iff μ₁ ht0 ht1, Measure.quantile_le_iff μ₂ (by linarith)
      (by linarith)]
    exact ⟨⟨h0, by linarith⟩, ht0, ht1⟩

end TauCeti
