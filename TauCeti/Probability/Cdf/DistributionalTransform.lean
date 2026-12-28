/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# The distributional transform

For an atomless law `μ` on `ℝ` the distribution function `F = cdf μ` carries `μ` to the uniform
law on `[0, 1]`. An atom of `μ` is a jump of `F`, and `F` then misses the levels inside the jump.
The distributional transform fills the jumps with an independent uniform variable: it is the
function `(y, v) ↦ F(y-) + v (F(y) - F(y-))` of a point `y` and a level `v`, where the left limit
`F(y-)` is the mass of `Iio y` and the jump `F(y) - F(y-)` is the mass of `{y}`.

If `Y` has law `μ` and `V` is independent of `Y` and uniform on `(0, 1)`, the transform of
`(Y, V)` is uniform on `[0, 1]`, whatever the atoms of `μ`; and almost surely it lies below the
level `F(x)` exactly when `Y ≤ x`. These two facts turn statements about laws with continuous
distribution functions into statements about all laws on `ℝ`, Sklar's theorem among them.

## Main definitions

* `MeasureTheory.Measure.distributionalTransform`: the function `(y, v) ↦ F(y-) + v (F(y) - F(y-))`.

## Main statements

* `MeasureTheory.Measure.map_distributionalTransform`: the distributional transform carries the
  product of `μ` and the uniform law on `(0, 1)` to the uniform law on `[0, 1]`;
* `MeasureTheory.Measure.ae_distributionalTransform_le_cdf_iff`: almost surely, the transform of
  `(y, v)` is at most `cdf μ x` exactly when `y ≤ x`.

## References

* L. Rüschendorf, *On the distributional transform, Sklar's theorem, and the empirical copula
  process*, J. Statist. Plann. Inference 139 (2009), 3921-3927, doi:10.1016/j.jspi.2009.05.030.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.Measure

variable {μ : Measure ℝ}

/-- The **distributional transform** of a law `μ` on `ℝ`, with distribution function `F`: the
function `(y, v) ↦ F(y-) + v (F(y) - F(y-))`, written with the masses of `Iio y` and `{y}`. -/
def distributionalTransform (μ : Measure ℝ) (p : ℝ × ℝ) : ℝ :=
  μ.real (Iio p.1) + p.2 * μ.real {p.1}

/-- Unfolding lemma for `MeasureTheory.Measure.distributionalTransform`. -/
theorem distributionalTransform_def (μ : Measure ℝ) (p : ℝ × ℝ) :
    μ.distributionalTransform p = μ.real (Iio p.1) + p.2 * μ.real {p.1} :=
  (rfl)

/-- The distributional transform of an atomless law is its distribution function. -/
@[simp]
theorem distributionalTransform_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (p : ℝ × ℝ) : μ.distributionalTransform p = cdf μ p.1 := by
  rw [distributionalTransform_def, cdf_eq_measureReal_Iio_add_measureReal_singleton,
    measureReal_def μ {p.1}, measure_singleton]
  simp

/-- The distributional transform is measurable. -/
@[fun_prop]
theorem measurable_distributionalTransform (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable μ.distributionalTransform := by
  have hIio : Measurable fun y ↦ μ.real (Iio y) :=
    Monotone.measurable fun _ _ h ↦ measureReal_mono (Iio_subset_Iio h)
  have hIic : Measurable fun y ↦ μ.real (Iic y) :=
    Monotone.measurable fun _ _ h ↦ measureReal_mono (Iic_subset_Iic.2 h)
  have hatom (y : ℝ) : μ.real {y} = μ.real (Iic y) - μ.real (Iio y) := by
    rw [← Iio_union_right, measureReal_union (by simp) (measurableSet_singleton y),
      add_sub_cancel_left]
  have hsingleton : Measurable fun y ↦ μ.real {y} := by
    simp only [hatom]
    exact hIic.sub hIio
  exact (hIio.comp measurable_fst).add (measurable_snd.mul (hsingleton.comp measurable_fst))

/-- For a level `v ≤ 1`, the distributional transform of `(y, v)` is at most `cdf μ y`. -/
theorem distributionalTransform_le_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ × ℝ}
    (hp : p.2 ≤ 1) : μ.distributionalTransform p ≤ cdf μ p.1 := by
  rw [distributionalTransform_def, cdf_eq_measureReal_Iio_add_measureReal_singleton]
  gcongr
  exact mul_le_of_le_one_left measureReal_nonneg hp

/-- Almost surely, a point above `x` has distributional transform strictly above `cdf μ x`. -/
theorem ae_cdf_lt_distributionalTransform (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ∀ᵐ p ∂μ.prod (volume.restrict (Ioo (0 : ℝ) 1)),
      x < p.1 → cdf μ x < μ.distributionalTransform p := by
  filter_upwards [quasiMeasurePreserving_fst.ae (ae_not_of_lt_of_cdf_eq μ x),
    quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with p hplateau hv hxp
  -- Otherwise the atom at `p.1` is null and `p.1` lies on the null plateau of `cdf μ` above `x`.
  by_contra! hle
  have hIio : cdf μ x ≤ μ.real (Iio p.1) := by
    rw [cdf_eq_real]
    exact measureReal_mono (Iic_subset_Iio.2 hxp)
  rw [distributionalTransform_def] at hle
  have hatom : μ.real {p.1} = 0 := by
    have := measureReal_nonneg (μ := μ) (s := {p.1})
    nlinarith [hv.1]
  refine hplateau ⟨hxp, (monotone_cdf μ hxp.le).antisymm ?_⟩
  rw [cdf_eq_measureReal_Iio_add_measureReal_singleton μ p.1]
  linarith [mul_eq_zero_of_right p.2 hatom]

/-- Almost surely, the distributional transform of `(y, v)` is at most `cdf μ x` exactly when
`y ≤ x`. -/
theorem ae_distributionalTransform_le_cdf_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ∀ᵐ p ∂μ.prod (volume.restrict (Ioo (0 : ℝ) 1)),
      μ.distributionalTransform p ≤ cdf μ x ↔ p.1 ≤ x := by
  filter_upwards [ae_cdf_lt_distributionalTransform μ x,
    quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with p hlt hv
  exact ⟨fun h ↦ not_lt.1 fun hx ↦ (hlt hx).not_ge h,
    fun h ↦ (μ.distributionalTransform_le_cdf hv.2.le).trans (monotone_cdf μ h)⟩

/-- The distributional transform is at most a level `t ∈ (0, 1)` with probability `t`. -/
private theorem measureReal_distributionalTransform_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (μ.prod (volume.restrict (Ioo (0 : ℝ) 1))).real {p | μ.distributionalTransform p ≤ t} = t := by
  set q := μ.quantile t
  set F := μ.real (Iio q)
  set s := μ.real {q}
  have hF : F ≤ t := μ.measureReal_Iio_quantile_le ht.1
  have hFs : t ≤ F + s :=
    (μ.le_cdf_quantile ht.2).trans_eq (μ.cdf_eq_measureReal_Iio_add_measureReal_singleton q)
  -- Up to a null set, the event is `y < q`, or `y = q` with `v` in the right part of the jump.
  have hae : {p | μ.distributionalTransform p ≤ t} =ᵐ[μ.prod (volume.restrict (Ioo (0 : ℝ) 1))]
      (Iio q ×ˢ univ ∪ {q} ×ˢ {v | F + v * s ≤ t} : Set (ℝ × ℝ)) := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_cdf_lt_distributionalTransform μ q,
      quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with p hlt hv
    simp only [mem_ofPred_eq, mem_union, mem_prod, mem_Iio, mem_univ, and_true, mem_singleton_iff]
    rcases lt_trichotomy p.1 q with h | h | h
    · simp only [h, h.ne, false_and, or_false, iff_true]
      exact (μ.distributionalTransform_le_cdf hv.2.le).trans
        ((lt_quantile_iff μ ht.1 ht.2).1 h).le
    · simp [distributionalTransform_def, h, F, s]
    · simp only [h.not_gt, h.ne', false_and, or_false, iff_false, not_le]
      exact (μ.le_cdf_quantile ht.2).trans_lt (hlt h)
  have hjump : s * (volume.restrict (Ioo (0 : ℝ) 1)).real {v | F + v * s ≤ t} = t - F := by
    rcases (measureReal_nonneg : 0 ≤ s).eq_or_lt with (hs : 0 = s) | (hs : 0 < s)
    · rw [← hs, zero_mul]
      linarith
    have hset : {v | F + v * s ≤ t} = Iic ((t - F) / s) := by
      ext v
      rw [mem_ofPred_eq, mem_Iic, le_div_iff₀ hs, le_sub_iff_add_le']
    have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
    rw [hset, restrict_Ioo_eq_restrict_Icc, ← cdf_eq_real,
      TauCeti.Probability.cdf_volume_restrict_Icc_zero_one
        ⟨div_nonneg (sub_nonneg.2 hF) hs.le, (div_le_one hs).2 (by linarith)⟩,
      mul_div_cancel₀ _ hs.ne']
  have hmeas : MeasurableSet {v | F + v * s ≤ t} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [measureReal_congr hae, measureReal_union _ ((measurableSet_singleton q).prod hmeas),
    measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one, hjump, add_sub_cancel]
  exact disjoint_left.2 fun p hp hp' ↦ (mem_Iio.1 hp.1).ne hp'.1

/-- **The distributional transform is uniform.** For every law `μ` on `ℝ`, atoms included, the
distributional transform carries the product of `μ` and the uniform law on `(0, 1)` to the uniform
law on `[0, 1]`. -/
@[simp]
theorem map_distributionalTransform (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (μ.prod (volume.restrict (Ioo (0 : ℝ) 1))).map μ.distributionalTransform =
      volume.restrict (Icc (0 : ℝ) 1) := by
  have hmeas := μ.measurable_distributionalTransform
  set ν := (μ.prod (volume.restrict (Ioo (0 : ℝ) 1))).map μ.distributionalTransform
  have : IsProbabilityMeasure ν :=
    (isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have hcdf {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : cdf ν t = t := by
    rw [cdf_eq_real, map_measureReal_apply hmeas measurableSet_Iic]
    exact μ.measureReal_distributionalTransform_le ht
  -- The quantile function of the image law is therefore the identity on `(0, 1)`.
  have hquantile {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ν.quantile t = t := by
    refine ((quantile_le_iff ν ht.1 ht.2).2 (hcdf ht).ge).antisymm (le_of_forall_lt fun x hx ↦ ?_)
    rw [lt_quantile_iff ν ht.1 ht.2]
    obtain ⟨y, hy, hyt⟩ := exists_between (max_lt hx ht.1)
    calc cdf ν x ≤ cdf ν y := monotone_cdf ν ((le_max_left _ _).trans hy.le)
      _ = y := hcdf ⟨(le_max_right _ _).trans_lt hy, hyt.trans ht.2⟩
      _ < t := hyt
  rw [← ν.map_quantile_volume_Ioo, ← restrict_Ioo_eq_restrict_Icc]
  refine (map_congr ?_).trans map_id
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hquantile ht

/-- The distributional transform, as a measure-preserving map from the product of `μ` and the
uniform law on `(0, 1)` to the uniform law on `[0, 1]`. -/
theorem measurePreserving_distributionalTransform (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving μ.distributionalTransform (μ.prod (volume.restrict (Ioo (0 : ℝ) 1)))
      (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨μ.measurable_distributionalTransform, μ.map_distributionalTransform⟩

end MeasureTheory.Measure
