/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Quantile.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# The distance to a measure

For a measure `μ` on a pseudometric space, the *mass radius* `μ.massRadius x u` is the infimum
of the radii `r ≥ 0` of closed balls about `x` of mass at least `u`, in `[0, ∞]`, and `∞` if
there is none. The *distance to the measure* at mass `m` is the root mean square of the mass
radii over the levels `u ∈ (0, m]`,
`μ.dtm m x = (m⁻¹ ∫₀^m (μ.massRadius x u) ^ 2 du) ^ (1 / 2)`.

## Main definitions

* `MeasureTheory.Measure.massRadius`: the mass radius.
* `MeasureTheory.Measure.dtm`: the distance to a measure.

## Main results

* `MeasureTheory.Measure.massRadius_ofReal_eq_ofReal_quantile`: for a probability measure and a
  level `u < 1`, the mass radius at `x` is the quantile at `u` of the law of `y ↦ d(x, y)`.
* `MeasureTheory.Measure.dtm_eq_eLpNorm`: the distance to a measure is an `L²` norm of the mass
  radius for the normalized Lebesgue measure on `(0, m]`.
* `MeasureTheory.Measure.dtm_le_add_edist`: the distance to a measure is `1`-Lipschitz, for every
  measure and every mass.
* `MeasureTheory.Measure.dtm_le_add_wassersteinEDist`: stability in the quadratic Wasserstein
  distance, `d_{μ,m}(x) ≤ d_{ν,m}(x) + m^{-1/2} W₂(μ, ν)` for a finite measure `μ` and every
  measure `ν`, with no moment hypothesis.

## Implementation notes

For a probability measure the mass radius is a quantile function, so the distance to the measure
is an `L²(0, m)` norm of a quantile function. Stability then follows from Minkowski's inequality,
the one-dimensional quantile formula for `W₂` (`TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub`)
and the contraction of `W₂` under the `1`-Lipschitz map `y ↦ d(x, y)`
(`TauCeti.wassersteinEDist_map_le_mul`). A finite measure of positive mass `c` reduces to this
case by scaling (`MeasureTheory.Measure.dtm_smul`, `TauCeti.wassersteinEDist_smul`). The
definitions and the stability proof are adapted from `CKSD/Geometry/Basic.lean` (`massRadius`,
`distanceToMeasure`) and
`CKSD/Geometry/Persistence/CechRips.lean` (`massRadius_eq_quantile_map_dist`,
`abs_distanceToMeasure_sub_le_wasserstein`) of lean-CKSD,
<https://github.com/bjbraams/lean-CKSD>, where they are real-valued and assume finite second
moments on a Euclidean space.

## References

* S. Y. Oudot, *Persistence Theory: From Quiver Representations to Data Analysis*, AMS 2015,
  Chapter 5, §6, p. 110.
* F. Chazal, D. Cohen-Steiner and Q. Mérigot, *Geometric inference for probability measures*,
  Found. Comput. Math. 11 (2011), 733–751.
-/

public section

noncomputable section

open Metric Set
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- The **mass radius** of `μ` at `x` and level `u`: the infimum of the radii `r ≥ 0` of closed
balls about `x` of mass at least `u`, in `[0, ∞]`, and `∞` if no such closed ball exists. -/
def massRadius (μ : Measure E) (x : E) (u : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : u ≤ μ (closedBall x r)), (r : ℝ≥0∞)

/-- The **distance to a measure** `μ` at mass `m`: the root mean square of the mass radii of `μ`
at `x` over the levels `u ∈ (0, m]`. For `m ≤ 0` it takes the junk value `0`
(`MeasureTheory.Measure.dtm_of_nonpos`). -/
def dtm (μ : Measure E) (m : ℝ) (x : E) : ℝ≥0∞ :=
  ((ENNReal.ofReal m)⁻¹ * ∫⁻ u in Ioc (0 : ℝ) m, massRadius μ x (ENNReal.ofReal u) ^ 2)
    ^ (1 / 2 : ℝ)

variable {μ : Measure E} {x y : E} {u : ℝ≥0∞} {m : ℝ}

/-- The defining formula of the mass radius. -/
theorem massRadius_def (μ : Measure E) (x : E) (u : ℝ≥0∞) :
    massRadius μ x u = ⨅ (r : ℝ≥0) (_ : u ≤ μ (closedBall x r)), (r : ℝ≥0∞) := (rfl)

/-- The defining formula of the distance to a measure. -/
theorem dtm_def (μ : Measure E) (m : ℝ) (x : E) :
    dtm μ m x = ((ENNReal.ofReal m)⁻¹ *
      ∫⁻ u in Ioc (0 : ℝ) m, massRadius μ x (ENNReal.ofReal u) ^ 2) ^ (1 / 2 : ℝ) := (rfl)

/-- The mass radius is at most the radius of every closed ball about `x` of mass at least `u`. -/
theorem massRadius_le {r : ℝ≥0} (h : u ≤ μ (closedBall x r)) : massRadius μ x u ≤ r :=
  iInf₂_le r h

/-- For a finite measure with measurable open sets, the mass radius is at most `r` exactly
when the closed ball of radius `r` has mass at least the level. -/
@[simp]
theorem massRadius_le_iff [OpensMeasurableSpace E] [IsFiniteMeasure μ] {r : ℝ≥0} :
    massRadius μ x u ≤ r ↔ u ≤ μ (closedBall x r) := by
  refine ⟨fun h ↦ ?_, massRadius_le⟩
  have hlim : Filter.Tendsto (fun s : ℝ ↦ μ (closedBall x s))
      (nhdsWithin (r : ℝ) (Ioi r)) (nhds (μ (closedBall x r))) := by
    rw [← biInter_gt_closedBall x (r : ℝ)]
    exact tendsto_measure_biInter_gt (fun _ _ ↦ measurableSet_closedBall.nullMeasurableSet)
      (fun _ _ _ hij ↦ closedBall_subset_closedBall hij)
      ⟨r + 1, by linarith, measure_ne_top _ _⟩
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  let s' : ℝ≥0 := ⟨s, r.coe_nonneg.trans hs.le⟩
  have hrs : (r : ℝ≥0∞) < (s' : ℝ≥0∞) := by
    exact_mod_cast hs
  obtain ⟨t, ht⟩ := iInf_lt_iff.1 (h.trans_lt hrs)
  obtain ⟨ht, hts⟩ := iInf_lt_iff.1 ht
  exact ht.trans (measure_mono (closedBall_subset_closedBall (by exact_mod_cast hts.le)))

/-- A lower bound for the mass radius is a lower bound for the radius of every closed ball about
`x` of mass at least `u`. -/
theorem le_massRadius_iff {a : ℝ≥0∞} :
    a ≤ massRadius μ x u ↔ ∀ r : ℝ≥0, u ≤ μ (closedBall x r) → a ≤ r :=
  le_iInf₂_iff

/-- At level `0` the mass radius is `0`. -/
@[simp]
theorem massRadius_zero_right : massRadius μ x 0 = 0 :=
  nonpos_iff_eq_zero.1 <| (massRadius_le (r := 0) zero_le).trans_eq ENNReal.coe_zero

/-- The mass radius is monotone in the level. -/
theorem monotone_massRadius (μ : Measure E) (x : E) : Monotone (massRadius μ x) :=
  fun _ _ huv ↦ biInf_mono fun _ h ↦ huv.trans h

/-- The mass radius is measurable in the level. -/
@[fun_prop]
theorem measurable_massRadius (μ : Measure E) (x : E) : Measurable (massRadius μ x) :=
  (monotone_massRadius μ x).measurable

/-- The mass radius is measurable as a function of a real level. -/
@[fun_prop]
theorem measurable_massRadius_ofReal (μ : Measure E) (x : E) :
    Measurable fun u : ℝ ↦ massRadius μ x (ENNReal.ofReal u) :=
  (measurable_massRadius μ x).comp ENNReal.measurable_ofReal

/-- Above the total mass the mass radius is `∞`. -/
theorem massRadius_eq_top (h : μ univ < u) : massRadius μ x u = ∞ :=
  iInf₂_eq_top.2 fun _ hr ↦ absurd (hr.trans (measure_mono (subset_univ _))) (not_le.2 h)

/-- Scaling the measure by a nonzero finite factor `c` divides the level by `c`. -/
theorem massRadius_smul {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) (μ : Measure E) (x : E)
    (u : ℝ≥0∞) : massRadius (c • μ) x u = massRadius μ x (u / c) := by
  simp only [massRadius_def, smul_apply, smul_eq_mul, ENNReal.div_le_iff' hc₀ hc]

/-- **The mass radius is `1`-Lipschitz in the centre.** -/
theorem massRadius_le_add_edist (μ : Measure E) (x y : E) (u : ℝ≥0∞) :
    massRadius μ x u ≤ massRadius μ y u + edist x y := by
  refine tsub_le_iff_right.1 (le_iInf₂ fun r hr ↦ tsub_le_iff_right.2 ?_)
  -- The closed ball about `y` of radius `r` lies in that about `x` of radius `r + d(x, y)`.
  have hsub : closedBall y r ⊆ closedBall x ↑(r + nnDist x y) := by
    rw [NNReal.coe_add, coe_nnDist]
    exact closedBall_subset_closedBall' (by rw [dist_comm])
  calc massRadius μ x u ≤ ↑(r + nnDist x y) := massRadius_le (hr.trans (measure_mono hsub))
    _ = r + edist x y := by rw [ENNReal.coe_add, eDist_nnDist]

/-- For a probability measure and a level `u < 1`, the mass radius at `x` is the quantile at level
`u` of the law of the distance `y ↦ d(x, y)`. At levels `u ≤ 0` both sides are `0`. -/
theorem massRadius_ofReal_eq_ofReal_quantile [OpensMeasurableSpace E] [IsProbabilityMeasure μ]
    (x : E) {u : ℝ} (hu1 : u < 1) :
    massRadius μ x (ENNReal.ofReal u) = ENNReal.ofReal ((μ.map (dist x)).quantile u) := by
  rcases le_or_gt u 0 with hu0 | hu0
  · simp [ENNReal.ofReal_of_nonpos hu0, quantile_of_nonpos _ hu0]
  set q := (μ.map (dist x)).quantile u
  have hd : Measurable (dist x) := by fun_prop
  -- A closed ball of radius `r ≥ 0` has mass at least `u` exactly when `q ≤ r`.
  have key (r : ℝ≥0) : ENNReal.ofReal u ≤ μ (closedBall x r) ↔ q ≤ r := by
    rw [quantile_le_iff _ hu0 hu1, ProbabilityTheory.cdf_eq_real, measureReal_def,
      map_apply hd measurableSet_Iic, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    have : dist x ⁻¹' Iic (r : ℝ) = closedBall x r := by ext; simp [dist_comm]
    rw [this]
  -- `ENNReal.ofReal q` is by definition the coercion of `q.toNNReal`.
  refine le_antisymm (massRadius_le (r := q.toNNReal) ((key _).2 (Real.le_coe_toNNReal q))) ?_
  exact le_massRadius_iff.2 fun r hr ↦
    ENNReal.ofReal_le_of_le_toReal (by simpa using (key r).1 hr)

/-- The distance to a measure at a nonpositive mass takes the junk value `0`. -/
@[simp]
theorem dtm_of_nonpos (μ : Measure E) (x : E) (hm : m ≤ 0) : dtm μ m x = 0 := by
  simp [dtm_def, Ioc_eq_empty (not_lt.2 hm)]

/-- **The distance to a measure as an `L²` norm.** The distance to `μ` at mass `m` is the `L²`
norm of the mass radius `u ↦ μ.massRadius x u` for the Lebesgue measure on `(0, m]` normalized by
`m⁻¹`. -/
theorem dtm_eq_eLpNorm (μ : Measure E) (m : ℝ) (x : E) :
    dtm μ m x = eLpNorm (fun u : ℝ ↦ massRadius μ x (ENNReal.ofReal u)) 2
      ((ENNReal.ofReal m)⁻¹ • volume.restrict (Ioc (0 : ℝ) m)) := by
  rw [dtm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (measurable_massRadius_ofReal μ x).aestronglyMeasurable,
    lintegral_smul_measure]
  simp only [eNorm_eq_self, ENNReal.toReal_ofNat, ENNReal.rpow_two, smul_eq_mul]

/-- If the mass `m` exceeds the total mass of `μ`, the distance to `μ` at mass `m` is `∞`. -/
theorem dtm_eq_top (μ : Measure E) (x : E) (h : μ univ < ENNReal.ofReal m) : dtm μ m x = ∞ := by
  have hμ : μ univ ≠ ∞ := (h.trans ENNReal.ofReal_lt_top).ne
  have hm : 0 < m := ENNReal.ofReal_pos.1 (zero_le.trans_lt h)
  set t := max (μ univ).toReal 0
  have htm : t < m := max_lt ((ENNReal.toReal_lt_of_lt_ofReal h)) hm
  -- On the levels `u ∈ (t, m)` the mass radius is `∞`.
  have hint : ∫⁻ u in Ioc (0 : ℝ) m, massRadius μ x (ENNReal.ofReal u) ^ 2 = ∞ := by
    refine top_unique (le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioc_self.trans
      (Ioc_subset_Ioc_left (le_max_right (μ univ).toReal 0)))))
    rw [setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [massRadius_eq_top ((ENNReal.lt_ofReal_iff_toReal_lt hμ).2
        ((le_max_left _ 0).trans_lt hu.1)), ENNReal.top_pow two_ne_zero]]
    rw [setLIntegral_const, Real.volume_Ioo, ENNReal.top_mul (ENNReal.ofReal_pos.2
      (sub_pos.2 htm)).ne']
  rw [dtm_def, hint, ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top),
    ENNReal.top_rpow_of_pos (by norm_num)]

/-- Scaling the measure by a nonzero finite factor `c` divides the mass by `c`. -/
theorem dtm_smul {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) (μ : Measure E) (m : ℝ) (x : E) :
    dtm (c • μ) m x = dtm μ (m / c.toReal) x := by
  set M := c.toReal
  have hM : 0 < M := ENNReal.toReal_pos hc₀ hc
  rcases le_or_gt m 0 with hm | hm
  · rw [dtm_of_nonpos _ _ hm, dtm_of_nonpos _ _ (div_nonpos_of_nonpos_of_nonneg hm hM.le)]
  have hg : Measurable (· / M) := measurable_id.div_const M
  have hfun : (fun u : ℝ ↦ massRadius (c • μ) x (ENNReal.ofReal u)) =
      (fun u : ℝ ↦ massRadius μ x (ENNReal.ofReal u)) ∘ (· / M) := by
    ext u
    simp [massRadius_smul hc₀ hc, ENNReal.ofReal_div_of_pos hM, M, ENNReal.ofReal_toReal hc]
  have hpre : (· / M) ⁻¹' Ioc (0 : ℝ) (m / M) = Ioc 0 m := by
    ext u
    simp [div_le_div_iff_of_pos_right hM, div_pos_iff_of_pos_right hM]
  rw [dtm_eq_eLpNorm, dtm_eq_eLpNorm, hfun,
    ← eLpNorm_map_measure (measurable_massRadius_ofReal μ x).aestronglyMeasurable hg.aemeasurable]
  congr 1
  rw [Measure.map_smul _ hg.aemeasurable, ← hpre, ← restrict_map hg measurableSet_Ioc]
  simp only [div_eq_mul_inv, Real.map_volume_mul_right (inv_ne_zero hM.ne'), inv_inv,
    abs_of_pos hM, restrict_smul, smul_smul]
  simp only [ENNReal.ofReal_mul hm.le, ENNReal.ofReal_inv_of_pos hM,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hm).ne')
      (Or.inl ENNReal.ofReal_ne_top), inv_inv]

/-- **The distance to a measure is `1`-Lipschitz**, for every measure and every mass. -/
theorem dtm_le_add_edist (μ : Measure E) (m : ℝ) (x y : E) :
    dtm μ m x ≤ dtm μ m y + edist x y := by
  rcases le_or_gt m 0 with hm | hm
  · simp [dtm_of_nonpos _ _ hm]
  rw [dtm_eq_eLpNorm, dtm_eq_eLpNorm]
  set ρ := (ENNReal.ofReal m)⁻¹ • volume.restrict (Ioc (0 : ℝ) m)
  have hρ : ρ univ = 1 := by
    simp [ρ, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hm).ne' ENNReal.ofReal_ne_top]
  calc eLpNorm (fun u : ℝ ↦ massRadius μ x (ENNReal.ofReal u)) 2 ρ
      ≤ eLpNorm ((fun u : ℝ ↦ massRadius μ y (ENNReal.ofReal u)) + fun _ ↦ edist x y) 2 ρ :=
        eLpNorm_mono_eNorm (measurable_massRadius_ofReal μ x).aestronglyMeasurable fun u ↦ by
          simpa using massRadius_le_add_edist μ x y _
    _ ≤ eLpNorm (fun u : ℝ ↦ massRadius μ y (ENNReal.ofReal u)) 2 ρ +
          eLpNorm (fun _ : ℝ ↦ edist x y) 2 ρ := eLpNorm_add_le one_le_two
    _ = _ := by simp [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top, hρ]

/-- For a probability measure and a mass `m ≤ 1`, the distance to the measure is the `L²` norm of
`u ↦ ENNReal.ofReal (q u)`, where `q` is the quantile function of the law of `y ↦ d(x, y)`, for
the Lebesgue measure on `(0, m]` normalized by `m⁻¹`. -/
theorem dtm_eq_eLpNorm_ofReal_quantile [OpensMeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (x : E) (hm1 : m ≤ 1) :
    dtm μ m x = eLpNorm (fun u ↦ ENNReal.ofReal ((μ.map (dist x)).quantile u)) 2
      ((ENNReal.ofReal m)⁻¹ • volume.restrict (Ioc (0 : ℝ) m)) := by
  rw [dtm_eq_eLpNorm]
  refine eLpNorm_congr_ae (ae_smul_measure ?_ _)
  have hae : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) m), u ∈ Ioo 0 m := by
    rw [← restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hae] with u hu
  exact massRadius_ofReal_eq_ofReal_quantile x (hu.2.trans_le hm1)

/-- Stability of the distance to a measure in `W₂` for probability measures: the case of
`MeasureTheory.Measure.dtm_le_add_wassersteinEDist` to which the general one is reduced by
scaling. -/
private theorem dtm_le_add_wassersteinEDist_of_isProbabilityMeasure [OpensMeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (m : ℝ) (x : E) :
    dtm μ m x ≤
      dtm ν m x + (ENNReal.ofReal m) ^ (-(1 / 2 : ℝ)) * TauCeti.wassersteinEDist 2 μ ν := by
  rcases le_or_gt m 1 with hm1 | hm1
  swap
  · simp [dtm_eq_top ν x (by simpa using hm1)]
  have hd : Measurable (dist x) := by fun_prop
  set Qμ := (μ.map (dist x)).quantile
  set Qν := (ν.map (dist x)).quantile
  set c := (ENNReal.ofReal m)⁻¹
  -- The `L²(0, m)` distance of the quantile functions is at most `W₂` of the laws of the distance,
  -- which is at most `W₂(μ, ν)`.
  have hW : eLpNorm (Qμ - Qν) 2 (volume.restrict (Ioc (0 : ℝ) m)) ≤
      TauCeti.wassersteinEDist 2 μ ν := by
    calc eLpNorm (Qμ - Qν) 2 (volume.restrict (Ioc (0 : ℝ) m))
        ≤ eLpNorm (Qμ - Qν) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
          refine eLpNorm_mono_measure _ ?_
          rw [restrict_congr_set Ioo_ae_eq_Ioc]
          exact restrict_mono (Ioc_subset_Ioc_right hm1) le_rfl
      _ = TauCeti.wassersteinEDist 2 (μ.map (dist x)) (ν.map (dist x)) :=
          (TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub one_le_two _ _).symm
      _ ≤ TauCeti.wassersteinEDist 2 μ ν := by
          simpa using TauCeti.wassersteinEDist_map_le_mul (p := 2) measurable_edist hd
            (LipschitzWith.dist_right x) μ ν
  have hQ : Measurable (Qμ - Qν) := (measurable_quantile _).sub (measurable_quantile _)
  rw [dtm_eq_eLpNorm_ofReal_quantile μ x hm1, dtm_eq_eLpNorm_ofReal_quantile ν x hm1]
  calc eLpNorm (fun u ↦ ENNReal.ofReal (Qμ u)) 2 (c • volume.restrict (Ioc (0 : ℝ) m))
      ≤ eLpNorm ((fun u ↦ ENNReal.ofReal (Qν u)) + fun u ↦ ‖(Qμ - Qν) u‖ₑ) 2
          (c • volume.restrict (Ioc (0 : ℝ) m)) :=
        eLpNorm_mono_eNorm (measurable_quantile _).ennreal_ofReal.aestronglyMeasurable
          fun u ↦ by simpa [eDist_eq_eNorm_sub] using
            LipschitzWith.id.ofReal_le_ofReal_add_mul_edist (Qμ u) (Qν u)
    _ ≤ eLpNorm (fun u ↦ ENNReal.ofReal (Qν u)) 2 (c • volume.restrict (Ioc (0 : ℝ) m)) +
          eLpNorm (fun u ↦ ‖(Qμ - Qν) u‖ₑ) 2 (c • volume.restrict (Ioc (0 : ℝ) m)) :=
        eLpNorm_add_le one_le_two
    _ ≤ _ := by
        rw [eLpNorm_eNorm _ hQ.aestronglyMeasurable]
        refine add_le_add le_rfl ?_
        rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top _ _ hQ.aestronglyMeasurable,
          smul_eq_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
        convert mul_le_mul_right hW _ using 3
        norm_num

/-- **Stability of the distance to a measure in `W₂`.** For a finite measure `μ`, every measure
`ν` and every mass `m`, `d_{μ,m}(x) ≤ d_{ν,m}(x) + m^{-1/2} W₂(μ, ν)`. No moment hypothesis is
needed: the bound is trivial when `W₂(μ, ν) = ∞`, in particular when `ν` has a different total
mass. For `m ≤ 0` the left side is the junk value `0`. -/
theorem dtm_le_add_wassersteinEDist [OpensMeasurableSpace E] (μ ν : Measure E) [IsFiniteMeasure μ]
    (m : ℝ) (x : E) :
    dtm μ m x ≤
      dtm ν m x + (ENNReal.ofReal m) ^ (-(1 / 2 : ℝ)) * TauCeti.wassersteinEDist 2 μ ν := by
  rcases le_or_gt m 0 with hm | hm
  · simp [dtm_of_nonpos _ _ hm]
  have hm' : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  by_cases hπ : ∃ π, TauCeti.IsCoupling π μ ν
  swap
  · rw [TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling hπ, ENNReal.mul_top
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hm') ENNReal.ofReal_ne_top).ne']
    simp
  obtain ⟨π, hπ⟩ := hπ
  have hμν : μ univ = ν univ := hπ.measure_univ_eq
  rcases eq_or_ne (μ univ) 0 with hc₀ | hc₀
  · rw [(measure_univ_eq_zero (μ := μ)).1 hc₀,
      (measure_univ_eq_zero (μ := ν)).1 (hμν.symm.trans hc₀)]
    exact le_self_add
  set c := μ univ
  have hc : c ≠ ∞ := measure_ne_top μ univ
  -- Normalize both measures to probability measures and scale back.
  have hμ : μ = c • (c⁻¹ • μ) := by rw [smul_smul, ENNReal.mul_inv_cancel hc₀ hc, one_smul]
  have hν : ν = c • (c⁻¹ • ν) := by rw [smul_smul, ENNReal.mul_inv_cancel hc₀ hc, one_smul]
  have : IsProbabilityMeasure (c⁻¹ • μ) := ⟨by simp [c, ENNReal.inv_mul_cancel hc₀ hc]⟩
  have : IsProbabilityMeasure (c⁻¹ • ν) := ⟨by simp [← hμν, c, ENNReal.inv_mul_cancel hc₀ hc]⟩
  have key := dtm_le_add_wassersteinEDist_of_isProbabilityMeasure (c⁻¹ • μ) (c⁻¹ • ν)
    (m / c.toReal) x
  rw [hμ, hν, dtm_smul hc₀ hc, dtm_smul hc₀ hc, TauCeti.wassersteinEDist_smul hc₀ hc]
  refine key.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hc₀ hc), ENNReal.ofReal_toReal hc]
  simp [div_eq_mul_inv, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 hc₀), ENNReal.inv_rpow, ENNReal.rpow_neg, ← mul_assoc]

end MeasureTheory.Measure
