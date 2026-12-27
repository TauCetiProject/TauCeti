/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.Probability.StochasticOrder.Dispersive
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Quantile.Map

/-!
# Dispersive and star orders within a location-scale family

For two nondecreasing affine images of the same nonconstant random variable, dispersion
compares the slopes. The cross-product defining the star order compares the products of
each intercept with the other slope. For a point mass all quantile spreads vanish.

* `TauCeti.dispersiveLE_map_const_add_const_mul_iff` allows different locations and zero
  scales.
* `TauCeti.starOrderLE_map_const_add_const_mul_iff` is the algebraic comparison, without
  restrictions on the support. In particular two nonnegative multiples of a positive
  variable are comparable in both directions.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- A probability law is a point mass exactly when all its interior quantiles agree. -/
theorem isDegenerate_iff_forall_quantile_eq :
    IsDegenerate μ ↔ ∀ u v : ℝ, 0 < u → u ≤ v → v < 1 → μ.quantile u = μ.quantile v := by
  rw [isDegenerate_iff]
  constructor
  · rintro ⟨x, rfl⟩ u v hu huv hv
    rw [Measure.quantile_dirac _ hu (huv.trans hv.le),
      Measure.quantile_dirac _ (hu.trans_le huv) hv.le]
  intro h
  let c := μ.quantile (1 / 2)
  have he : μ.quantile =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rcases le_total u (1 / 2) with hle | hle
    · exact h u _ hu.1 hle (by norm_num)
    · exact (h _ u (by norm_num) hle hu.2).symm
  refine ⟨c, ?_⟩
  have ht := Measure.map_congr (mβ := inferInstance) he
  rw [μ.map_quantile_volume_Ioo, Measure.map_const, measure_univ, one_smul] at ht
  exact ht

/-- A common quantile spread can be cancelled from a comparison unless the law is a point
mass. -/
private theorem forall_mul_quantile_sub_le_iff {a b : ℝ} :
    (∀ u v : ℝ, 0 < u → u ≤ v → v < 1 →
      a * (μ.quantile v - μ.quantile u) ≤ b * (μ.quantile v - μ.quantile u)) ↔
      a ≤ b ∨ IsDegenerate μ := by
  have hq {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :=
    μ.monotoneOn_quantile ⟨hu, huv.trans_lt hv⟩ ⟨hu.trans_le huv, hv⟩ huv
  rw [isDegenerate_iff_forall_quantile_eq]
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hn u v hu huv hv ↦ ?_
    exact (hq hu huv hv).eq_or_lt.resolve_right fun hlt ↦ hn
      (le_of_mul_le_mul_right (h u v hu huv hv) (sub_pos.mpr hlt))
  · rintro (hab | he) u v hu huv hv
    · exact mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr (hq hu huv hv))
    · rw [he u v hu huv hv, sub_self, mul_zero, mul_zero]

/-- Interior quantiles of a nondecreasing affine image, including zero slope. -/
private theorem quantile_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ)
    {d u : ℝ} (hd : 0 ≤ d) (hu : 0 < u) (hu' : u < 1) :
    (μ.map (fun x ↦ c + d * x)).quantile u = c + d * μ.quantile u :=
  Measure.quantile_map_of_monotone (monotone_const.add (monotone_id.const_mul hd))
    (by fun_prop) hu hu'

/-- In a nondegenerate location-scale family the dispersive order compares just the scales. -/
theorem dispersiveLE_map_const_add_const_mul_iff (m n : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    DispersiveLE (μ.map (fun x ↦ m + a * x)) (μ.map (fun x ↦ n + b * x)) ↔
      a ≤ b ∨ IsDegenerate μ := by
  rw [dispersiveLE_def, ← forall_mul_quantile_sub_le_iff]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ forall_congr' fun hu ↦
    forall_congr' fun huv ↦ forall_congr' fun hv ↦ ?_
  rw [quantile_affine μ m ha (hu.trans_le huv) hv,
    quantile_affine μ m ha hu (huv.trans_lt hv),
    quantile_affine μ n hb (hu.trans_le huv) hv,
    quantile_affine μ n hb hu (huv.trans_lt hv),
    add_sub_add_left_eq_sub,
    add_sub_add_left_eq_sub, mul_sub, mul_sub]

/-- The star comparison of two affine images reduces to comparing the two cross products of
intercept and slope, with equality of the cross products in the pure-scale case. -/
theorem starOrderLE_map_const_add_const_mul_iff (m n : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    StarOrderLE (μ.map (fun x ↦ m + a * x)) (μ.map (fun x ↦ n + b * x)) ↔
      n * a ≤ m * b ∨ IsDegenerate μ := by
  rw [starOrderLE_def, ← forall_mul_quantile_sub_le_iff]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ forall_congr' fun hu ↦
    forall_congr' fun huv ↦ forall_congr' fun hv ↦ ?_
  rw [quantile_affine μ m ha (hu.trans_le huv) hv,
    quantile_affine μ m ha hu (huv.trans_lt hv),
    quantile_affine μ n hb (hu.trans_le huv) hv,
    quantile_affine μ n hb hu (huv.trans_lt hv)]
  constructor <;> intro h <;> linarith only [h]

end TauCeti
