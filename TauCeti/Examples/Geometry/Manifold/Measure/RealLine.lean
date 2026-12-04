/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import TauCeti.MeasureTheory.Function.MemLpLoc.NormInv
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Examples: null sets, density measures and local `Lᵖ` on the real line

Checks for null sets, positive continuous density measures and local `Lᵖ` functions on a manifold
(`TauCeti.IsNullSet`, `TauCeti.IsPositiveDensityMeasure`, `TauCeti.MemLpLocM`), on the real line
seen as a manifold over itself.

* **Density measures.** Lebesgue measure `dx` is a positive continuous density measure
  (`TauCeti.RealLineMeasureCheck.isPositiveDensityMeasure_volume`), and so are `eˣ dx`
  (`TauCeti.RealLineMeasureCheck.expMeasure`) and `(2 + sin x) dx`
  (`TauCeti.RealLineMeasureCheck.sinMeasure`). The density `eˣ` is unbounded, yet `eˣ dx` has
  the same null sets as `dx`, namely the chartwise null sets
  (`TauCeti.RealLineMeasureCheck.isNullSet_iff_expMeasure_eq_zero`,
  `TauCeti.RealLineMeasureCheck.volume_eq_zero_iff_expMeasure_eq_zero`). Since
  `1 ≤ 2 + sin x ≤ 3`, the measures `dx` and `(2 + sin x) dx` have the same global `Lᵖ` functions
  with equivalent norms (`TauCeti.RealLineMeasureCheck.memLp_sinMeasure_iff`,
  `TauCeti.RealLineMeasureCheck.eLpNorm_le_eLpNorm_sinMeasure`,
  `TauCeti.RealLineMeasureCheck.eLpNorm_sinMeasure_le`).
* **Local versus global `Lᵖ`.** The constant `1` is locally `Lᵖ` for every `p`, but for
  `0 < p < ∞` it is not in `Lᵖ(eˣ dx)`, since `∫ eˣ dx = ∞`
  (`TauCeti.RealLineMeasureCheck.not_memLp_one_expMeasure`); at `p = ∞` it is, with
  `‖1‖_{L^∞} = 1` (`TauCeti.RealLineMeasureCheck.eLpNorm_one_top_expMeasure`). So the global
  `Lᵖ` spaces of `dx` and `eˣ dx` differ while their local `Lᵖ` classes agree.
* **A singular power.** `|x|^{-1/2}` is locally `Lᵖ` exactly for `p < 2`
  (`TauCeti.RealLineMeasureCheck.memLpLocM_abs_rpow_neg_half_iff`), and is then locally `Lᵖ` in
  every chart of the `C¹` maximal atlas
  (`TauCeti.RealLineMeasureCheck.memLpLoc_extend_abs_rpow_neg_half`).
* **Charts must be `C¹` diffeomorphisms.** `u(x) = |x|^{-1/3}` is locally `L²`
  (`TauCeti.RealLineMeasureCheck.memLpLocM_abs_rpow_neg_third`), with
  `∫_{-1}^{1} |x|^{-2/3} dx = 6` (`TauCeti.RealLineMeasureCheck.integral_abs_rpow_neg_two_thirds`).
  Composed with the homeomorphism `y ↦ y³`, which is not a `C¹` diffeomorphism at `0`, it becomes
  `|y|⁻¹` (`TauCeti.RealLineMeasureCheck.abs_rpow_neg_third_comp_cube`), which is not locally
  integrable (`TauCeti.RealLineMeasureCheck.not_memLpLoc_abs_inv`).
* **Null sets and preimages.** A point is null and the line is not
  (`TauCeti.RealLineMeasureCheck.isNullSet_singleton`,
  `TauCeti.RealLineMeasureCheck.not_isNullSet_univ`), so a constant map `ℝ → ℝ` has a non-null
  preimage of a null set (`TauCeti.RealLineMeasureCheck.not_isNullSet_preimage_const`). For the
  covering `t ↦ e^{2πit}` of the circle, the preimage of a point is `ℤ`
  (`TauCeti.RealLineMeasureCheck.preimage_circleExp_one`), which is null
  (`TauCeti.RealLineMeasureCheck.isNullSet_range_intCast`).
-/

public section

noncomputable section

open MeasureTheory Set Real
open scoped ENNReal Manifold Topology

namespace TauCeti.RealLineMeasureCheck

/-! ### Density measures on the line -/

/-- Lebesgue measure on the real line is a positive continuous density measure. -/
theorem isPositiveDensityMeasure_volume :
    IsPositiveDensityMeasure 𝓘(ℝ, ℝ) (volume : Measure ℝ) :=
  hasSmoothPositiveDensity_volume.isPositiveDensityMeasure

/-- The measure `eˣ dx` on the real line. -/
def expMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (exp x)

/-- The measure `(2 + sin x) dx` on the real line. -/
def sinMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (2 + sin x)

/-- `eˣ dx` is a positive continuous density measure. -/
theorem isPositiveDensityMeasure_expMeasure : IsPositiveDensityMeasure 𝓘(ℝ, ℝ) expMeasure :=
  isPositiveDensityMeasure_volume.withDensity continuous_exp exp_pos

/-- `(2 + sin x) dx` is a positive continuous density measure. -/
theorem isPositiveDensityMeasure_sinMeasure : IsPositiveDensityMeasure 𝓘(ℝ, ℝ) sinMeasure :=
  isPositiveDensityMeasure_volume.withDensity (continuous_const.add continuous_sin)
    fun x ↦ by linarith [neg_one_le_sin x]

/-- The null sets of `eˣ dx` are the chartwise null sets of the line. -/
theorem isNullSet_iff_expMeasure_eq_zero {s : Set ℝ} :
    IsNullSet 𝓘(ℝ, ℝ) s ↔ expMeasure s = 0 :=
  isPositiveDensityMeasure_expMeasure.isNullSet_iff_measure_eq_zero

/-- Although the density `eˣ` is unbounded, `dx` and `eˣ dx` have the same null sets. -/
theorem volume_eq_zero_iff_expMeasure_eq_zero {s : Set ℝ} :
    volume s = 0 ↔ expMeasure s = 0 := by
  rw [← isNullSet_iff_expMeasure_eq_zero,
    isPositiveDensityMeasure_volume.isNullSet_iff_measure_eq_zero]

/-- `dx ≤ (2 + sin x) dx`, since `1 ≤ 2 + sin x`. -/
theorem volume_le_sinMeasure : (volume : Measure ℝ) ≤ sinMeasure := by
  conv_lhs => rw [← withDensity_one (μ := (volume : Measure ℝ))]
  refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 2 + sin x by linarith [neg_one_le_sin x])

/-- `(2 + sin x) dx ≤ 3 dx`, since `2 + sin x ≤ 3`. -/
theorem sinMeasure_le : sinMeasure ≤ (3 : ℝ≥0∞) • (volume : Measure ℝ) := by
  rw [← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
  have h := ENNReal.ofReal_le_ofReal (show 2 + sin x ≤ 3 by linarith [sin_le_one x])
  simpa using h

/-- `dx` and `(2 + sin x) dx` have the same global `Lᵖ` functions. -/
theorem memLp_sinMeasure_iff {p : ℝ≥0∞} {u : ℝ → ℝ} :
    MemLp u p sinMeasure ↔ MemLp u p volume :=
  ⟨fun h ↦ h.of_measure_le_smul ENNReal.one_ne_top (by rw [one_smul]; exact volume_le_sinMeasure),
    fun h ↦ h.of_measure_le_smul (by simp) sinMeasure_le⟩

/-- The lower comparison of the `Lᵖ` norms of `dx` and `(2 + sin x) dx`. -/
theorem eLpNorm_le_eLpNorm_sinMeasure {p : ℝ≥0∞} (u : ℝ → ℝ) :
    eLpNorm u p volume ≤ eLpNorm u p sinMeasure :=
  eLpNorm_mono_measure u volume_le_sinMeasure

/-- The upper comparison of the `Lᵖ` norms of `(2 + sin x) dx` and `dx`. -/
theorem eLpNorm_sinMeasure_le {p : ℝ≥0∞} (u : ℝ → ℝ) :
    eLpNorm u p sinMeasure ≤ (3 : ℝ≥0∞) ^ (1 / p).toReal * eLpNorm u p volume :=
  eLpNorm_le_of_measure_le_smul sinMeasure_le

/-! ### Local versus global `Lᵖ` -/

/-- The total mass of `eˣ dx` is infinite. -/
theorem expMeasure_univ : expMeasure univ = ∞ := by
  refine top_le_iff.1 ?_
  calc (∞ : ℝ≥0∞) = volume (Ici (0 : ℝ)) := by simp
    _ ≤ expMeasure (Ici 0) := by
        rw [expMeasure, withDensity_apply _ measurableSet_Ici]
        calc volume (Ici (0 : ℝ)) = ∫⁻ _ in Ici (0 : ℝ), 1 := by simp
          _ ≤ ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (exp x) := by
              refine setLIntegral_mono (by fun_prop) fun x hx ↦ ?_
              simpa using ENNReal.ofReal_le_ofReal (one_le_exp (mem_Ici.1 hx))
    _ ≤ expMeasure univ := measure_mono (subset_univ _)

/-- The constant `1` is locally `Lᵖ` on the line for every `p`. -/
theorem memLpLocM_one {p : ℝ≥0∞} : MemLpLocM 𝓘(ℝ, ℝ) p (fun _ : ℝ ↦ (1 : ℝ)) :=
  memLpLocM_const 1

/-- For `0 < p < ∞`, the constant `1` is not in `Lᵖ(eˣ dx)`. -/
theorem not_memLp_one_expMeasure {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    ¬ MemLp (fun _ : ℝ ↦ (1 : ℝ)) p expMeasure := by
  rw [memLp_const_iff hp0 hp, expMeasure_univ]
  simp

/-- The `L^∞(eˣ dx)` norm of the constant `1` is `1`. -/
theorem eLpNorm_one_top_expMeasure : eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) ∞ expMeasure = 1 := by
  have h : expMeasure ≠ 0 := fun h ↦ by simpa [h] using expMeasure_univ
  simp [eLpNorm_const _ ENNReal.top_ne_zero h]

/-! ### A singular power -/

private theorem memLpLoc_univ_abs_rpow_iff {p : ℝ≥0∞} (hp : p ≠ ∞) {s : ℝ} :
    MemLpLoc p univ (fun x : ℝ ↦ |x| ^ s) ↔ -1 < s * p.toReal := by
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  simp only [← Real.norm_eq_abs]
  constructor
  · intro h
    have hK := memLpLoc_iff.1 h (Metric.closedBall 0 1) (subset_univ _)
      (isCompact_closedBall 0 1)
    rw [Metric.isBounded_closedBall.memLp_norm_rpow_restrict_iff
      (Metric.closedBall_mem_nhds 0 one_pos) hp, hfin] at hK
    exact hK
  · intro h
    refine memLpLoc_iff.2 fun K _ hK ↦ ?_
    exact hK.isBounded.memLp_norm_rpow_restrict hp (by rwa [hfin])

/-- `|x|^{-1/2}` is locally `Lᵖ` on the line exactly for `p < 2`. -/
theorem memLpLocM_abs_rpow_neg_half_iff {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLpLocM 𝓘(ℝ, ℝ) p (fun x : ℝ ↦ |x| ^ (-1 / 2 : ℝ)) ↔ p < 2 := by
  rw [memLpLocM_modelWithCornersSelf_iff, memLpLoc_univ_abs_rpow_iff hp]
  rw [← ENNReal.toReal_lt_toReal hp (by simp), ENNReal.toReal_ofNat]
  constructor <;> intro h <;> linarith

/-- For `p < 2`, `|x|^{-1/2}` is locally `Lᵖ` in every chart of the `C¹` maximal atlas of the
line, not only in the identity chart. -/
theorem memLpLoc_extend_abs_rpow_neg_half {p : ℝ≥0∞} (hp : p < 2)
    {e : OpenPartialHomeomorph ℝ ℝ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) 1 ℝ) :
    MemLpLoc p (e.extend 𝓘(ℝ, ℝ)).target
      ((fun x : ℝ ↦ |x| ^ (-1 / 2 : ℝ)) ∘ (e.extend 𝓘(ℝ, ℝ)).symm) :=
  ((memLpLocM_abs_rpow_neg_half_iff (hp.trans_le le_top).ne).2 hp).memLpLoc_extend he

/-! ### Charts must be `C¹` diffeomorphisms -/

/-- `|x|^{-1/3}` is locally `L²` on the line. -/
theorem memLpLocM_abs_rpow_neg_third :
    MemLpLocM 𝓘(ℝ, ℝ) 2 (fun x : ℝ ↦ |x| ^ (-1 / 3 : ℝ)) := by
  rw [memLpLocM_modelWithCornersSelf_iff, memLpLoc_univ_abs_rpow_iff (by simp)]
  norm_num

/-- `∫_{-1}^{1} |x|^{-2/3} dx = 6`. -/
theorem integral_abs_rpow_neg_two_thirds : ∫ x in (-1 : ℝ)..1, |x| ^ (-2 / 3 : ℝ) = 6 := by
  have h := integral_norm_rpow_ball (E := ℝ) (mu := volume) (s := -2 / 3) (by norm_num)
    zero_le_one
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  rw [Real.ball_eq_Ioo, Real.volume_real_Ioo] at h
  simp only [Real.norm_eq_abs] at h
  norm_num at h
  rw [show (-2 / 3 : ℝ) = -(2 / 3) by ring, h]

/-- Composing `|x|^{-1/3}` with the homeomorphism `y ↦ y³` gives `|y|⁻¹`. -/
theorem abs_rpow_neg_third_comp_cube :
    (fun x : ℝ ↦ |x| ^ (-1 / 3 : ℝ)) ∘ (fun y : ℝ ↦ y ^ 3) = fun y ↦ |y|⁻¹ := by
  ext y
  simp only [Function.comp_apply, abs_pow]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg y)]
  norm_num [Real.rpow_neg_one]

/-- `|y|⁻¹` is not locally integrable on the line. -/
theorem not_memLpLoc_abs_inv : ¬ MemLpLoc 1 univ (fun y : ℝ ↦ |y|⁻¹) := by
  simp only [← Real.norm_eq_abs]
  rw [memLpLoc_norm_inv_iff_lt_finrank Filter.univ_mem]
  simp

/-! ### Null sets and preimages -/

/-- A point of the line is null. -/
theorem isNullSet_singleton (c : ℝ) : IsNullSet 𝓘(ℝ, ℝ) ({c} : Set ℝ) :=
  (countable_singleton c).isNullSet

/-- The line itself is not null. -/
theorem not_isNullSet_univ : ¬ IsNullSet 𝓘(ℝ, ℝ) (univ : Set ℝ) := fun h ↦ by
  simpa using h.interior_eq_empty

/-- A constant map `ℝ → ℝ` has a non-null preimage of the null set `{c}`. -/
theorem not_isNullSet_preimage_const (c : ℝ) :
    ¬ IsNullSet 𝓘(ℝ, ℝ) ((fun _ : ℝ ↦ c) ⁻¹' {c}) := by
  simpa using not_isNullSet_univ

/-- The preimage of `1` under the covering `t ↦ e^{2πit}` of the circle is `ℤ`. -/
theorem preimage_circleExp_one :
    (fun t : ℝ ↦ Circle.exp (2 * π * t)) ⁻¹' {1} = range ((↑) : ℤ → ℝ) := by
  ext t
  simp only [mem_preimage, mem_singleton_iff, Circle.exp_eq_one, mem_range]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hπ : (2 * π) ≠ 0 := by positivity
    apply mul_left_cancel₀ hπ
    linarith
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

/-- The integers form a null subset of the line. -/
theorem isNullSet_range_intCast : IsNullSet 𝓘(ℝ, ℝ) (range ((↑) : ℤ → ℝ)) :=
  (countable_range _).isNullSet

end TauCeti.RealLineMeasureCheck
