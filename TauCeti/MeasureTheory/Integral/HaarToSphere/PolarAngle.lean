/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.MapRestrict
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# The surface measure of a sphere in terms of the polar angle

Let `F` be a real inner product space of finite dimension `n ≥ 1`. The unit sphere of the `L²`
product `F × ℝ`, of dimension `n + 1`, is parametrized by a point `u` of the unit sphere of `F` and
the polar angle `θ ∈ [0, π]` from the pole `(0, 1)`, through `(u, θ) ↦ (sin θ • u, cos θ)`. In these
coordinates the surface measure is

`dσ(sin θ • u, cos θ) = sin θ ^ (n - 1) dσ(u) dθ`,

where `σ` stands for Mathlib's surface measure `MeasureTheory.Measure.toSphere` of the Lebesgue
measure on either sphere. For `n = 1` the sphere of `F` consists of two points of mass one.

The formula is stated for lower integrals, integrability and Bochner integrals over the product
`sphere (0 : F) 1 × (0, π)`, for arbitrary functions, with no measurability assumption: the
parametrization is a measurable embedding there.

## Main results

* `TauCeti.norm_toLp_sin_smul_cos`: `(sin θ • u, cos θ)` is a unit vector if `u` is one.
* `TauCeti.lintegral_toSphere_prod_eq_setLIntegral`: the formula for lower integrals.
* `TauCeti.integrable_toSphere_prod_iff_integrableOn`: a function is integrable on the sphere of
  `F × ℝ` exactly when its weighted pullback is integrable on the product.
* `TauCeti.integral_toSphere_prod_eq_setIntegral`: the formula for Bochner integrals.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.1.9 (the invariant measure of the sphere in spherical coordinates).
-/

public section

open MeasureTheory Set Metric Module WithLp
open scoped Real ENNReal

namespace TauCeti

/-- If `u` is a unit vector, then so is `(sin θ • u, cos θ)` in the `L²` product with `ℝ`. -/
theorem norm_toLp_sin_smul_cos {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {u : F}
    (hu : ‖u‖ = 1) (θ : ℝ) : ‖toLp 2 (Real.sin θ • u, Real.cos θ)‖ = 1 := by
  simp [WithLp.prod_norm_eq_of_L2, norm_smul, hu]

/-- At a point `r • x` of the ray through the unit vector `x`, the cutoff to the unit ball of
`z ↦ f (z / ‖z‖)` separates the radius from the direction. -/
private theorem indicator_ball_comp_normalize_smul {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (f : V → ℝ≥0∞) {x : V} (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r) :
    (ball 0 1).indicator (fun z ↦ f (‖z‖⁻¹ • z)) (r • x) = (Iio 1).indicator 1 r * f x := by
  have hn : ‖r • x‖ = r := by rw [norm_smul, hx, mul_one, Real.norm_of_nonneg hr.le]
  simp only [indicator, mem_ball_zero_iff, hn, inv_smul_smul₀ hr.ne', mem_Iio, Pi.one_apply,
    ite_mul, one_mul, zero_mul]

/-- For trivial `F` the unit sphere of `F × ℝ` consists of the two poles. -/
private theorem finite_sphere_prod_of_subsingleton {F : Type*} [SeminormedAddCommGroup F]
    [Subsingleton F] :
    Finite (sphere (0 : WithLp 2 (F × ℝ)) 1) := by
  refine Finite.of_injective (β := ({1, -1} : Set ℝ)) (fun x ↦ ⟨(x : WithLp 2 (F × ℝ)).snd, ?_⟩)
    fun x y h ↦ Subtype.ext ((WithLp.ext_iff ..).2 (Prod.ext (Subsingleton.elim _ _)
      (congrArg Subtype.val h)))
  have hx := norm_eq_of_mem_sphere x
  rw [WithLp.prod_norm_eq_of_L2, Subsingleton.elim (x : WithLp 2 (F × ℝ)).fst 0] at hx
  simpa [Real.sqrt_sq_eq_abs, abs_eq] using hx

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

/-- Integration over `F × ℝ` in polar coordinates of `F` followed by polar coordinates in the half
plane of the radius of `F` and the last coordinate. -/
private theorem lintegral_eq_lintegral_toSphere_setLIntegral_polar
    {f : WithLp 2 (F × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ u : sphere (0 : F) 1, (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo 0 π,
      ENNReal.ofReal (p.1 ^ finrank ℝ F) * (ENNReal.ofReal (Real.sin p.2 ^ (finrank ℝ F - 1)) *
        f (p.1 • toLp 2 (Real.sin p.2 • (u : F), Real.cos p.2))))
        ∂(volume : Measure F).toSphere := by
  have hf' : Measurable fun p : F × ℝ ↦ f (toLp 2 p) := by fun_prop
  rw [← (volume_preserving_toLp F ℝ).lintegral_comp hf, Measure.volume_eq_prod,
    lintegral_prod _ hf'.aemeasurable,
    lintegral_eq_lintegral_toSphere_lintegral_Ioi hf'.lintegral_prod_right']
  refine lintegral_congr fun u ↦ ?_
  have hH : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.2 ^ (finrank ℝ F - 1)) * f (toLp 2 (p.2 • (u : F), p.1)) := by fun_prop
  calc
    _ = ∫⁻ p : ℝ × ℝ in univ ×ˢ Ioi (0 : ℝ),
        ENNReal.ofReal (p.2 ^ (finrank ℝ F - 1)) * f (toLp 2 (p.2 • (u : F), p.1)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
        lintegral_prod_symm _ hH.aemeasurable]
      refine lintegral_congr fun s ↦ (lintegral_const_mul _ ?_).symm
      fun_prop
    _ = _ := by
      rw [setLIntegral_univ_prod_Ioi_eq_setLIntegral_polarCoord_symm]
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
      have hp1 : 0 ≤ p.1 := hp.1.out.le
      simp only [polarCoord_symm_apply]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hp1, ← ENNReal.ofReal_mul (by positivity),
        mul_pow, ← mul_assoc, mul_pow_sub_one finrank_pos.ne', ← toLp_smul, Prod.smul_mk,
        smul_smul, smul_eq_mul]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F] in
/-- The parametrization by a point of the smaller sphere and the polar angle is injective away from
the poles. -/
private theorem injOn_toLp_sin_smul_cos :
    InjOn (fun q : sphere (0 : F) 1 × ℝ ↦ toLp 2 (Real.sin q.2 • (q.1 : F), Real.cos q.2))
      (univ ×ˢ Ioo 0 π) := by
  rintro ⟨u, θ⟩ ⟨-, hθ⟩ ⟨u', θ'⟩ ⟨-, hθ'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (toLp_injective 2 h)
  obtain rfl : θ = θ' := Real.injOn_cos (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hθ') h2
  have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  exact congrArg (·, θ) (Subtype.ext (smul_right_injective F hs h1))

omit [Nontrivial F] in
/-- The parametrization by a point of the smaller sphere and the polar angle is a measurable
embedding away from the poles. -/
private theorem measurableEmbedding_toLp_sin_smul_cos :
    MeasurableEmbedding ((univ ×ˢ Ioo 0 π).domRestrict
      fun q : sphere (0 : F) 1 × ℝ ↦ toLp 2 (Real.sin q.2 • (q.1 : F), Real.cos q.2)) :=
  ContinuousOn.measurableEmbedding (MeasurableSet.univ.prod measurableSet_Ioo)
    (Continuous.continuousOn (by fun_prop)) injOn_toLp_sin_smul_cos

/-- The surface measure, as a measure on the ambient space, is the image of the weighted product
measure under the parametrization. -/
private theorem map_toSphere_prod_eq :
    (volume : Measure (WithLp 2 (F × ℝ))).toSphere.map Subtype.val =
      ((((volume : Measure F).toSphere.prod volume).restrict (univ ×ˢ Ioo 0 π)).withDensity
        fun q ↦ ENNReal.ofReal (Real.sin q.2 ^ (finrank ℝ F - 1))).map
          fun q ↦ toLp 2 (Real.sin q.2 • (q.1 : F), Real.cos q.2) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_subtypeVal,
    measurableEmbedding_toLp_sin_smul_cos.lintegral_map_withDensity_restrict
      (MeasurableSet.univ.prod measurableSet_Ioo) (by fun_prop)]
  have hdim : finrank ℝ (WithLp 2 (F × ℝ)) - 1 = finrank ℝ F := by
    rw [(WithLp.linearEquiv 2 ℝ (F × ℝ)).finrank_eq, finrank_prod, finrank_self, Nat.add_sub_cancel]
  -- integrate `z ↦ f (z / ‖z‖)` over the unit ball in both ways
  let g (z : WithLp 2 (F × ℝ)) : ℝ≥0∞ := (ball 0 1).indicator (fun z ↦ f (‖z‖⁻¹ • z)) z
  have hg : Measurable g := by
    refine Measurable.indicator ?_ measurableSet_ball
    fun_prop
  have hgr {x : WithLp 2 (F × ℝ)} (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r) :
      g (r • x) = (Iio 1).indicator 1 r * f x :=
    indicator_ball_comp_normalize_smul f hx hr
  have hc : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ finrank ℝ F) * (Iio 1).indicator 1 r =
      ENNReal.ofReal (1 / (finrank ℝ F + 1)) := by
    have h := Measure.volumeIoiPow_apply_Iio (finrank ℝ F) ⟨1, mem_Ioi.2 zero_lt_one⟩
    rw [one_pow, ← lintegral_indicator_one measurableSet_Iio] at h
    rw [← h, ← lintegral_volumeIoiPow (finrank ℝ F) ((Iio 1).indicator 1)]
    simp only [indicator, mem_Iio, ← Subtype.coe_lt_coe, Pi.one_apply]
  set c : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ finrank ℝ F) * (Iio 1).indicator 1 r
  have hc0 : c ≠ 0 := by
    rw [hc, ENNReal.ofReal_ne_zero_iff]
    positivity
  have hct : c ≠ ∞ := hc ▸ ENNReal.ofReal_ne_top
  refine (ENNReal.mul_right_inj hc0 hct).1 ?_
  have hm : Measurable fun q : sphere (0 : F) 1 × ℝ ↦
      ENNReal.ofReal (Real.sin q.2 ^ (finrank ℝ F - 1)) *
        f (toLp 2 (Real.sin q.2 • (q.1 : F), Real.cos q.2)) := by fun_prop
  calc
    _ = ∫⁻ z, g z := by
      rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi hg, hdim,
        ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun x ↦ ?_
      rw [← lintegral_mul_const _ (by fun_prop (disch := measurability))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      simp only [hgr (norm_eq_of_mem_sphere x) hr, mul_assoc]
    _ = _ := by
      rw [lintegral_eq_lintegral_toSphere_setLIntegral_polar hg, ← Measure.prod_restrict,
        Measure.restrict_univ, lintegral_prod _ hm.aemeasurable,
        ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun u ↦ ?_
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        ← lintegral_prod_mul (by fun_prop (disch := measurability)) (by fun_prop),
        Measure.prod_restrict]
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
      simp only [hgr (norm_toLp_sin_smul_cos (norm_eq_of_mem_sphere u) p.2) hp.1]
      ring

/-- **The surface measure in terms of the polar angle**, for lower integrals: if `F` is a nontrivial
real inner product space of finite dimension `n`, the lower integral of a function `f` over the unit
sphere of the `L²` product `F × ℝ` is that of `sin θ ^ (n - 1) * f (sin θ • u, cos θ)` over `u` in
the unit sphere of `F` and `0 < θ < π`. The function `f` need not be measurable. -/
theorem lintegral_toSphere_prod_eq_setLIntegral (f : WithLp 2 (F × ℝ) → ℝ≥0∞) :
    ∫⁻ x : sphere (0 : WithLp 2 (F × ℝ)) 1, f x ∂(volume : Measure (WithLp 2 (F × ℝ))).toSphere =
      ∫⁻ q : sphere (0 : F) 1 × ℝ in univ ×ˢ Ioo 0 π,
        ENNReal.ofReal (Real.sin q.2 ^ (finrank ℝ F - 1)) *
          f (toLp 2 (Real.sin q.2 • (q.1 : F), Real.cos q.2))
        ∂(volume : Measure F).toSphere.prod volume := by
  rw [← (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).lintegral_map,
    map_toSphere_prod_eq, measurableEmbedding_toLp_sin_smul_cos.lintegral_map_withDensity_restrict
      (MeasurableSet.univ.prod measurableSet_Ioo) (by fun_prop)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Nontrivial F] in
/-- **The surface measure in terms of the polar angle**, for integrability: if `F` is a real inner
product space of finite dimension `n`, a function `f` is integrable over the unit sphere of the `L²`
product `F × ℝ` exactly when `sin θ ^ (n - 1) • f (sin θ • u, cos θ)` is integrable over `u` in the
unit sphere of `F` and `0 < θ < π`. For `n = 0` both conditions always hold. -/
theorem integrable_toSphere_prod_iff_integrableOn {f : WithLp 2 (F × ℝ) → E} :
    Integrable (fun x : sphere (0 : WithLp 2 (F × ℝ)) 1 ↦ f x)
        (volume : Measure (WithLp 2 (F × ℝ))).toSphere ↔
      IntegrableOn (fun q : sphere (0 : F) 1 × ℝ ↦ Real.sin q.2 ^ (finrank ℝ F - 1) •
        f (toLp 2 (Real.sin q.2 • (q.1 : F), Real.cos q.2))) (univ ×ˢ Ioo 0 π)
        ((volume : Measure F).toSphere.prod volume) := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · have := finite_sphere_prod_of_subsingleton (F := F)
    refine iff_of_true .of_finite ?_
    rw [(Measure.toSphere_eq_zero_iff (volume : Measure F)).2 hF, Measure.zero_prod]
    simp only [IntegrableOn, Measure.restrict_zero, integrable_zero_measure]
  rw [← Function.comp_def f Subtype.val,
    ← (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integrable_map_iff,
    map_toSphere_prod_eq,
    measurableEmbedding_toLp_sin_smul_cos.integrable_map_withDensity_restrict_iff
      (MeasurableSet.univ.prod measurableSet_Ioo) (by fun_prop)
      fun q hq ↦ pow_nonneg (Real.sin_pos_of_mem_Ioo hq.2).le _]

/-- **The surface measure in terms of the polar angle**, for Bochner integrals: if `F` is a
nontrivial real inner product space of finite dimension `n`, the integral of a function `f` over the
unit sphere of the `L²` product `F × ℝ` is that of `sin θ ^ (n - 1) • f (sin θ • u, cos θ)` over `u`
in the unit sphere of `F` and `0 < θ < π`. If `f` is not integrable, both sides are `0`. -/
theorem integral_toSphere_prod_eq_setIntegral (f : WithLp 2 (F × ℝ) → E) :
    ∫ x : sphere (0 : WithLp 2 (F × ℝ)) 1, f x ∂(volume : Measure (WithLp 2 (F × ℝ))).toSphere =
      ∫ q : sphere (0 : F) 1 × ℝ in univ ×ˢ Ioo 0 π, Real.sin q.2 ^ (finrank ℝ F - 1) •
        f (toLp 2 (Real.sin q.2 • (q.1 : F), Real.cos q.2))
        ∂(volume : Measure F).toSphere.prod volume := by
  rw [← (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integral_map,
    map_toSphere_prod_eq, measurableEmbedding_toLp_sin_smul_cos.integral_map_withDensity_restrict
      (MeasurableSet.univ.prod measurableSet_Ioo) (by fun_prop)
      fun q hq ↦ pow_nonneg (Real.sin_pos_of_mem_Ioo hq.2).le _]

end TauCeti
