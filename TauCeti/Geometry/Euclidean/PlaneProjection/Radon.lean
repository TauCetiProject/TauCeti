/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Geometry.Euclidean.PlaneProjection.Basic
public import TauCeti.MeasureTheory.Measure.RieszCapacity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Geometry.Euclidean.Circle
import TauCeti.Geometry.Euclidean.PlaneProjection.Volume
import TauCeti.MeasureTheory.Integral.Circle.LIntegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Periodic
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# The Radon transform of a density on the plane and the `1`-energy

The Radon transform `TauCeti.planeRadon f` of a function `f ≥ 0` on the Euclidean plane integrates
`f` over the lines: `planeRadon f θ t` is the integral of `f` over the line of the points whose
projection `planeLineProj θ` is `t`. If a measure on the plane has density `f`, then its projection
in the direction `θ` has density `planeRadon f θ` (`TauCeti.map_planeLineProj_withDensity`).

The Riesz `1`-energy of the measure is determined by these projections: it is the integral over the
directions `θ ∈ [0, π)` of the squares of the `L²` norms of their densities,

`energy 1 (volume.withDensity f) = ∫⁻ θ in Ico 0 π, ∫⁻ t, planeRadon f θ t ^ 2`

(`TauCeti.energy_one_withDensity`). By the Cauchy–Schwarz inequality the inner integral is at least
the reciprocal of the length of any set that carries the projection of a probability measure, which
is Mattila's inequality for absolutely continuous measures. The identity also reduces the
computation of `1`-energies to integrals over lines.

The identity comes from polar coordinates about a point `x`, in which the kernel `|x - y|⁻¹` cancels
the Jacobian: the potential `∫ f y |x - y|⁻¹ dy` is the integral over the directions of the
integrals of `f` over the lines through `x`
(`TauCeti.lintegral_mul_edist_rpow_neg_one`).

## Main results

* `TauCeti.planeRadon`: the Radon transform.
* `TauCeti.lintegral_planeRadon`: Fubini's theorem, the Radon transform preserves the integral.
* `TauCeti.map_planeLineProj_withDensity`: the density of a projection.
* `TauCeti.energy_one_withDensity`: the `1`-energy in terms of the Radon transform.

## References

* P. Mattila, *Orthogonal projections, Riesz capacities, and Minkowski content*, Indiana Univ.
  Math. J. 39 (1990), 185–198.
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Lemma 3.5.5.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal Real

namespace TauCeti

variable {f g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}

/-- The **Radon transform** of a function `f ≥ 0` on the Euclidean plane: `planeRadon f θ t` is the
integral of `f`, with respect to arc length, over the line of the points `x` with
`planeLineProj θ x = t`, parametrized by `u ↦ t (cos θ, sin θ) + u (-sin θ, cos θ)`. -/
noncomputable def planeRadon (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (θ t : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, f !₂[t * Real.cos θ - u * Real.sin θ, t * Real.sin θ + u * Real.cos θ]

theorem planeRadon_def (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (θ t : ℝ) :
    planeRadon f θ t =
      ∫⁻ u, f !₂[t * Real.cos θ - u * Real.sin θ, t * Real.sin θ + u * Real.cos θ] := by
  rw [planeRadon]

/-- The Radon transform of a measurable function is jointly measurable in the direction and the
offset of the line. -/
theorem measurable_uncurry_planeRadon (hf : Measurable f) :
    Measurable (uncurry (planeRadon f)) := by
  have h : Measurable fun p : (ℝ × ℝ) × ℝ =>
      f !₂[p.1.2 * Real.cos p.1.1 - p.2 * Real.sin p.1.1,
        p.1.2 * Real.sin p.1.1 + p.2 * Real.cos p.1.1] := hf.comp (by fun_prop)
  simpa only [uncurry_def, planeRadon_def] using h.lintegral_prod_right'

/-- For a fixed direction, the Radon transform of a measurable function is measurable in the offset
of the line. -/
@[fun_prop]
theorem measurable_planeRadon (hf : Measurable f) (θ : ℝ) : Measurable (planeRadon f θ) :=
  (measurable_uncurry_planeRadon hf).comp measurable_prodMk_left

/-- Fubini's theorem for the Radon transform of a measurable function. -/
private theorem lintegral_planeRadon_of_measurable (hf : Measurable f) (θ : ℝ) :
    ∫⁻ t, planeRadon f θ t = ∫⁻ x, f x := by
  have h : Measurable fun p : ℝ × ℝ =>
      f !₂[p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ] :=
    hf.comp (by fun_prop)
  simp only [planeRadon_def]
  rw [← lintegral_prod _ h.aemeasurable, ← Measure.volume_eq_prod,
    ← (measurePreserving_planeLineProj_prodMk θ).lintegral_comp h]
  simp only [toLp_planeLineProj_planeLineProj_add_pi_div_two]

/-- Functions that agree almost everywhere have, in every direction, Radon transforms that agree
almost everywhere. -/
theorem planeRadon_ae_eq (h : f =ᵐ[volume] g) (θ : ℝ) :
    planeRadon f θ =ᵐ[volume] planeRadon g θ := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hm : Measurable (N.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)) :=
    measurable_one.indicator hNm
  have h0 : ∫⁻ t, planeRadon (N.indicator 1) θ t = 0 := by
    rw [lintegral_planeRadon_of_measurable hm, lintegral_indicator_one hNm, hN0]
  filter_upwards [(lintegral_eq_zero_iff (measurable_planeRadon hm θ)).1 h0] with t ht
  have hmt : Measurable fun u : ℝ => N.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
      !₂[t * Real.cos θ - u * Real.sin θ, t * Real.sin θ + u * Real.cos θ] :=
    hm.comp (by fun_prop)
  rw [planeRadon_def, Pi.zero_apply, lintegral_eq_zero_iff hmt] at ht
  rw [planeRadon_def, planeRadon_def]
  refine lintegral_congr_ae (ht.mono fun u hu => ?_)
  by_contra hne
  simp [indicator_of_mem (hN hne)] at hu

/-- **Fubini's theorem for the Radon transform**: in every direction, the Radon transform has the
same integral as the function. -/
theorem lintegral_planeRadon (hf : AEMeasurable f) (θ : ℝ) :
    ∫⁻ t, planeRadon f θ t = ∫⁻ x, f x := by
  rw [lintegral_congr_ae (planeRadon_ae_eq hf.ae_eq_mk θ),
    lintegral_planeRadon_of_measurable hf.measurable_mk, lintegral_congr_ae hf.ae_eq_mk]

/-- The projection in the direction `θ` of the measure with density `f` has density
`planeRadon f θ`. -/
theorem map_planeLineProj_withDensity (hf : AEMeasurable f) (θ : ℝ) :
    (volume.withDensity f).map (planeLineProj θ) = volume.withDensity (planeRadon f θ) := by
  have hm : Measurable (planeLineProj θ) := (planeLineProj θ).measurable
  ext s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    ← lintegral_indicator (hm hs), ← lintegral_indicator hs,
    ← lintegral_planeRadon (hf.indicator (hm hs)) θ]
  refine lintegral_congr fun t => ?_
  have h (u : ℝ) : planeLineProj θ
      !₂[t * Real.cos θ - u * Real.sin θ, t * Real.sin θ + u * Real.cos θ] = t := by
    simp only [planeLineProj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination t * Real.sin_sq_add_cos_sq θ
  by_cases ht : t ∈ s <;> simp [planeRadon_def, indicator, h, ht]

/-- The value of the Radon transform on the line through `x` is the integral of `f` over the points
`x + r (cos (θ + π / 2), sin (θ + π / 2))`. -/
private theorem planeRadon_planeLineProj (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planeRadon f θ (planeLineProj θ x) = ∫⁻ r : ℝ,
      f (x + r • (!₂[Real.cos (θ + π / 2), Real.sin (θ + π / 2)] : EuclideanSpace ℝ (Fin 2))) := by
  rw [planeRadon_def, ← lintegral_add_left_eq_self _ (planeLineProj (θ + π / 2) x)]
  refine lintegral_congr fun r => congrArg f ?_
  conv_rhs => rw [← toLp_planeLineProj_planeLineProj_add_pi_div_two θ x]
  ext i
  fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] <;> ring

/-- Polar coordinates about `x`: the kernel `|x - y|⁻¹` cancels the Jacobian. -/
private theorem lintegral_mul_edist_eq_setLIntegral_ray (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ y, f y * edist x y ^ (-1 : ℝ) = ∫⁻ θ in Ioc 0 (2 * π), ∫⁻ r in Ioi (0 : ℝ),
      f (x + r • (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))) := by
  let e := Complex.orthonormalBasisOneI.repr
  have he : MeasurePreserving e := e.measurePreserving
  have hcircle (r θ : ℝ) : e (circleMap 0 r θ) =
      r • (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)) := by
    rw [← add_polarCoord_symm_eq_circleMap 0 (r, θ), zero_add,
      orthonormalBasisOneI_repr_polarCoord_symm, circleSphereHomeomorph_coe]
  have hm : Measurable fun y => f (x + y) * edist x (x + y) ^ (-1 : ℝ) :=
    (hf.comp (by fun_prop)).mul (by fun_prop)
  rw [← lintegral_add_left_eq_self _ x, ← he.lintegral_comp hm,
    ← lintegral_Ioc_lintegral_Ioi_circleMap_eq_lintegral
      (g := fun z => f (x + e z) * edist x (x + e z) ^ (-1 : ℝ)) (hm.comp he.measurable) 0 0,
    zero_add]
  refine lintegral_congr fun θ => setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hnorm : ‖(!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hd : edist x (x + r • (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal r := by
    rw [edist_dist, dist_self_add_right, norm_smul, hnorm, mul_one, Real.norm_of_nonneg hr.le]
  simp only [hcircle, hd]
  rw [ENNReal.rpow_neg_one, mul_left_comm, ENNReal.mul_inv_cancel hr0 ENNReal.ofReal_ne_top,
    mul_one]

/-- The unit vectors at the angles `θ` and `θ + π` are opposite. -/
private theorem smul_toLp_cos_add_pi_sin_add_pi (r θ : ℝ) :
    r • (!₂[Real.cos (θ + π), Real.sin (θ + π)] : EuclideanSpace ℝ (Fin 2)) =
      -r • (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- The integrals over the two rays from `x` in opposite directions add up to the integral over the
line. -/
private theorem setLIntegral_ray_add_setLIntegral_ray (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    (∫⁻ r in Ioi (0 : ℝ),
        f (x + r • (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)))) +
      ∫⁻ r in Ioi (0 : ℝ),
        f (x + r • (!₂[Real.cos (θ + π), Real.sin (θ + π)] : EuclideanSpace ℝ (Fin 2))) =
      ∫⁻ r : ℝ, f (x + r • (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    measurableEmbedding_neg
    (fun r : ℝ => f (x + r • (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)))) (Iio 0)
  simp only [neg_preimage, neg_Iio, neg_zero] at h
  simp only [smul_toLp_cos_add_pi_sin_add_pi, h]
  rw [add_comm, setLIntegral_congr Ioi_ae_eq_Ici, ← compl_Iio,
    lintegral_add_compl _ measurableSet_Iio]

/-- The potential at `x` of the density `f` for the kernel `|x - y|⁻¹` is the integral over the
directions `θ ∈ [0, π)` of the integrals of `f` over the lines through `x`. -/
theorem lintegral_mul_edist_rpow_neg_one (hf : Measurable f) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ y, f y * edist x y ^ (-1 : ℝ) =
      ∫⁻ θ in Ico 0 π, planeRadon f θ (planeLineProj θ x) := by
  -- `F θ` and `L θ` are the integrals of `f` over the ray and the line in the direction `θ`
  set F : ℝ → ℝ≥0∞ := fun θ => ∫⁻ r in Ioi (0 : ℝ),
    f (x + r • (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)))
  set L : ℝ → ℝ≥0∞ := fun θ => ∫⁻ r : ℝ,
    f (x + r • (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)))
  have hFm : Measurable F := by
    have h : Measurable fun p : ℝ × ℝ =>
        f (x + p.2 • (!₂[Real.cos p.1, Real.sin p.1] : EuclideanSpace ℝ (Fin 2))) :=
      hf.comp (by fun_prop)
    exact h.lintegral_prod_right'
  have hline (θ : ℝ) : F θ + F (θ + π) = L θ := setLIntegral_ray_add_setLIntegral_ray f x θ
  have hper : Periodic L π := fun θ => by
    simp only [L, smul_toLp_cos_add_pi_sin_add_pi]
    exact lintegral_neg_eq_self
      (fun r : ℝ => f (x + r • (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))))
  have hshift (a : ℝ) (G : ℝ → ℝ≥0∞) :
      ∫⁻ θ in Ioc 0 π, G (θ + a) = ∫⁻ θ in Ioc a (a + π), G θ := by
    have h := (measurePreserving_add_right volume a).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight a) G (Ioc a (a + π))
    simpa using h
  calc ∫⁻ y, f y * edist x y ^ (-1 : ℝ) = ∫⁻ θ in Ioc 0 (2 * π), F θ :=
        lintegral_mul_edist_eq_setLIntegral_ray hf x
    _ = (∫⁻ θ in Ioc 0 π, F θ) + ∫⁻ θ in Ioc π (π + π), F θ := by
        rw [two_mul, ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
          Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])]
    _ = ∫⁻ θ in Ioc 0 π, L θ := by
        rw [← hshift, ← lintegral_add_left hFm]
        simp only [hline]
    _ = ∫⁻ θ in Ioc 0 π, L (θ + π / 2) := by
        rw [hshift, hper.setLIntegral_Ioc_add_eq (π / 2) 0, zero_add]
    _ = ∫⁻ θ in Ico 0 π, planeRadon f θ (planeLineProj θ x) := by
        rw [setLIntegral_congr Ico_ae_eq_Ioc]
        simp only [planeRadon_planeLineProj, L]

/-- The `1`-energy of a measure with a measurable density, in terms of the Radon transform. -/
private theorem energy_one_withDensity_of_measurable (hf : Measurable f) :
    energy 1 (volume.withDensity f) = ∫⁻ θ in Ico 0 π, ∫⁻ t, planeRadon f θ t ^ 2 := by
  have hR : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      planeRadon f p.2 (planeLineProj p.2 p.1) :=
    (measurable_uncurry_planeRadon hf).comp (f := fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      (p.2, planeLineProj p.2 p.1)) (by fun_prop)
  calc energy 1 (volume.withDensity f)
      = ∫⁻ x, (∫⁻ θ in Ico 0 π, planeRadon f θ (planeLineProj θ x)) ∂volume.withDensity f := by
        rw [energy_def]
        refine lintegral_congr fun x => ?_
        rw [lintegral_withDensity_eq_lintegral_mul _ hf (by fun_prop),
          ← lintegral_mul_edist_rpow_neg_one hf]
        simp only [Pi.mul_apply]
    _ = ∫⁻ θ in Ico 0 π, ∫⁻ x, planeRadon f θ (planeLineProj θ x) ∂volume.withDensity f :=
        lintegral_lintegral_swap hR.aemeasurable
    _ = ∫⁻ θ in Ico 0 π, ∫⁻ t, planeRadon f θ t ^ 2 := by
        refine lintegral_congr fun θ => ?_
        have hm := measurable_planeRadon hf θ
        rw [← lintegral_map hm (planeLineProj θ).measurable,
          map_planeLineProj_withDensity hf.aemeasurable,
          lintegral_withDensity_eq_lintegral_mul _ hm hm]
        simp only [Pi.mul_apply, sq]

/-- **The `1`-energy through the projections.** The Riesz `1`-energy of the measure on the plane
with density `f` is the integral over the directions `θ ∈ [0, π)` of the square of the `L²` norm of
the density `planeRadon f θ` of its projection. -/
theorem energy_one_withDensity (hf : AEMeasurable f) :
    energy 1 (volume.withDensity f) = ∫⁻ θ in Ico 0 π, ∫⁻ t, planeRadon f θ t ^ 2 := by
  rw [withDensity_congr_ae hf.ae_eq_mk, energy_one_withDensity_of_measurable hf.measurable_mk]
  refine lintegral_congr fun θ => lintegral_congr_ae ?_
  filter_upwards [planeRadon_ae_eq hf.ae_eq_mk θ] with t ht
  rw [ht]

end TauCeti
