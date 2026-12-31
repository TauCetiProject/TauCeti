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
import TauCeti.Geometry.Euclidean.PlaneProjection.Volume
import TauCeti.MeasureTheory.Integral.EuclideanPlane
import TauCeti.MeasureTheory.Integral.Lebesgue.Periodic
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Radon transform of a density on the plane and the `1`-energy

The Radon transform `TauCeti.planeRadon f` of a function `f ≥ 0` on the Euclidean plane integrates
`f` over the lines: `planeRadon f θ t` is the integral of `f` over the line of the points whose
projection `planeLineProj θ` is `t`. If a measure on the plane has density `f`, then its projection
in the direction `θ` has density `planeRadon f θ`
(`AEMeasurable.map_planeLineProj_withDensity`).

The Riesz `1`-energy of the measure is determined by these projections: it is the integral over the
directions `θ ∈ [0, π)` of the squares of the `L²` norms of their densities,

`energy 1 (volume.withDensity f) = ∫⁻ θ in Ico 0 π, ∫⁻ t, planeRadon f θ t ^ 2`

(`AEMeasurable.energy_one_withDensity`). By the Cauchy–Schwarz inequality the inner integral is at
least the reciprocal of the length of any set that carries the projection of a probability measure,
which is Mattila's inequality for absolutely continuous measures. The identity also reduces the
computation of `1`-energies to integrals over lines.

The identity comes from polar coordinates about a point `x`, in which the kernel `|x - y|⁻¹` cancels
the Jacobian: the potential `∫ f y |x - y|⁻¹ dy` is the integral over the directions of the
integrals of `f` over the lines through `x`
(`Measurable.lintegral_mul_edist_rpow_neg_one`).

## Main results

* `TauCeti.planeRadon`: the Radon transform.
* `TauCeti.planeRadon_zero`, `TauCeti.planeRadon_mono`, `Measurable.planeRadon_add`,
  `TauCeti.planeRadon_const_smul`: the Radon transform is monotone, additive when one of the
  summands is measurable, and homogeneous for finite nonnegative scalars.
* `TauCeti.planeRadon_planeLineProj`: its value on the line through a given point.
* `AEMeasurable.lintegral_planeRadon`: Fubini's theorem, the Radon transform preserves the integral.
* `AEMeasurable.map_planeLineProj_withDensity`: the density of a projection.
* `Measurable.lintegral_mul_edist_rpow_neg_one`: the potential for the kernel `|x - y|⁻¹`.
* `AEMeasurable.energy_one_withDensity`: the `1`-energy in terms of the Radon transform.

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

@[simp]
theorem planeRadon_zero (θ t : ℝ) : planeRadon 0 θ t = 0 := by
  simp [planeRadon_def]

/-- The Radon transform is monotone in the function. -/
@[gcongr]
theorem planeRadon_mono (h : f ≤ g) (θ t : ℝ) : planeRadon f θ t ≤ planeRadon g θ t := by
  simp only [planeRadon_def]
  exact lintegral_mono fun _ => h _

/-- The Radon transform is additive when one of the summands is measurable. -/
theorem _root_.Measurable.planeRadon_add (hf : Measurable f) (g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (θ t : ℝ) : planeRadon (f + g) θ t = planeRadon f θ t + planeRadon g θ t := by
  simp only [planeRadon_def, Pi.add_apply]
  exact lintegral_add_left (hf.comp (by fun_prop)) _

/-- The Radon transform commutes with multiplication by a finite constant. -/
theorem planeRadon_const_smul (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (θ t : ℝ) : planeRadon (c • f) θ t = c * planeRadon f θ t := by
  simp only [planeRadon_def, Pi.smul_apply, smul_eq_mul]
  exact lintegral_const_mul' _ _ hc

/-- The Radon transform of a measurable function is jointly measurable in the direction and the
offset of the line. -/
theorem _root_.Measurable.uncurry_planeRadon (hf : Measurable f) :
    Measurable (uncurry (TauCeti.planeRadon f)) := by
  have h : Measurable fun p : (ℝ × ℝ) × ℝ =>
      f !₂[p.1.2 * Real.cos p.1.1 - p.2 * Real.sin p.1.1,
        p.1.2 * Real.sin p.1.1 + p.2 * Real.cos p.1.1] := hf.comp (by fun_prop)
  simpa only [uncurry_def, planeRadon_def] using h.lintegral_prod_right'

/-- For a fixed direction, the Radon transform of a measurable function is measurable in the offset
of the line. -/
@[fun_prop]
theorem _root_.Measurable.planeRadon (hf : Measurable f) (θ : ℝ) :
    Measurable (TauCeti.planeRadon f θ) :=
  hf.uncurry_planeRadon.comp measurable_prodMk_left

/-- Functions that agree almost everywhere have, in every direction, Radon transforms that agree
almost everywhere. -/
theorem _root_.Filter.EventuallyEq.planeRadon (h : f =ᵐ[volume] g) (θ : ℝ) :
    TauCeti.planeRadon f θ =ᵐ[volume] TauCeti.planeRadon g θ := by
  have h' := (measurePreserving_toLp_planeLineProj θ).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [Measure.ae_ae_eq_curry_of_prod h'] with t ht
  rw [planeRadon_def, planeRadon_def]
  exact lintegral_congr_ae ht

/-- **Fubini's theorem for the Radon transform**: in every direction, the Radon transform has the
same integral as the function. -/
theorem _root_.AEMeasurable.lintegral_planeRadon (hf : AEMeasurable f) (θ : ℝ) :
    ∫⁻ t, planeRadon f θ t = ∫⁻ x, f x := by
  have hR := measurePreserving_toLp_planeLineProj θ
  have h := lintegral_prod _ (hf.comp_quasiMeasurePreserving hR.quasiMeasurePreserving)
  simp only [planeRadon_def]
  exact h.symm.trans (hR.lintegral_comp' hf)

/-- The projection in the direction `θ` of the measure with density `f` has density
`planeRadon f θ`. -/
theorem _root_.AEMeasurable.map_planeLineProj_withDensity (hf : AEMeasurable f) (θ : ℝ) :
    (volume.withDensity f).map (planeLineProj θ) = volume.withDensity (planeRadon f θ) := by
  -- in the coordinates along `θ` and `θ + π / 2` the projection is the first marginal
  have hR := measurePreserving_toLp_planeLineProj θ
  rw [← (hR.withDensity_comp hf).map_eq,
    Measure.map_map (planeLineProj θ).measurable hR.measurable, funext (planeRadon_def f θ)]
  simp only [comp_def, planeLineProj_toLp]
  exact Measure.fst_withDensity_prod (hf.comp_quasiMeasurePreserving hR.quasiMeasurePreserving)

/-- The value of the Radon transform on the line through `x` is the integral of `f` over the points
`x + r (cos (θ + π / 2), sin (θ + π / 2))`. -/
theorem planeRadon_planeLineProj (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planeRadon f θ (planeLineProj θ x) = ∫⁻ r : ℝ,
      f (x + r • (!₂[Real.cos (θ + π / 2), Real.sin (θ + π / 2)] : EuclideanSpace ℝ (Fin 2))) := by
  rw [planeRadon_def, ← lintegral_add_left_eq_self _ (planeLineProj (θ + π / 2) x)]
  refine lintegral_congr fun r => congrArg f ?_
  conv_rhs => rw [← toLp_planeLineProj_planeLineProj_add_pi_div_two θ x]
  ext i
  fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] <;> ring

/-- The potential at `x` of the density `f` for the kernel `|x - y|⁻¹` is the integral over the
directions `θ ∈ [0, π)` of the integrals of `f` over the lines through `x`. -/
theorem _root_.Measurable.lintegral_mul_edist_rpow_neg_one (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ y, f y * EDist.edist x y ^ (-1 : ℝ) =
      ∫⁻ θ in Ico 0 π, TauCeti.planeRadon f θ (planeLineProj θ x) := by
  -- `F θ` and `L θ` are the integrals of `f` over the ray and the line in the direction `θ`
  set F : ℝ → ℝ≥0∞ := fun θ => ∫⁻ r in Ioi (0 : ℝ),
    f (x + r • (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2)))
  set L : ℝ → ℝ≥0∞ := fun θ => ∫⁻ r : ℝ,
    f (x + r • (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2)))
  have hFm : Measurable F := by
    have h : Measurable fun p : ℝ × ℝ =>
        f (x + p.2 • (circleSphereHomeomorph p.1 : EuclideanSpace ℝ (Fin 2))) := by
      simp only [circleSphereHomeomorph_coe]
      exact hf.comp (by fun_prop)
    exact h.lintegral_prod_right'
  have hline (θ : ℝ) : F θ + F (θ + π) = L θ := by
    simp only [F, L, AddCircle.coe_add, circleSphereHomeomorph_add_pi]
    exact setLIntegral_Ioi_add_smul_add_setLIntegral_Ioi_add_smul_neg f x _
  have hper : Periodic L π := fun θ => by
    simp only [L, AddCircle.coe_add, circleSphereHomeomorph_add_pi, smul_neg, ← neg_smul]
    exact lintegral_neg_eq_self
      (fun r : ℝ => f (x + r • (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))))
  have hshift (a : ℝ) (G : ℝ → ℝ≥0∞) :
      ∫⁻ θ in Ioc 0 π, G (θ + a) = ∫⁻ θ in Ioc a (a + π), G θ := by
    have h := (measurePreserving_add_right volume a).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight a) G (Ioc a (a + π))
    simpa using h
  calc ∫⁻ y, f y * EDist.edist x y ^ (-1 : ℝ) = ∫⁻ θ in Ioc 0 (2 * π), F θ :=
        hf.lintegral_mul_edist_rpow_neg_one_eq_setLIntegral_ray x
    _ = (∫⁻ θ in Ioc 0 π, F θ) + ∫⁻ θ in Ioc π (π + π), F θ := by
        rw [two_mul, ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
          Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])]
    _ = ∫⁻ θ in Ioc 0 π, L θ := by
        rw [← hshift, ← lintegral_add_left hFm]
        simp only [hline]
    _ = ∫⁻ θ in Ioc 0 π, L (θ + π / 2) := by
        rw [hshift, hper.setLIntegral_Ioc_add_eq (π / 2) 0, zero_add]
    _ = ∫⁻ θ in Ico 0 π, TauCeti.planeRadon f θ (planeLineProj θ x) := by
        rw [setLIntegral_congr Ico_ae_eq_Ioc]
        simp only [planeRadon_planeLineProj, L, circleSphereHomeomorph_coe]

/-- The `1`-energy of a measure with a measurable density, in terms of the Radon transform. -/
private theorem energy_one_withDensity_of_measurable (hf : Measurable f) :
    energy 1 (volume.withDensity f) = ∫⁻ θ in Ico 0 π, ∫⁻ t, planeRadon f θ t ^ 2 := by
  have hR : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      planeRadon f p.2 (planeLineProj p.2 p.1) :=
    hf.uncurry_planeRadon.comp (f := fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      (p.2, planeLineProj p.2 p.1)) (by fun_prop)
  calc energy 1 (volume.withDensity f)
      = ∫⁻ x, (∫⁻ θ in Ico 0 π, planeRadon f θ (planeLineProj θ x)) ∂volume.withDensity f := by
        rw [energy_def]
        refine lintegral_congr fun x => ?_
        rw [lintegral_withDensity_eq_lintegral_mul _ hf (by fun_prop),
          ← hf.lintegral_mul_edist_rpow_neg_one]
        simp only [Pi.mul_apply]
    _ = ∫⁻ θ in Ico 0 π, ∫⁻ x, planeRadon f θ (planeLineProj θ x) ∂volume.withDensity f :=
        lintegral_lintegral_swap hR.aemeasurable
    _ = ∫⁻ θ in Ico 0 π, ∫⁻ t, planeRadon f θ t ^ 2 := by
        refine lintegral_congr fun θ => ?_
        have hm := hf.planeRadon θ
        rw [← lintegral_map hm (planeLineProj θ).measurable,
          hf.aemeasurable.map_planeLineProj_withDensity,
          lintegral_withDensity_eq_lintegral_mul _ hm hm]
        simp only [Pi.mul_apply, sq]

/-- **The `1`-energy through the projections.** The Riesz `1`-energy of the measure on the plane
with density `f` is the integral over the directions `θ ∈ [0, π)` of the square of the `L²` norm of
the density `planeRadon f θ` of its projection. -/
theorem _root_.AEMeasurable.energy_one_withDensity (hf : AEMeasurable f) :
    energy 1 (volume.withDensity f) = ∫⁻ θ in Ico 0 π, ∫⁻ t, planeRadon f θ t ^ 2 := by
  rw [withDensity_congr_ae hf.ae_eq_mk, energy_one_withDensity_of_measurable hf.measurable_mk]
  refine lintegral_congr fun θ => lintegral_congr_ae ?_
  filter_upwards [hf.ae_eq_mk.planeRadon θ] with t ht
  rw [ht]

end TauCeti
