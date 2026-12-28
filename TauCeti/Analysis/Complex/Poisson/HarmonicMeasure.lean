/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import TauCeti.MeasureTheory.Group.Circle
import TauCeti.Analysis.Bochner.Herglotz
import TauCeti.Analysis.Complex.Poisson.Integral
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Harmonic measure on the unit circle

The harmonic measure of a point in the open unit disc is normalized arc length weighted by
Mathlib's Poisson kernel. Its integral is the normalized Poisson circle average, and its total
mass is one. It assigns zero mass to singletons. Its moments are the powers of the interior point.
The moment formula shows that complex conjugation transports harmonic measure to harmonic measure
at the conjugate point.
-/

public section

universe u

noncomputable section

open Complex MeasureTheory Metric Real Set
open scoped ComplexConjugate

namespace Complex.UnitDisc

/-- Harmonic measure on the unit circle, with density `poissonKernel 0 z` relative to normalized
arc length. At a boundary point `ζ` its density is `(1 - ‖z‖ ^ 2) / ‖(ζ : ℂ) - z‖ ^ 2`. -/
def harmonicMeasure (z : UnitDisc) : Measure Circle :=
  TauCeti.circleDensityMeasure (poissonKernel 0 z)

/-- Harmonic measure is normalized arc length weighted by Mathlib's Poisson kernel. -/
theorem harmonicMeasure_def (z : UnitDisc) :
    z.harmonicMeasure = TauCeti.circleDensityMeasure (poissonKernel 0 z) :=
  (rfl)

/-- Harmonic measure assigns zero mass to every singleton on the circle. -/
instance nullSingletonClass_harmonicMeasure (z : UnitDisc) :
    NullSingletonClass z.harmonicMeasure := by
  rw [harmonicMeasure_def]
  infer_instance

/-- Integration against harmonic measure is the normalized Poisson circle average. -/
theorem integral_harmonicMeasure {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : UnitDisc) (f : ℂ → E) :
    ∫ ζ : Circle, f ζ ∂z.harmonicMeasure = circleAverage (poissonKernel 0 z • f) 0 1 := by
  rw [harmonicMeasure_def]
  have hK : ContinuousOn (poissonKernel 0 z) (sphere 0 |(1 : ℝ)|) :=
    TauCeti.continuousOn_poissonKernel (by simpa using z.norm_lt_one.ne)
  exact TauCeti.integral_circleDensityMeasure hK.circleIntegrable'.1.aestronglyMeasurable
    (fun ζ hζ ↦ TauCeti.poissonKernel_nonneg (by
      simpa only [sub_zero, mem_sphere_zero_iff_norm.mp hζ] using z.norm_lt_one.le)) f

instance (z : UnitDisc) : IsProbabilityMeasure z.harmonicMeasure := by
  apply isProbabilityMeasure_iff_real.2
  calc
    z.harmonicMeasure.real univ = ∫ _ : Circle, (1 : ℝ) ∂z.harmonicMeasure := by simp
    _ = circleAverage (poissonKernel 0 z • (fun _ : ℂ ↦ (1 : ℝ))) 0 1 :=
      z.integral_harmonicMeasure (fun _ ↦ (1 : ℝ))
    _ = 1 := by
      simpa only [Pi.smul_def, smul_eq_mul, Pi.mul_def, mul_one] using
        (TauCeti.circleAverage_poissonKernel (c := 0) (R := 1)
          (by simpa using z.norm_lt_one))

/-- A holomorphic function on the unit disc, continuous on its closure, is reproduced by
harmonic measure at every point of the disc. -/
theorem integral_harmonicMeasure_eq_apply {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (z : UnitDisc) {f : ℂ → E}
    (hf : DiffContOnCl ℂ f (ball 0 1)) :
    ∫ ζ : Circle, f ζ ∂z.harmonicMeasure = f z := by
  rw [z.integral_harmonicMeasure]
  exact hf.circleAverage_poissonKernel_smul (by simpa using z.norm_lt_one)

/-- The natural-number moments of harmonic measure are the powers of its interior point. -/
@[simp] theorem integral_harmonicMeasure_pow (z : UnitDisc) (n : ℕ) :
    ∫ ζ : Circle, (ζ : ℂ) ^ n ∂z.harmonicMeasure = (z : ℂ) ^ n :=
  z.integral_harmonicMeasure_eq_apply (differentiable_pow n).diffContOnCl

/-- Conjugating boundary points transports harmonic measure to the conjugate interior point. -/
@[simp] theorem map_inv_harmonicMeasure (z : UnitDisc) :
    z.harmonicMeasure.map Inv.inv = (star z).harmonicMeasure := by
  apply Measure.ext_of_forall_integral_circle_pow_eq
  intro n
  rw [measurableEmbedding_inv.integral_map]
  simp_rw [Circle.coe_inv_eq_conj, ← map_pow]
  rw [integral_conj, integral_harmonicMeasure_pow, integral_harmonicMeasure_pow, coe_star,
    map_pow]

/-- Integrating at a conjugate interior point conjugates the boundary input. -/
theorem integral_harmonicMeasure_star {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : UnitDisc) (F : Circle → E) :
    ∫ ζ, F ζ ∂(star z).harmonicMeasure = ∫ ζ, F ζ⁻¹ ∂z.harmonicMeasure := by
  rw [← z.map_inv_harmonicMeasure]
  exact measurableEmbedding_inv.integral_map F

end Complex.UnitDisc
