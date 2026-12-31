/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Long-time averages and the Nusselt number in Rayleigh–Bénard convection

Use the probability measure obtained by normalizing volume on a horizontal period cell.
The long-time average takes an extended-real limsup, so oscillating means are allowed.
In the height-`H` convention the Nusselt number is the average vertical heat flux itself.
Its physical normalization relative to pure conduction with unit temperature drop is
`H` times this number. Rescaling to unit height gives exactly that factor.

The formulas apply to fields without imposing the evolution equations. For the physical
interpretation the finite-window integrals must exist, the limiting flux must be finite
almost everywhere and its real part integrable in height. Outside this regime we retain
the default values of the Bochner integral and `EReal.toReal`.

## References

The upper mean, the height-`H` Nusselt number and its physical normalization follow:

* F. Otto, C. Seis, *Rayleigh–Bénard convection: improved bounds on the Nusselt number*,
  J. Math. Phys. 52 (2011), 083702, §1.2, (7) and the definition following it.
* S. Chanillo, A. Malchiodi, *Sharp bounds on the Nusselt number in Rayleigh–Bénard convection
  and a bilinear estimate by Coifman–Meyer*, Invent. Math. 240 (2025), 633–660,
  Definition 1.1 and Corollary 1.3 (numbered as in arXiv:2001.01662v4).
-/

public section

open MeasureTheory Filter intervalIntegral

namespace TauCeti.RayleighBenard

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)

/-- Upper time mean of horizontal integrals at height `z`, with `μ` the normalized
cell measure. The field arguments are time, horizontal position and height. -/
noncomputable def longTimeHorizontalAverage (f : ℝ → X → ℝ → ℝ) (z : ℝ) : EReal :=
  limsup (fun s : ℝ => ↑(⨍ t in (0 : ℝ)..s, ∫ x, f t x z ∂μ : ℝ)) atTop

/-- Compute the upper mean as the limsup of finite-time averages of cell integrals. -/
theorem longTimeHorizontalAverage_def (f : ℝ → X → ℝ → ℝ) (z : ℝ) :
    longTimeHorizontalAverage μ f z =
      limsup (fun s : ℝ => ↑(⨍ t in (0 : ℝ)..s, ∫ x, f t x z ∂μ : ℝ)) atTop := (rfl)

/-- A stationary profile independent of horizontal position is unchanged by averaging. -/
@[simp]
theorem longTimeHorizontalAverage_profile [IsProbabilityMeasure μ] (g : ℝ → ℝ) (z : ℝ) :
    longTimeHorizontalAverage μ (fun _ _ => g) z = g z := by
  rw [longTimeHorizontalAverage_def]
  refine (limsup_congr (v := fun _ => (g z : EReal)) ?_).trans (limsup_const _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  simp [interval_average_eq, intervalIntegral.integral_const, inv_mul_cancel_left₀ hs.ne']

/-- A positive change of time scale and transport of the cell measure preserve the
upper mean. A nonnegative amplitude passes through the limsup. -/
theorem longTimeHorizontalAverage_rescale {e : X → Y} (he : MeasurableEmbedding e)
    {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (f : ℝ → Y → ℝ → ℝ) (z : ℝ) :
    longTimeHorizontalAverage μ (fun t x y => c * f (a * t) (e x) y) z =
      c * longTimeHorizontalAverage (μ.map e) f z := by
  have hm : map (fun t => a * t) atTop = atTop := by
    simpa only [div_inv_eq_mul, mul_comm] using map_div_atTop_eq a⁻¹ (inv_pos.mpr ha)
  let u (s : ℝ) : EReal := ↑(⨍ t in (0 : ℝ)..s, ∫ x, f t x z ∂μ.map e : ℝ)
  have hu : limsup (u ∘ fun t => a * t) atTop = longTimeHorizontalAverage (μ.map e) f z := by
    rw [limsup_comp, hm, longTimeHorizontalAverage_def]
  rw [← hu, ← EReal.limsup_const_mul_of_nonneg_of_ne_top (by exact_mod_cast hc)
    (EReal.coe_ne_top c)]
  rw [longTimeHorizontalAverage_def]
  apply limsup_congr
  filter_upwards with s
  simp only [Function.comp_apply, u, he.integral_map, MeasureTheory.integral_const_mul,
    interval_average_eq, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul,
    integral_comp_mul_left (fun t => ∫ x, f t (e x) z ∂μ) ha.ne', mul_zero, mul_inv_rev,
    ← EReal.coe_mul]
  congr 1
  ring

/-- Vertical heat flux of the instantaneous vertical profiles of velocity and temperature. -/
noncomputable def verticalHeatFlux (w T : ℝ → ℝ) (z : ℝ) : ℝ :=
  w z * T z - deriv T z

/-- The convective term minus the vertical temperature derivative. -/
theorem verticalHeatFlux_def (w T : ℝ → ℝ) (z : ℝ) :
    verticalHeatFlux w T z = w z * T z - deriv T z := (rfl)

/-- Rescaling the vertical velocity and height multiplies the flux by `H`. -/
theorem verticalHeatFlux_rescale (H : ℝ) (w T : ℝ → ℝ) (z : ℝ) :
    verticalHeatFlux (fun y => H * w (H * y)) (fun y => T (H * y)) z =
      H * verticalHeatFlux w T (H * z) := by
  rw [verticalHeatFlux_def, verticalHeatFlux_def, deriv_comp_mul_left H T, smul_eq_mul,
    mul_sub, mul_assoc]

/-- The conduction profile gives a constant flux equal to the unit drop divided by height. -/
@[simp]
theorem verticalHeatFlux_conduction (H z : ℝ) :
    verticalHeatFlux 0 (fun y => 1 - y / H) z = 1 / H := by
  simp [verticalHeatFlux_def, ((hasDerivAt_id' z).div_const H |>.const_sub 1).deriv]

/-- Height average of the long-time horizontal mean of the vertical heat flux. -/
noncomputable def nusseltNumber (H : ℝ) (w T : ℝ → X → ℝ → ℝ) : ℝ :=
  ⨍ z in (0 : ℝ)..H,
    (longTimeHorizontalAverage μ (fun t x => verticalHeatFlux (w t x) (T t x)) z).toReal

/-- Compute the Nusselt number by integrating the real part of the upper mean in height. -/
theorem nusseltNumber_def (H : ℝ) (w T : ℝ → X → ℝ → ℝ) :
    nusseltNumber μ H w T = ⨍ z in (0 : ℝ)..H,
      (longTimeHorizontalAverage μ (fun t x => verticalHeatFlux (w t x) (T t x)) z).toReal := (rfl)

/-- Pure conduction gives `1 / H`, hence one at unit height. -/
@[simp]
theorem nusseltNumber_conduction [IsProbabilityMeasure μ] (H : ℝ) :
    nusseltNumber μ H 0 (fun _ _ y => 1 - y / H) = 1 / H := by
  simp only [nusseltNumber_def, Pi.zero_apply, longTimeHorizontalAverage_profile,
    EReal.toReal_coe, verticalHeatFlux_conduction, interval_average_eq, sub_zero,
    intervalIntegral.integral_const, smul_eq_mul]
  by_cases hH : H = 0
  · simp [hH]
  exact inv_mul_cancel_left₀ hH _

/-- Under parabolic time scaling and horizontal change of coordinates `e` (in particular
`x ↦ H • x`), the unit-height Nusselt number is `H` times the original number.
The original cell carries the pushforward of the unit layer's normalized cell measure. -/
theorem nusseltNumber_rescale {e : X → Y} (he : MeasurableEmbedding e)
    {H : ℝ} (hH : 0 ≤ H) (w T : ℝ → Y → ℝ → ℝ) :
    nusseltNumber μ 1 (fun t x y => H * w (H ^ 2 * t) (e x) (H * y))
      (fun t x y => T (H ^ 2 * t) (e x) (H * y)) =
      H * nusseltNumber (μ.map e) H w T := by
  rcases hH.eq_or_lt with h | h
  · subst H
    simp [nusseltNumber_def, verticalHeatFlux_def, longTimeHorizontalAverage_def,
      interval_average_eq]
  let f := fun t x => verticalHeatFlux (w t x) (T t x)
  let g := fun z => (longTimeHorizontalAverage (μ.map e) f z).toReal
  have hflux (z : ℝ) :
      longTimeHorizontalAverage μ (fun t x => verticalHeatFlux
        (fun y => H * w (H ^ 2 * t) (e x) (H * y))
        (fun y => T (H ^ 2 * t) (e x) (H * y))) z =
      H * longTimeHorizontalAverage (μ.map e) f (H * z) := by
    simpa only [longTimeHorizontalAverage_def, verticalHeatFlux_rescale] using
      longTimeHorizontalAverage_rescale μ he (pow_pos h 2) h.le f (H * z)
  simp only [nusseltNumber_def, hflux, EReal.toReal_mul, EReal.toReal_coe, interval_average_eq,
    sub_zero, inv_one, one_mul, intervalIntegral.integral_const_mul, smul_eq_mul]
  rw [integral_comp_mul_left g h.ne', mul_zero, mul_one, smul_eq_mul]

end TauCeti.RayleighBenard
