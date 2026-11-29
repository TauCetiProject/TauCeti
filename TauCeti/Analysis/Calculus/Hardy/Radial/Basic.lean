/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The weighted radial Hardy inequality

For a compactly supported real C¹ function, the square of its derivative with weight
r^(n-1) controls the square of the function with weight r^(n-3), with the Hardy constant
((n-2)/2)^2. The square completion only uses integer powers and allows a nonzero value at
the origin. This is the radial estimate in the stability calculation for cones.

## References

* O. Chodosh, *Introduction to minimal surfaces*, Proposition 26.1.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace TauCeti

private theorem integral_radial_hardy_cross_integrable {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (m : ℕ) :
    Integrable (fun r : ℝ ↦ r ^ (m + 1) * f r * deriv f r) := by
  refine (((continuous_id.pow (m + 1)).mul hf.continuous).mul
    (hf.continuous_deriv le_rfl)).integrable_of_hasCompactSupport ?_
  exact hfc.deriv.mul_left (f := fun r : ℝ ↦ r ^ (m + 1) * f r)

private theorem integral_radial_hardy_cross {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (m : ℕ) :
    (m + 1 : ℝ) * (∫ r in Ioi (0 : ℝ), r ^ m * f r ^ 2) +
      2 * (∫ r in Ioi (0 : ℝ), r ^ (m + 1) * f r * deriv f r) = 0 := by
  have hD : ∀ r : ℝ, deriv (fun x ↦ x ^ (m + 1) * f x ^ 2) r =
      (m + 1 : ℝ) * (r ^ m * f r ^ 2) + 2 * (r ^ (m + 1) * f r * deriv f r) := by
    intro r
    have hd := ((hasDerivAt_id r).pow (m + 1)).mul
      (((hf.differentiable one_ne_zero r).hasDerivAt).pow 2)
    refine hd.deriv.trans ?_
    simp only [Pi.pow_apply, id_eq, Nat.cast_succ, Nat.add_sub_cancel]
    ring
  have hc : ContDiff ℝ 1 (fun x ↦ x ^ (m + 1) * f x ^ 2) :=
    (contDiff_id.pow _).mul (hf.pow _)
  have hs : HasCompactSupport (fun x ↦ x ^ (m + 1) * f x ^ 2) :=
    (HasCompactSupport.mul_left (f := fun r : ℝ ↦ r ^ (m + 1))
      (show HasCompactSupport (fun r : ℝ ↦ (f) r ^ 2) from
        hfc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)))
  have hiA : Integrable (fun r ↦ r ^ m * f r ^ 2) :=
    ((continuous_id.pow m).mul (hf.continuous.pow 2)).integrable_of_hasCompactSupport
      ((HasCompactSupport.mul_left (f := fun r : ℝ ↦ r ^ m)
      (show HasCompactSupport (fun r : ℝ ↦ (f) r ^ 2) from
        hfc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp))))
  have hiB : Integrable (fun r ↦ r ^ (m + 1) * f r * deriv f r) :=
    integral_radial_hardy_cross_integrable hf hfc m
  have h := hs.integral_Ioi_deriv_eq hc 0
  simp_rw [hD] at h
  rw [integral_add (hiA.integrableOn.const_mul _) (hiB.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul] at h
  simpa using h

/-- The difference between the two weighted Hardy energies is the integral of the completed
square. The boundary at zero disappears because the differentiated power is m+1. -/
theorem radialHardy_weighted_remainder {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (m : ℕ) :
    (∫ r in Ioi (0 : ℝ), r ^ (m + 2) * deriv f r ^ 2) -
      ((m + 1 : ℝ) / 2) ^ 2 * (∫ r in Ioi (0 : ℝ), r ^ m * f r ^ 2) =
      ∫ r in Ioi (0 : ℝ), r ^ m * (r * deriv f r + ((m + 1 : ℝ) / 2) * f r) ^ 2 := by
  let a : ℝ := (m + 1 : ℝ) / 2
  let A := fun r : ℝ ↦ r ^ m * f r ^ 2
  let B := fun r : ℝ ↦ r ^ (m + 1) * f r * deriv f r
  let D := fun r : ℝ ↦ r ^ (m + 2) * deriv f r ^ 2
  have hfd := hf.continuous_deriv le_rfl
  have hiA : Integrable A := ((continuous_id.pow m).mul (hf.continuous.pow 2)
    ).integrable_of_hasCompactSupport ((HasCompactSupport.mul_left (f := fun r : ℝ ↦ r ^ m)
      (show HasCompactSupport (fun r : ℝ ↦ (f) r ^ 2) from
        hfc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp))))
  have hiB : Integrable B := integral_radial_hardy_cross_integrable hf hfc m
  have hiD : Integrable D := ((continuous_id.pow (m + 2)).mul (hfd.pow 2)
    ).integrable_of_hasCompactSupport ((HasCompactSupport.mul_left (f := fun r : ℝ ↦ r ^ (m + 2))
      (show HasCompactSupport (fun r : ℝ ↦ (deriv f) r ^ 2) from
        hfc.deriv.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp))))
  have hsq (r : ℝ) :
      r ^ m * (r * deriv f r + a * f r) ^ 2 = (D r + (2 * a) * B r) + a ^ 2 * A r := by
    dsimp only [A, B, D]
    rw [pow_add r m 2, pow_succ]
    ring
  have hlin : (∫ r in Ioi (0 : ℝ), (D r + (2 * a) * B r) + a ^ 2 * A r) =
      (∫ r in Ioi (0 : ℝ), D r + (2 * a) * B r) +
        ∫ r in Ioi (0 : ℝ), a ^ 2 * A r :=
    integral_add (hiD.integrableOn.add (hiB.integrableOn.const_mul (2 * a)))
      (hiA.integrableOn.const_mul (a ^ 2))
  have hadd : (∫ r in Ioi (0 : ℝ), D r + (2 * a) * B r) =
      (∫ r in Ioi (0 : ℝ), D r) + ∫ r in Ioi (0 : ℝ), (2 * a) * B r :=
    integral_add hiD.integrableOn (hiB.integrableOn.const_mul (2 * a))
  have hcross : (2 * a) * (∫ r in Ioi (0 : ℝ), A r) +
      2 * (∫ r in Ioi (0 : ℝ), B r) = 0 := by
    have ha : 2 * a = (m + 1 : ℝ) := by
      dsimp only [a]
      ring
    rw [ha]
    exact integral_radial_hardy_cross hf hfc m
  have hcancel := congrArg (fun x : ℝ ↦ a * x) hcross
  -- Fold the names of the two integrands and the coefficient before expanding the square.
  change (∫ r in Ioi (0 : ℝ), D r) - a ^ 2 * (∫ r in Ioi (0 : ℝ), A r) =
    ∫ r in Ioi (0 : ℝ), r ^ m * (r * deriv f r + a * f r) ^ 2
  simp_rw [hsq]
  rw [hlin, hadd, integral_const_mul, integral_const_mul]
  linear_combination -hcancel

/-- The weighted Hardy inequality on the positive half-line. The integer weight powers are
m and m+2. There is no boundary condition at zero. -/
theorem radialHardy_weighted {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (m : ℕ) :
    ((m + 1 : ℝ) / 2) ^ 2 * (∫ r in Ioi (0 : ℝ), r ^ m * f r ^ 2) ≤
      ∫ r in Ioi (0 : ℝ), r ^ (m + 2) * deriv f r ^ 2 := by
  apply sub_nonneg.mp
  rw [radialHardy_weighted_remainder hf hfc m]
  exact setIntegral_nonneg measurableSet_Ioi fun _ hr ↦
    mul_nonneg (pow_nonneg hr.le _) (sq_nonneg _)

/-- The radial Hardy inequality in dimension n ≥ 3. -/
theorem radialHardy {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {n : ℕ} (hn : 3 ≤ n) :
    (((n : ℝ) - 2) / 2) ^ 2 * (∫ r in Ioi (0 : ℝ), r ^ (n - 3) * f r ^ 2) ≤
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * deriv f r ^ 2 := by
  have hp : n - 3 + 2 = n - 1 := by omega
  have hq : ((n - 3 : ℕ) : ℝ) + 1 = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  simpa only [hp, hq] using radialHardy_weighted hf hfc (n - 3)

end TauCeti
