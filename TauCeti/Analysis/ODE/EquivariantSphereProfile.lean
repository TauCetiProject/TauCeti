/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Equivariant harmonic sphere profiles

The first-order equation for a radial angle profile implies the stationary equation
on the punctured plane. The radial energy is the change in a cosine potential.
-/

public section

open Real MeasureTheory Filter Set Topology

namespace TauCeti

/-- The polar angle of the `k`-equivariant equivariant harmonic sphere. -/
noncomputable def equivariantSphereProfile (k : ℕ) (r : ℝ) : ℝ :=
  2 * arctan (r ^ k)

namespace equivariantSphereProfile

/-- First-order profile equation on the punctured real line. -/
theorem hasDerivAt (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (equivariantSphereProfile k) (k * sin (equivariantSphereProfile k r) / r) r := by
  unfold equivariantSphereProfile
  convert ((hasDerivAt_pow k r).arctan.const_mul 2) using 1
  rw [sin_two_mul, sin_arctan, cos_arctan]
  have hs := Real.sq_sqrt (show 0 ≤ 1 + (r ^ k) ^ 2 by positivity)
  have hp : 0 < √(1 + (r ^ k) ^ 2) := by positivity
  field_simp
  rw [hs]
  cases k with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ]
    ring

/-- The stationary equivariant heat equation away from the origin. -/
theorem stationary (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (equivariantSphereProfile k)) r + deriv (equivariantSphereProfile k) r / r =
      k ^ 2 * sin (2 * equivariantSphereProfile k r) / (2 * r ^ 2) := by
  have h := hasDerivAt k hr
  have he : deriv (equivariantSphereProfile k) =ᶠ[𝓝 r]
      fun x => k * sin (equivariantSphereProfile k x) / x := by
    filter_upwards [eventually_ne_nhds hr] with x hx using (hasDerivAt k hx).deriv
  rw [he.deriv_eq]
  erw [((h.sin.const_mul (k : ℝ)).div (hasDerivAt_id' r) hr).deriv,
    h.deriv, sin_two_mul (equivariantSphereProfile k r)]
  field_simp
  ring

/-- Total energy of the `k`-equivariant profile, including the constant profile at degree zero. -/
theorem energy (k : ℕ) :
    2 * π * (∫ r in Ioi (0 : ℝ),
      ((deriv (equivariantSphereProfile k) r) ^ 2 +
        (k : ℝ) ^ 2 * sin (equivariantSphereProfile k r) ^ 2 / r ^ 2) / 2 * r) =
      4 * π * k := by
  let F := fun r => -(k : ℝ) * cos (equivariantSphereProfile k r)
  have hc : Continuous F := by unfold F equivariantSphereProfile; fun_prop
  have hlim : Tendsto F atTop (𝓝 (k : ℝ)) := by
    by_cases hk : k = 0
    · simp [F, hk]
    have ht := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_pow_atTop hk : Tendsto (fun x : ℝ => x ^ k) atTop atTop)
    simpa [F, equivariantSphereProfile, Function.comp_def, show 2 * (π / 2) = π by ring] using
      ((continuous_cos.continuousAt.tendsto.comp (ht.const_mul 2)).const_mul (-(k : ℝ)))
  have hz : F 0 = -(k : ℝ) := by
    by_cases hk : k = 0 <;> simp [F, equivariantSphereProfile, hk]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc.continuousWithinAt _ _ hlim, hz]
  · ring
  · intro r hr
    have h := hasDerivAt k (show 0 < r from hr).ne'
    rw [h.deriv]
    convert h.cos.const_mul (-(k : ℝ)) using 1
    have : 0 < r := hr
    field_simp
    ring
  · intro r hr
    have : 0 < r := hr
    positivity

end equivariantSphereProfile

end TauCeti
