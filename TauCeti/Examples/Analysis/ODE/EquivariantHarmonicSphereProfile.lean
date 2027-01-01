/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The profile of the equivariant harmonic spheres

A `k`-equivariant map from the plane to the unit sphere has the form
`r e^{iθ} ↦ (sin u cos kθ, sin u sin kθ, cos u)` for a profile `u = u(r)`. For such maps the
harmonic map heat flow reduces to `u_t = u_rr + u_r / r - k² sin (2u) / (2r²)`, and the Dirichlet
energy to `2π ∫₀^∞ ½ (u_r² + k² sin² u / r²) r dr`. This file checks that the explicit profile
`Q(r) = 2 arctan (r ^ k)` is a stationary solution of the reduced equation and has reduced
energy `4πk`.

Only the reduced radial equation and the reduced radial integral are treated here. Their
derivation from maps of the plane into the sphere is not formalised.

## Main results

Everything is in the namespace `TauCeti.Examples.EquivariantHarmonicSphereProfile`.

* `harmonicSphereProfile`: the profile `Q(r) = 2 arctan (r ^ k)`.
* `harmonicSphereProfile_zero_right`, `tendsto_harmonicSphereProfile_atTop`: for `k ≠ 0`, the
  profile goes from `0` at the origin to `π` at infinity.
* `hasDerivAt_harmonicSphereProfile`: `Q' = k sin Q / r` for `r ≠ 0`.
* `deriv_deriv_add_deriv_div_harmonicSphereProfile`: `Q'' + Q' / r = k² sin (2Q) / (2r²)` for
  `r ≠ 0`.
* `two_pi_mul_integral_energyDensity_harmonicSphereProfile`: the reduced energy is `4πk`.

## References

* J. Jendrej and A. Lawrie, *Bubble decomposition for the harmonic map heat flow in the
  equivariant case*, arXiv:2210.14963, §1.1: the reduced equation (1.2), the reduced energy, the
  profile `Q` and its energy `4πk`.
-/

public section

open Real MeasureTheory Filter Set
open scoped Topology

namespace TauCeti.Examples.EquivariantHarmonicSphereProfile

/-- The profile `Q(r) = 2 arctan (r ^ k)`: the polar angle, at planar radius `r`, of the
`k`-equivariant map `r e^{iθ} ↦ (sin Q cos kθ, sin Q sin kθ, cos Q)` into the unit sphere.
For `k = 0` it is the constant `π / 2`. -/
noncomputable def harmonicSphereProfile (k : ℕ) (r : ℝ) : ℝ :=
  2 * arctan (r ^ k)

/-- Unfolding lemma for `harmonicSphereProfile`. -/
theorem harmonicSphereProfile_def (k : ℕ) (r : ℝ) :
    harmonicSphereProfile k r = 2 * arctan (r ^ k) := (rfl)

/-- The profile of degree `0` is the constant `π / 2`. -/
@[simp]
theorem harmonicSphereProfile_zero_left (r : ℝ) : harmonicSphereProfile 0 r = π / 2 := by
  rw [harmonicSphereProfile_def, pow_zero, arctan_one]
  ring

/-- A profile of nonzero degree vanishes at the origin. -/
@[simp]
theorem harmonicSphereProfile_zero_right {k : ℕ} (hk : k ≠ 0) : harmonicSphereProfile k 0 = 0 := by
  simp [harmonicSphereProfile_def, hk]

/-- The profile is smooth, and even analytic, on the whole line. -/
@[fun_prop]
theorem contDiff_harmonicSphereProfile (k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (harmonicSphereProfile k) := by
  rw [funext (harmonicSphereProfile_def k)]
  exact contDiff_const.mul (contDiff_arctan.comp (by fun_prop))

/-- The profile is continuous on the whole line. -/
@[fun_prop]
theorem continuous_harmonicSphereProfile (k : ℕ) : Continuous (harmonicSphereProfile k) :=
  (contDiff_harmonicSphereProfile k (n := 0)).continuous

/-- A profile of nonzero degree tends to `π` at infinity. -/
theorem tendsto_harmonicSphereProfile_atTop {k : ℕ} (hk : k ≠ 0) :
    Tendsto (harmonicSphereProfile k) atTop (𝓝 π) := by
  have h := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_pow_atTop (α := ℝ) hk)).const_mul 2
  rw [mul_div_cancel₀ π two_ne_zero] at h
  exact h.congr fun r ↦ (harmonicSphereProfile_def k r).symm

/-- The profile `Q` satisfies the first-order equation `Q'(r) = k sin (Q r) / r` for `r ≠ 0`. -/
theorem hasDerivAt_harmonicSphereProfile (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (harmonicSphereProfile k) (k * sin (harmonicSphereProfile k r) / r) r := by
  have h := ((hasDerivAt_pow k r).arctan.const_mul 2).congr_of_eventuallyEq
    (.of_forall (harmonicSphereProfile_def k))
  refine h.congr_deriv ?_
  rw [harmonicSphereProfile_def, sin_two_mul_arctan]
  cases k with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    field_simp
    ring

/-- The profile `Q` solves the stationary radial equation `Q'' + Q' / r = k² sin (2Q) / (2r²)` of
the `k`-equivariant harmonic map heat flow, for `r ≠ 0`. -/
theorem deriv_deriv_add_deriv_div_harmonicSphereProfile (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (harmonicSphereProfile k)) r + deriv (harmonicSphereProfile k) r / r =
      k ^ 2 * sin (2 * harmonicSphereProfile k r) / (2 * r ^ 2) := by
  have h := hasDerivAt_harmonicSphereProfile k hr
  have he : deriv (harmonicSphereProfile k) =ᶠ[𝓝 r]
      fun x ↦ k * sin (harmonicSphereProfile k x) / x := by
    filter_upwards [eventually_ne_nhds hr] with x hx
      using (hasDerivAt_harmonicSphereProfile k hx).deriv
  rw [he.deriv_eq, ((h.sin.const_mul (k : ℝ)).fun_div (hasDerivAt_id' r) hr).deriv, h.deriv,
    sin_two_mul (harmonicSphereProfile k r)]
  field_simp
  ring

/-- The reduced radial Dirichlet energy `2π ∫₀^∞ ½ (Q'² + k² sin² Q / r²) r dr` of the profile
`Q` equals `4πk`. For `k = 0` the profile is constant and both sides vanish. -/
theorem two_pi_mul_integral_energyDensity_harmonicSphereProfile (k : ℕ) :
    2 * π * (∫ r in Ioi (0 : ℝ),
      ((deriv (harmonicSphereProfile k) r) ^ 2 +
        (k : ℝ) ^ 2 * sin (harmonicSphereProfile k r) ^ 2 / r ^ 2) / 2 * r) =
      4 * π * k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [funext harmonicSphereProfile_zero_left]
  -- By the first-order equation, the integrand is the derivative of `-k cos Q`.
  have hc : Continuous fun r ↦ -(k : ℝ) * cos (harmonicSphereProfile k r) := by fun_prop
  have hlim := ((continuous_cos.tendsto π).comp
    (tendsto_harmonicSphereProfile_atTop hk)).const_mul (-(k : ℝ))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc.continuousWithinAt (fun r hr ↦ ?_)
    (fun r hr ↦ ?_) hlim, harmonicSphereProfile_zero_right hk, cos_pi, cos_zero]
  · ring
  · have hr' : r ≠ 0 := (mem_Ioi.mp hr).ne'
    have h := hasDerivAt_harmonicSphereProfile k hr'
    refine (h.cos.const_mul (-(k : ℝ))).congr_deriv ?_
    rw [h.deriv]
    field_simp
    ring
  · have : 0 < r := hr
    positivity

end TauCeti.Examples.EquivariantHarmonicSphereProfile
