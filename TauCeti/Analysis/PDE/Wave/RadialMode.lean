/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rescaling a radial Klein–Gordon mode

For a complex radial mode `R`, put `ψ = rR` and write `D ∂ᵣ` for the tortoise derivative.
The flux equation `(r² D R')' = r² q R` becomes `(D ψ')' = (r q + D') R`.
In particular, taking `q = ℓ(ℓ+1)/r² + m² - ω²/D` away from the horizons and multiplying
by `D` gives the potential `D (ℓ(ℓ+1)/r² + m² + D'/r)` in the tortoise equation.
The flux formulation itself makes sense even at a horizon.
-/

public section

open Filter Topology

namespace TauCeti

/-- Equivalence of the radial flux and rescaled mode equations at a nonzero radius.
The coefficient `q` is only needed at the evaluation point. Neither side presupposes
existence of a second derivative of the mode. -/
theorem hasDerivAt_radialFlux_iff {D R : ℝ → ℂ} {r : ℝ} (hr : r ≠ 0)
    (hD : DifferentiableAt ℝ D r) (hR : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ R x) (q : ℂ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2 * D x * deriv R x) ((r : ℂ) ^ 2 * q * R r) r ↔
      HasDerivAt (fun x ↦ D x * deriv (fun y : ℝ ↦ (y : ℂ) * R y) x)
        (((r : ℂ) * q + deriv D r) * R r) r := by
  have hc (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hp := hD.hasDerivAt.fun_mul hR.self_of_nhds.hasDerivAt
  have hψ : ∀ᶠ x in 𝓝 r, deriv (fun y : ℝ ↦ (y : ℂ) * R y) x =
      R x + (x : ℂ) * deriv R x := by
    filter_upwards [hR] with x hx
    simpa only [one_mul] using ((hc x).fun_mul hx.hasDerivAt).deriv
  constructor
  · intro h
    have hd := hp.fun_add (h.fun_div (hc r) hn)
    convert hd.congr_of_eventuallyEq (f₁ := fun x ↦
      D x * deriv (fun y : ℝ ↦ (y : ℂ) * R y) x) ?_ using 1
    · field_simp
      ring
    · filter_upwards [hψ, eventually_ne_nhds hr] with x hx hne
      have : (x : ℂ) ≠ 0 := by exact_mod_cast hne
      rw [hx]
      field_simp
  · intro h
    have hd := (hc r).fun_mul (h.fun_sub hp)
    convert hd.congr_of_eventuallyEq (f₁ := fun x : ℝ ↦ (x : ℂ) ^ 2 * D x * deriv R x) ?_ using 1
    · rw [hψ.self_of_nhds]
      ring
    · filter_upwards [hψ] with x hx
      rw [hx]
      ring

end TauCeti
