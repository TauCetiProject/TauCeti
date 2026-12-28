/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv

/-!
# The Lax condition for a strictly convex flux

A jump from a left state `uL` to a right state `uR` of the scalar conservation law
`∂ₜu + ∂ₓf(u) = 0` moves with speed `s` when the Rankine–Hugoniot condition
`f uR - f uL = s * (uR - uL)` holds. For distinct states `uL ≠ uR`, this condition identifies `s`
with the chord slope `slope f uL uR`.

For a flux `f` that is strictly convex on a set containing `uL` and `uR` and differentiable at both
states, Mathlib's strict derivative–slope inequalities (`StrictConvexOn.deriv_lt_slope` and
`StrictConvexOn.slope_lt_deriv`) yield the scalar *Lax condition* `f'(uR) < s < f'(uL)`: the jump
satisfies it exactly when it is compressive, `uR < uL`.

## Main statements

* `StrictConvexOn.lax_iff_of_sub_eq_mul_sub`: for a flux strictly convex on a set containing `uL`
  and `uR` and differentiable at both states, a jump from `uL` to `uR` satisfying the
  Rankine–Hugoniot condition `f uR - f uL = s * (uR - uL)` satisfies `f'(uR) < s < f'(uL)` exactly
  when `uR < uL`.

## Provenance

Adapted from `RankineHugoniot.laxShock_iff_right_lt_left` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/ConservationLaw/Scalar/ConvexShock.lean`, Apache-2.0. PDEAtlas uses
Rankine–Hugoniot and Lax predicates for a flux convex on all of `ℝ` and assumes `uL ≠ uR`; here the
condition is the bare equation, strict convexity is needed only on a set containing the two states,
and the `uL ≠ uR` assumption is dropped.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  §3.4.1 and §3.4.3.
-/

public section

/-- **The Lax condition for a strictly convex flux.** Let `f` be strictly convex on a set `S`
containing the states `uL` and `uR` and differentiable at both `uL` and `uR`. A jump from the
left state `uL` to the right state `uR` with speed `s` satisfying the Rankine–Hugoniot
condition `f uR - f uL = s * (uR - uL)` satisfies the Lax condition `f'(uR) < s < f'(uL)`
exactly when it is compressive, `uR < uL`. -/
theorem StrictConvexOn.lax_iff_of_sub_eq_mul_sub {S : Set ℝ} {f : ℝ → ℝ} {s uL uR : ℝ}
    (hf : StrictConvexOn ℝ S f) (hL : uL ∈ S) (hR : uR ∈ S)
    (h : f uR - f uL = s * (uR - uL))
    (hdL : DifferentiableAt ℝ f uL) (hdR : DifferentiableAt ℝ f uR) :
    deriv f uR < s ∧ s < deriv f uL ↔ uR < uL := by
  have hslope (hne : uR ≠ uL) : s = slope f uL uR := by
    rw [slope_def_field, h, mul_div_cancel_right₀ _ (sub_ne_zero.2 hne)]
  refine ⟨fun hs ↦ ?_, fun hlt ↦ ?_⟩
  · rcases lt_trichotomy uR uL with hlt | rfl | hlt
    · exact hlt
    · exact absurd (hs.1.trans hs.2) (lt_irrefl _)
    · rw [hslope hlt.ne'] at hs
      exact absurd ((hf.deriv_lt_slope hL hR hlt hdL).trans hs.2) (lt_irrefl _)
  · rw [hslope hlt.ne, slope_comm]
    exact ⟨hf.deriv_lt_slope hR hL hlt hdR, hf.slope_lt_deriv hR hL hlt hdL⟩
