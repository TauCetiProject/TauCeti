/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Viscosity.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Doubling the variables

The comparison principles for viscosity solutions are proved by doubling the variables: to compare
a subsolution `u` with a supersolution `v`, one maximizes `u(z) - v(w) - Ψ(z, w)` for a penalty
`Ψ` that is large when `z` and `w` are far apart. At a local maximum `(z, w)`, freezing `w` gives a
test function `Ψ(·, w)` touching `u` from above at `z`, and freezing `z` gives a test function
`-Ψ(z, ·)` touching `v` from below at `w`. Neither `u` nor `v` needs to be differentiable.

This file records the two resulting viscosity inequalities, for arbitrary first-order equations
`F = 0` and `G = 0` in the sense of `TauCeti.Analysis.PDE.Viscosity.Basic`.

## Main statements

* `TauCeti.IsViscositySubsolution.le_zero_and_zero_le_of_isLocalMax`: at a local maximum of
  `u(z) - v(w) - Ψ(z, w)`, `F(z, u(z), D₁Ψ(z, w)) ≤ 0 ≤ G(w, v(w), -D₂Ψ(z, w))`.

## Provenance

Generalized from the Hamilton–Jacobi contact inequality
`IsSpatialViscositySubsolution.doubling_inequality` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/HamiltonJacobi/Viscosity/Comparison.lean`, Apache-2.0.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §10.2, proof of Theorem 1,
  steps 5 and 6.
* M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. 27 (1992), §3.
-/

public section

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F G : V → ℝ → (V →L[ℝ] ℝ) → ℝ} {Ω Ω' : Set V} {u v : V → ℝ}

/-- **Doubling the variables.** If `u` is a viscosity subsolution of `F = 0` in `Ω`, `v` is a
viscosity supersolution of `G = 0` in `Ω'`, and `(z, w) ∈ Ω × Ω'` is a local maximum of
`u(z) - v(w) - Ψ(z, w)` for a penalty `Ψ` whose two slices are `C¹` at the contact points, then
`F(z, u(z), D₁Ψ(z, w)) ≤ 0` and `0 ≤ G(w, v(w), -D₂Ψ(z, w))`. -/
theorem IsViscositySubsolution.le_zero_and_zero_le_of_isLocalMax (hu : IsViscositySubsolution F Ω u)
    (hv : IsViscositySupersolution G Ω' v) {z w : V} (hz : z ∈ Ω) (hw : w ∈ Ω') {Ψ : V → V → ℝ}
    (hΨz : ContDiffAt ℝ 1 (fun x ↦ Ψ x w) z) (hΨw : ContDiffAt ℝ 1 (Ψ z) w)
    (hmax : IsLocalMax (fun q : V × V ↦ u q.1 - v q.2 - Ψ q.1 q.2) (z, w)) :
    F z (u z) (fderiv ℝ (fun x ↦ Ψ x w) z) ≤ 0 ∧ 0 ≤ G w (v w) (-fderiv ℝ (Ψ z) w) := by
  have hleft : IsLocalMax (fun x ↦ u x - Ψ x w) z := by
    have h := hmax.comp_continuous (g := fun x : V ↦ (x, w)) (by fun_prop)
    filter_upwards [h] with x hx
    simp only [Function.comp_apply] at hx
    linarith
  have hright : IsLocalMin (fun x ↦ v x - -Ψ z x) w := by
    have h := hmax.comp_continuous (g := fun x : V ↦ (z, x)) (by fun_prop)
    filter_upwards [h] with x hx
    simp only [Function.comp_apply] at hx
    linarith
  refine ⟨hu.le_zero hz hΨz hleft, ?_⟩
  simpa only [fderiv_fun_neg] using hv.zero_le hw hΨw.neg hright

end TauCeti
