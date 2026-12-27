/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.Calculus.MeanValue

/-!
# The travel time of a scalar autonomous equation

Let `v : ℝ → ℝ` be a nowhere vanishing velocity. A function `F` with derivative `1 / v` measures
the time a solution of `x' = v x` needs to move: along a solution `γ`, the difference
`F (γ t) - F (γ s)` is `t - s`. The solutions defined for all times are exactly the curves with
`F (γ t) = t + F (γ 0)`. If `F` is surjective, there is exactly one of them through every point,
namely `t ↦ F⁻¹ (t + F x)`. No Lipschitz condition on `v`, and not even its continuity, is used.

## Main results

* `IsIntegralCurveOn.sub_eq_sub_of_hasDerivAt_inv`: the travel time between two points of a
  solution is the elapsed time.
* `TauCeti.isIntegralCurve_iff_forall_eq_add`: the global solutions are the curves with
  `F (γ t) = t + F (γ 0)`.
* `TauCeti.existsUnique_isIntegralCurve_of_hasDerivAt_inv`: the initial value problem has a unique
  global solution if `F` is surjective.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, AMS 2012, §1.3.
-/

public section

open Function Set

variable {v F γ : ℝ → ℝ} {s : Set ℝ}

/-- **The travel time along a solution.** Let `γ` solve `x' = v x` on a preconnected set of times
on which `v` does not vanish along `γ`, and let `F` have derivative `1 / v` along `γ`. Then
`F (γ t) - F (γ t₀) = t - t₀` for all times `t₀` and `t` of the set. -/
theorem IsIntegralCurveOn.sub_eq_sub_of_hasDerivAt_inv (hγ : IsIntegralCurveOn γ (fun _ ↦ v) s)
    (hs : IsPreconnected s) (hF : ∀ t ∈ s, HasDerivAt F (v (γ t))⁻¹ (γ t))
    (hv : ∀ t ∈ s, v (γ t) ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    F (γ t) - F (γ t₀) = t - t₀ := by
  have hd (r : ℝ) (hr : r ∈ s) : HasDerivWithinAt (fun r ↦ F (γ r) - r) 0 s r := by
    simpa [inv_mul_cancel₀ (hv r hr), Function.comp_def, Pi.sub_def] using
      ((hF r hr).comp_hasDerivWithinAt r (hγ r hr)).sub (hasDerivWithinAt_id r s)
  linarith [hs.eq_of_hasDerivWithinAt_zero hd ht₀ ht]

namespace TauCeti

/-- **The solutions of a scalar autonomous equation.** If `F` has derivative `1 / v` for a nowhere
vanishing `v`, then `γ` solves `x' = v x` for all times if and only if
`F (γ t) = t + F (γ 0)` for all `t`. -/
theorem isIntegralCurve_iff_forall_eq_add (hF : ∀ x, HasDerivAt F (v x)⁻¹ x)
    (hv : ∀ x, v x ≠ 0) :
    IsIntegralCurve γ (fun _ ↦ v) ↔ ∀ t, F (γ t) = t + F (γ 0) := by
  refine ⟨fun hγ t ↦ ?_, fun h t ↦ ?_⟩
  · linarith [(hγ.isIntegralCurveOn univ).sub_eq_sub_of_hasDerivAt_inv isPreconnected_univ
      (fun t _ ↦ hF (γ t)) (fun t _ ↦ hv (γ t)) (mem_univ 0) (mem_univ t)]
  · -- The equation makes `F` surjective, so `γ` is a translate of its differentiable inverse.
    have hs : Surjective F := fun y ↦ ⟨γ (y - F (γ 0)), by rw [h, sub_add_cancel]⟩
    obtain ⟨g, hgF, -, hg⟩ := hs.exists_inverse_hasDerivAt hF fun x ↦ inv_ne_zero (hv x)
    have hγ : γ = fun t ↦ g (t + F (γ 0)) := funext fun t ↦ by rw [← h, hgF]
    have hd := (hg (t + F (γ 0))).comp_add_const t (F (γ 0))
    rwa [← hγ, ← h, hgF, inv_inv] at hd

/-- **The initial value problem.** If a surjective function `F` has derivative `1 / v` for a nowhere
vanishing `v`, then through every point `x` at time `0` there is exactly one solution of
`x' = v x` defined for all times. -/
theorem existsUnique_isIntegralCurve_of_hasDerivAt_inv (hF : ∀ x, HasDerivAt F (v x)⁻¹ x)
    (hv : ∀ x, v x ≠ 0) (hs : Surjective F) (x : ℝ) :
    ∃! γ : ℝ → ℝ, IsIntegralCurve γ (fun _ ↦ v) ∧ γ 0 = x := by
  obtain ⟨g, hgF, hFg, -⟩ := hs.exists_inverse_hasDerivAt hF fun x ↦ inv_ne_zero (hv x)
  refine ⟨fun t ↦ g (t + F x), ⟨(isIntegralCurve_iff_forall_eq_add hF hv).2 fun t ↦ by
    simp [hFg _, hgF x], by simp [hgF x]⟩, fun γ ⟨hγ, h0⟩ ↦ funext fun t ↦ ?_⟩
  rw [← h0, ← (isIntegralCurve_iff_forall_eq_add hF hv).1 hγ t, hgF]

end TauCeti
