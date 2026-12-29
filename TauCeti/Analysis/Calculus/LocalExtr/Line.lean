/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Bounding a derivative along a line through a local extremum

Let `u, φ : V → ℝ` on a real normed space `V`, with `φ` differentiable at `x₀`. If `u - φ` has a
local maximum at `x₀`, then near `x₀` the function `φ` changes at least as much as `u`, so a
bound on the left difference quotients of `u` along the line `h ↦ x₀ + h • w` bounds those of
`φ`, and in the limit the directional derivative `Dφ(x₀) w`. A local minimum of `u - φ` gives
the mirror bound.

## Main statements

* `TauCeti.fderiv_apply_le_of_isLocalMax`: if `u - φ` has a local maximum at `x₀` and the left
  difference quotients of `u` along `h ↦ x₀ + h • w` are at most `c`, then `Dφ(x₀) w ≤ c`;
* `TauCeti.le_fderiv_apply_of_isLocalMin`: if `u - φ` has a local minimum at `x₀` and the left
  difference quotients of `u` along `h ↦ x₀ + h • w` are at least `c`, then `c ≤ Dφ(x₀) w`.
-/

public section

namespace TauCeti

open Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u φ : V → ℝ} {x₀ w : V} {c : ℝ}

/-- **Test function above `u` along a line.** If `φ` is differentiable at `x₀`, `u - φ` has a local
maximum at `x₀`, and the left difference quotients `(u (x₀ + h • w) - u x₀) / h` of `u` along the
line `h ↦ x₀ + h • w` are at most `c` for small `h < 0`, that is `c h ≤ u (x₀ + h • w) - u x₀`,
then `Dφ(x₀) w ≤ c`, by comparing with the left difference quotients of `φ`. -/
theorem fderiv_apply_le_of_isLocalMax (hφ : DifferentiableAt ℝ φ x₀)
    (hmax : IsLocalMax (fun x ↦ u x - φ x) x₀)
    (hu : ∀ᶠ h in 𝓝[<] 0, c * h ≤ u (x₀ + h • w) - u x₀) :
    fderiv ℝ φ x₀ w ≤ c := by
  have hline : Tendsto (fun h : ℝ ↦ x₀ + h • w) (𝓝 0) (𝓝 x₀) := by
    simpa using (show Continuous fun h : ℝ ↦ x₀ + h • w by fun_prop).tendsto 0
  refine le_of_tendsto
    (by simpa using (hφ.hasFDerivAt.hasLineDerivAt w).tendsto_slope_zero_left) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hline.eventually hmax), hu]
    with h (hh : h < 0) hmaxh huh
  calc h⁻¹ * (φ (x₀ + h • w) - φ x₀) ≤ h⁻¹ * (c * h) :=
        mul_le_mul_of_nonpos_left (by linarith) (inv_nonpos.2 hh.le)
    _ = c := by field_simp [hh.ne]

/-- **Test function below `u` along a line.** If `φ` is differentiable at `x₀`, `u - φ` has a local
minimum at `x₀`, and the left difference quotients `(u (x₀ + h • w) - u x₀) / h` of `u` along the
line `h ↦ x₀ + h • w` are at least `c` for small `h < 0`, that is `u (x₀ + h • w) - u x₀ ≤ c h`,
then `c ≤ Dφ(x₀) w`. -/
theorem le_fderiv_apply_of_isLocalMin (hφ : DifferentiableAt ℝ φ x₀)
    (hmin : IsLocalMin (fun x ↦ u x - φ x) x₀)
    (hu : ∀ᶠ h in 𝓝[<] 0, u (x₀ + h • w) - u x₀ ≤ c * h) :
    c ≤ fderiv ℝ φ x₀ w := by
  have h := fderiv_apply_le_of_isLocalMax (u := fun x ↦ -u x) (c := -c) hφ.neg
    (by simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using hmin.neg)
    (hu.mono fun h hh ↦ by linarith)
  rw [fderiv_neg] at h
  simpa using h

end TauCeti
