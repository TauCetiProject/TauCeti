/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Positive shear from a far-field velocity

For the Falkner–Skan equation at zero pressure gradient, take velocity `v = f′`, shear
`w = f′′`, and coefficient `g = -f`. The wall velocity is zero and the far-field velocity
is one. The linear equation for the shear rules out reversed flow, including zero wall
shear. The same argument applies in the Blasius normalization with `g = -f / 2`.
-/

public section

open Set Filter Topology

namespace TauCeti

/-- If `v′ = w` and `w′ = g w` on a closed ray and the limiting value of `v` exceeds its
initial value, then `w` is positive even at the endpoint, and `v` increases strictly
without reaching its limit. -/
theorem pos_and_strictMonoOn_of_hasDerivWithinAt_mul_of_tendsto
    {a L : ℝ} {v w g : ℝ → ℝ} (hg : ContinuousOn g (Ici a))
    (hv : ∀ x ∈ Ici a, HasDerivWithinAt v (w x) (Ici a) x)
    (hw : ∀ x ∈ Ici a, HasDerivWithinAt w (g x * w x) (Ici a) x)
    (hlim : Tendsto v atTop (𝓝 L)) (hlt : v a < L) :
    (∀ x ∈ Ici a, 0 < w x) ∧ StrictMonoOn v (Ici a) ∧ ∀ x ∈ Ici a, v x < L := by
  have hc : ContinuousOn v (Ici a) := fun x hx ↦ (hv x hx).continuousWithinAt
  have hd : ∀ x ∈ interior (Ici a), HasDerivWithinAt v (w x) (interior (Ici a)) x :=
    fun x hx ↦ (hv x (interior_subset hx)).mono interior_subset
  have hp : ∀ x ∈ Ici a, 0 < w x := by
    intro x hx
    by_contra! hn
    have hanti : AntitoneOn v (Ici a) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a) hc hd ?_
      intro y hy
      rw [eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg hw hx
        (interior_subset hy), smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn
    exact hlt.not_ge (le_of_tendsto hlim ((eventually_ge_atTop a).mono fun y hy ↦
      hanti self_mem_Ici hy hy))
  have hm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici a) hc hd
    (fun x hx ↦ hp x (interior_subset hx))
  refine ⟨hp, hm, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_gt x
  have hay : y ∈ Ici a := le_trans hx hy.le
  exact (hm hx hay hy).trans_le (ge_of_tendsto hlim ((eventually_ge_atTop y).mono fun z hz ↦
    hm.monotoneOn hay (le_trans hay hz) hz))

end TauCeti
