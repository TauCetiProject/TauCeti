/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.Topology.Order.Interval.Basic

/-!
# Positive shear from a far-field velocity

For the Falkner–Skan equation at zero pressure gradient, take velocity `v = f′`, shear
`w = f′′`, and coefficient `g = -f`. The wall velocity is zero and the far-field velocity
is one. The linear equation for the shear rules out reversed flow, including zero wall
shear. The same argument applies in the Blasius normalization with `g = -f / 2`.
-/

public section

open Set Filter Topology

namespace ContinuousOn

/-- If `v′ = w` and `w′ = g w` on a closed ray with `g` continuous there,
and the limiting value of `v` exceeds its initial value, then `w` is positive even at the endpoint,
and `v` increases strictly without reaching its limit. -/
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
    refine hlt.not_ge (TauCeti.le_of_tendsto_atTop_of_hasDerivAt_nonpos hc
      (fun y hy ↦ (hv y hy.le).hasDerivAt (Ici_mem_nhds hy)) hlim ?_)
    intro y hy
    rw [TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg hw hx
      hy.le, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn
  have hm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici a) hc hd
    (fun x hx ↦ hp x (interior_subset hx))
  refine ⟨hp, hm, fun x hx ↦ ?_⟩
  have h := mem_image_of_mem v hx
  rw [hc.image_Ici_of_strictMonoOn_of_tendsto hm hlim] at h
  exact h.2

end ContinuousOn
