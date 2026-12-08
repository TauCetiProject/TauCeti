/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import TauCeti.Topology.Order.LocalExtr

/-!
# Boundaries of regular scalar superlevel sets

On a real topological vector space, a real-valued function whose Fréchet derivative does not vanish
on a level `{x | u x = t}` has no local maxima there. Consequently, when `{x | t ≤ u x}` is closed,
the closure of the strict superlevel set `{x | t < u x}` is `{x | t ≤ u x}`, and when in addition
`{x | t < u x}` is open, its frontier is the level set `{x | u x = t}`. This identifies the
boundary of domains selected by regular values without requiring a norm, global continuity, or a
choice of normal vector field.
-/

public section

namespace TauCeti

open Filter Set
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {u : E → ℝ} {t : ℝ}

/-- The closure of a strict superlevel set is the non-strict superlevel set if `{x | t ≤ u x}` is
closed and the derivative is nonzero everywhere on the level `{x | u x = t}`. -/
theorem closure_setOf_lt_eq_of_fderiv_ne_zero (hclosed : IsClosed {x | t ≤ u x})
    (hreg : ∀ x, u x = t → fderiv ℝ u x ≠ 0) :
    closure {x | t < u x} = {x | t ≤ u x} := by
  refine closure_setOf_lt_eq_iff.2 ⟨hclosed, fun x hx hmax ↦ hreg x hx ?_⟩
  by_cases hd : DifferentiableAt ℝ u x
  · ext v
    have hle : ∀ w : E, fderiv ℝ u x w ≤ 0 := fun w ↦ by
      have hsmul : Tendsto (fun r : ℝ ↦ r • w) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).smul_const w
      have hlim := hd.hasFDerivAt.hasFDerivWithinAt.lim (l := 𝓝[>] (0 : ℝ))
        (c := fun r : ℝ ↦ r⁻¹) (d := fun r : ℝ ↦ r • w) (v := w) hsmul
        (Eventually.of_forall fun _ ↦ mem_univ _)
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ by
          simp [smul_smul, inv_mul_cancel₀ hr.ne']))
      refine le_of_tendsto hlim ?_
      have htend : Tendsto (fun r : ℝ ↦ x + r • w) (𝓝[>] 0) (𝓝 x) := by
        simpa using tendsto_const_nhds.add hsmul
      filter_upwards [htend.eventually hmax, self_mem_nhdsWithin] with r hr hpos
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hpos.le) (sub_nonpos.2 hr)
    exact le_antisymm (hle v) (by simpa using hle (-v))
  · exact fderiv_zero_of_not_differentiableAt hd

/-- The frontier of a strict superlevel set is its level set if `{x | t < u x}` is open,
`{x | t ≤ u x}` is closed, and the derivative is nonzero everywhere on the level
`{x | u x = t}`. -/
theorem frontier_setOf_lt_eq_of_fderiv_ne_zero (hopen : IsOpen {x | t < u x})
    (hclosed : IsClosed {x | t ≤ u x}) (hreg : ∀ x, u x = t → fderiv ℝ u x ≠ 0) :
    frontier {x | t < u x} = {x | u x = t} :=
  frontier_setOf_lt_eq_iff.2
    ⟨hopen, closure_setOf_lt_eq_iff.1 (closure_setOf_lt_eq_of_fderiv_ne_zero hclosed hreg)⟩

end TauCeti
