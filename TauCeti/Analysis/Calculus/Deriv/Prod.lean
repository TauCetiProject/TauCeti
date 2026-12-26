/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Derivatives along the diagonal

The derivative along the diagonal of a differentiable function on a product of a set with
itself is the sum of its two partial derivatives.
-/

public section

open Filter Set

/-- For a function differentiable within `s ×ˢ s` at `(t, t)`, add the two slice derivatives
within `s` to obtain the derivative along the diagonal. -/
theorem DifferentiableWithinAt.hasDerivWithinAt_diag {𝕜 F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {A : 𝕜 × 𝕜 → F} {s : Set 𝕜} {t : 𝕜} {a b : F}
    (hA : DifferentiableWithinAt 𝕜 A (s ×ˢ s) (t, t)) (ht : t ∈ s)
    (ha : HasDerivWithinAt (fun r ↦ A (r, t)) a s t)
    (hb : HasDerivWithinAt (fun r ↦ A (t, r)) b s t) :
    HasDerivWithinAt (fun r ↦ A (r, r)) (a + b) s t := by
  by_cases hacc : AccPt t (𝓟 s)
  swap
  · exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (.of_not_accPt hacc)
  let L := fderivWithin 𝕜 A (s ×ˢ s) (t, t)
  have hL : HasFDerivWithinAt A L (s ×ˢ s) (t, t) := hA.hasFDerivWithinAt
  have hid := hasDerivWithinAt_id t s
  have hc := hasDerivWithinAt_const t s t
  have hleft := hL.comp_hasDerivWithinAt (f := fun r ↦ (r, t)) t (hid.prodMk hc)
    (fun _ hr ↦ ⟨hr, ht⟩)
  have hright := hL.comp_hasDerivWithinAt (f := fun r ↦ (t, r)) t (hc.prodMk hid)
    (fun _ hr ↦ ⟨ht, hr⟩)
  have hdiag := hL.comp_hasDerivWithinAt (f := fun r ↦ (r, r)) t (hid.prodMk hid)
    (fun _ hr ↦ ⟨hr, hr⟩)
  have hsum : L (1, 1) = L (1, 0) + L (0, 1) := by
    rw [← map_add]
    simp
  rwa [hsum, hacc.uniqueDiffWithinAt.eq_deriv s hleft ha,
    hacc.uniqueDiffWithinAt.eq_deriv s hright hb] at hdiag
