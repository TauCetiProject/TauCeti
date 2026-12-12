/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Exterior derivatives of pullbacks by `C¹` maps

Let `Y : E → F` be a map and `A : E → F →L[ℝ] G` a one-form along `Y`. The pullback of `A` is the
one-form `y ↦ A y ∘ DY(y)` on `E`. When `Y` is `C²`, the symmetry of `D²Y` shows that the exterior
derivative of the pullback is the antisymmetric part of `(h, k) ↦ DA(h) (DY k)`. When `Y` is only
`C¹`, the pullback need not be differentiable. This file proves the following substitute: if the
pullback differs from a differentiable one-form `V` by an exact form, then the antisymmetric parts
of `DA(h) (DY k)` and of `DV(h) k` agree.

This is the form needed for the flow of a vector field which is only `C¹`.

## Main results

* `TauCeti.sub_eq_sub_of_hasFDerivAt_comp_sub`: the exterior derivatives agree.
-/

public section

open Filter Topology

namespace TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The exterior derivative of a pullback by a `C¹` map.** Let `Y` be differentiable near `x`
with derivative `Y'` continuous at `x`, and let `A` and `V` be differentiable at `x`. If
`A y ∘ Y' y - V y` is the derivative of a function `Q` at every `y` near `x`, then
`A'(h) (Y'(x) k) - A'(k) (Y'(x) h) = V'(h) k - V'(k) h`. -/
theorem sub_eq_sub_of_hasFDerivAt_comp_sub {Y : E → F} {Y' : E → E →L[ℝ] F}
    {A : E → F →L[ℝ] G} {A' : E →L[ℝ] F →L[ℝ] G} {V : E → E →L[ℝ] G} {V' : E →L[ℝ] E →L[ℝ] G}
    {Q : E → G} {x : E} (hQ : ∀ᶠ y in 𝓝 x, HasFDerivAt Q (A y ∘L Y' y - V y) y)
    (hY : ∀ᶠ y in 𝓝 x, HasFDerivAt Y (Y' y) y) (hY' : ContinuousAt Y' x)
    (hA : HasFDerivAt A A' x) (hV : HasFDerivAt V V' x) (h k : E) :
    A' h (Y' x k) - A' k (Y' x h) = V' h k - V' k h := by
  -- `Q - A x ∘ Y` has derivative `(A y - A x) ∘ Y' y - V y`. The first factor vanishes at `x`,
  -- so this derivative is itself differentiable at `x`, and the second derivative is symmetric.
  let c (y : E) : (F →L[ℝ] G) →L[ℝ] E →L[ℝ] G := (ContinuousLinearMap.compL ℝ E F G).flip (Y' y)
  have hc : ContinuousWithinAt c Set.univ x :=
    ((ContinuousLinearMap.compL ℝ E F G).flip.continuous.continuousAt.comp hY').continuousWithinAt
  have hcA := (HasFDerivWithinAt.clm_apply_of_eq_zero hc
    (hA.sub_const (A x)).hasFDerivWithinAt (sub_self _)).hasFDerivAt_of_univ
  have hsymm := second_derivative_symmetric_of_eventually (𝕜 := ℝ)
    (f := fun y ↦ Q y - A x (Y y)) (f' := fun y ↦ c y (A y - A x) - V y) ?_ (hcA.sub hV) h k
  · simp only [c, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply] at hsymm
    rw [sub_eq_sub_iff_add_eq_add] at hsymm ⊢
    rw [hsymm]
    abel
  · filter_upwards [hQ, hY] with y hQy hYy
    refine (hQy.sub ((A x).hasFDerivAt.comp y hYy)).congr_fderiv ?_
    ext v
    simp only [c, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply]
    abel

end TauCeti
