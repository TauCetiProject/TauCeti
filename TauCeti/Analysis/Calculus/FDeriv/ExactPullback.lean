/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Derivatives and exterior derivatives of pullbacks of one-forms

The pullback of a one-form `a : F → F →L[𝕜] G` under a map `φ : E → F` is
`x ↦ (a (φ x)).comp (fderiv 𝕜 φ x)`. For a map `φ` which is differentiable with differentiable
derivative at a point, in particular for a `C²` map, this file computes its derivative there, over
any nontrivially normed field `𝕜`. If `φ` is `C^r` with `minSmoothness 𝕜 2 ≤ r`, that is, `C²` over `ℝ`
or `ℂ` and analytic over other fields, then `D²φ` is symmetric, and the antisymmetric part of the
derivative is the pullback of the antisymmetric part of `Da`: the exterior derivative commutes with
pullback.

There is a substitute for maps that are only `C¹`. Let `Y : E → F` be a map and `A : E → F →L[ℝ] G`
a one-form along `Y`. The pullback of `A` is the one-form `y ↦ A y ∘ DY(y)` on `E`. When `Y` is
`C²`, the symmetry of `D²Y` shows that the exterior derivative of the pullback is the antisymmetric
part of `(h, k) ↦ DA(h) (DY k)`. When `Y` is only `C¹`, the pullback need not be differentiable.
This file proves the following substitute: if the pullback differs from a differentiable one-form
`V` by an exact form, then the antisymmetric parts of `DA(h) (DY k)` and of `DV(h) k` agree.

This is the form needed for the flow of a vector field which is only `C¹`.

## Main results

* `HasFDerivAt.comp_clm_comp_fderiv`: the derivative of the pullback of a one-form by a map that
  is differentiable with differentiable derivative.
* `ContDiffAt.fderiv_comp_clm_comp_fderiv_sub_flip`: its antisymmetric part, for a map that is `C²`
  over `ℝ` or `ℂ`, and analytic over other fields.
* `TauCeti.sub_eq_sub_of_hasFDerivAt_comp_sub`: the exterior derivatives agree.
-/

public section

open Filter Topology

section Pullback

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {φ : E → F}
  {a : F → F →L[𝕜] G} {x : E}

/-- **The derivative of the pullback of a one-form.** If `a` has derivative `A` at `φ x`, and `φ`
and its derivative are differentiable at `x`, then the pullback `y ↦ a (φ y) ∘ Dφ y` has derivative
`v ↦ w ↦ A (Dφ v) (Dφ w) + a (φ x) (D²φ v w)` at `x`. -/
theorem HasFDerivAt.comp_clm_comp_fderiv {A : F →L[𝕜] F →L[𝕜] G} (ha : HasFDerivAt a A (φ x))
    (hφ : DifferentiableAt 𝕜 φ x) (hφ' : DifferentiableAt 𝕜 (fderiv 𝕜 φ) x) :
    HasFDerivAt (fun y ↦ (a (φ y)).comp (fderiv 𝕜 φ y))
      (A.bilinearComp (fderiv 𝕜 φ x) (fderiv 𝕜 φ x) +
        (ContinuousLinearMap.compL 𝕜 E F G (a (φ x))).comp (fderiv 𝕜 (fderiv 𝕜 φ) x)) x := by
  refine ((ha.comp x hφ.hasFDerivAt).clm_comp hφ'.hasFDerivAt).congr_fderiv ?_
  ext v w
  simp [add_comm]

/-- **The exterior derivative commutes with pullback.** Let `a` be differentiable at `φ x`, and let
`φ` be `C^r` at `x` with `minSmoothness 𝕜 2 ≤ r`, that is, `C²` over `ℝ` or `ℂ` and analytic over
other fields. Then the antisymmetric part of the derivative of the pullback `y ↦ a (φ y) ∘ Dφ y` at
`x` is the pullback of the antisymmetric part of the derivative of `a`. -/
theorem ContDiffAt.fderiv_comp_clm_comp_fderiv_sub_flip {r : WithTop ℕ∞}
    (ha : DifferentiableAt 𝕜 a (φ x)) (hφ : ContDiffAt 𝕜 r φ x) (hr : minSmoothness 𝕜 2 ≤ r) :
    fderiv 𝕜 (fun y ↦ (a (φ y)).comp (fderiv 𝕜 φ y)) x -
        (fderiv 𝕜 (fun y ↦ (a (φ y)).comp (fderiv 𝕜 φ y)) x).flip =
      (fderiv 𝕜 a (φ x) - (fderiv 𝕜 a (φ x)).flip).bilinearComp (fderiv 𝕜 φ x) (fderiv 𝕜 φ x) := by
  have h2 : ContDiffAt 𝕜 2 φ x := hφ.of_le (le_minSmoothness.trans hr)
  rw [(ha.hasFDerivAt.comp_clm_comp_fderiv (h2.differentiableAt two_ne_zero)
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)).fderiv]
  ext v w
  simp [hφ.isSymmSndFDerivAt hr v w]

end Pullback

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
