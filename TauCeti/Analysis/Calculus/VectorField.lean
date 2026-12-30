/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.VectorField
public import TauCeti.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Pulling vector fields back along open partial homeomorphisms

Mathlib's pullback `VectorField.pullback 𝕜 f X x = (Df_x)⁻¹ (X (f x))` inverts the derivative of
`f`. For an open partial homeomorphism `e` that is differentiable at a point `p` of its source,
with inverse differentiable at `e p`, this inverse is the derivative of `e.symm` at `e p`
(`OpenPartialHomeomorph.inverse_fderiv`). Hence pulling back along `e` applies `De⁻¹`, and pulling
back along `e.symm` pushes forward by `De`.

## Main results

* `OpenPartialHomeomorph.vectorFieldPullback_apply`: the pullback of `X` along `e` is
  `De⁻¹_{e p} (X (e p))` at `p`.
* `OpenPartialHomeomorph.vectorFieldPullback_symm_apply`: the pullback of `X` along `e.symm` is
  the pushforward `De_p (X p)` at `e p`.
* `VectorField.pullback_eq_iff`: where the derivative is invertible, the pullback of `X` is the
  only vector that the derivative sends to `X`.
* `OpenPartialHomeomorph.contDiffOn_vectorFieldPullback`: the pullback of a `C^n` field along a
  chart that is differentiable and `C^n` on its source, with `C^(n+1)` inverse, is `C^n` on the
  source.
* `OpenPartialHomeomorph.hasDerivWithinAt_symm_vectorFieldPullback`,
  `OpenPartialHomeomorph.hasDerivWithinAt_comp_of_vectorFieldPullback`: a chart carries curves with
  velocity the pullback of `X` to curves with velocity `X`, and conversely.
* `VectorField.pullback_zero`, `VectorField.pullback_fun_zero`: the pullback of the zero vector
  field along any map is zero.
-/

public section

namespace VectorField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The pullback of the zero vector field along any map is zero. -/
@[simp]
theorem pullback_zero (f : E → F) : pullback 𝕜 f 0 = 0 := by
  ext x
  simp [pullback]

/-- The pullback of the zero vector field, written as a constant function, along any map is
zero. -/
@[simp]
theorem pullback_fun_zero (f : E → F) : pullback 𝕜 f (fun _ => 0) = 0 :=
  pullback_zero f

/-- Where the derivative of `f` is invertible, the pullback of `X` is the only vector which the
derivative sends to `X (f x)`. -/
theorem pullback_eq_iff {f : E → F} {X : F → F} {x : E} (h : (fderiv 𝕜 f x).IsInvertible)
    {v : E} : pullback 𝕜 f X x = v ↔ fderiv 𝕜 f x v = X (f x) := by
  obtain ⟨M, hM⟩ := h
  rw [pullback_eq_of_fderiv_eq hM, ← hM, ContinuousLinearEquiv.symm_apply_eq, eq_comm,
    ContinuousLinearEquiv.coe_coe]

end VectorField

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : OpenPartialHomeomorph E F)
  {p : E}

/-- Mathlib's pullback `VectorField.pullback` of a vector field `X` on `F` along `e` is, at a
point `p` of the source, `De⁻¹_{e p} (X (e p))`, with `De⁻¹` the derivative of `e.symm`. -/
theorem vectorFieldPullback_apply (X : F → F) (hp : p ∈ e.source)
    (he : DifferentiableAt 𝕜 e p) (hs : DifferentiableAt 𝕜 e.symm (e p)) :
    VectorField.pullback 𝕜 e X p = fderiv 𝕜 e.symm (e p) (X (e p)) := by
  rw [VectorField.pullback, e.inverse_fderiv hp he hs]

/-- **Pulling a vector field back along the inverse pushes it forward.** Mathlib's pullback
`VectorField.pullback` of a vector field `X` on `E` along `e.symm` is, at `e p`, the
pushforward `De_p (X p)`. -/
theorem vectorFieldPullback_symm_apply (X : E → E) (hp : p ∈ e.source)
    (he : DifferentiableAt 𝕜 e p) (hs : DifferentiableAt 𝕜 e.symm (e p)) :
    VectorField.pullback 𝕜 e.symm X (e p) = fderiv 𝕜 e p (X p) := by
  rw [e.symm.vectorFieldPullback_apply X (e.map_source hp) hs
    (by rwa [e.symm_symm, e.left_inv hp]), e.symm_symm, e.left_inv hp]

/-- **Regularity of the pullback.** The pullback of a vector field `X` which is `C^n` on the
target along a chart `e` which is differentiable and `C^n` on its source, with `C^(n+1)` inverse,
is `C^n` on the source. For `n ≥ 1` the differentiability of `e` follows from `he`. -/
theorem contDiffOn_vectorFieldPullback {n : WithTop ℕ∞} {X : F → F}
    (he : ContDiffOn 𝕜 n e e.source) (hd : DifferentiableOn 𝕜 e e.source)
    (hs : ContDiffOn 𝕜 (n + 1) e.symm e.target) (hX : ContDiffOn 𝕜 n X e.target) :
    ContDiffOn 𝕜 n (VectorField.pullback 𝕜 e X) e.source := by
  have hD : ContDiffOn 𝕜 n (fun x ↦ fderiv 𝕜 e.symm (e x)) e.source :=
    (hs.fderiv_of_isOpen e.open_target le_rfl).comp he fun _ hx ↦ e.map_source hx
  refine (hD.clm_apply (hX.comp he fun _ hx ↦ e.map_source hx)).congr fun x hx ↦ ?_
  exact e.vectorFieldPullback_apply X hx ((hd x hx).differentiableAt (e.open_source.mem_nhds hx))
    ((hs.differentiableOn (by simp) _ (e.map_source hx)).differentiableAt
      (e.open_target.mem_nhds (e.map_source hx)))

/-- **Curves with velocity `X` pull back to curves with velocity the pullback.** If a curve `z` in
the target of `e` has velocity `X (z τ)` at `τ` within `s`, then `t ↦ e.symm (z t)` has velocity
the pullback of `X` there. -/
theorem hasDerivWithinAt_symm_vectorFieldPullback {X : F → F} {z : 𝕜 → F} {τ : 𝕜} {s : Set 𝕜}
    (hz : HasDerivWithinAt z (X (z τ)) s τ) (hτ : z τ ∈ e.target)
    (he : DifferentiableAt 𝕜 e (e.symm (z τ))) (hs : DifferentiableAt 𝕜 e.symm (z τ)) :
    HasDerivWithinAt (fun t ↦ e.symm (z t)) (VectorField.pullback 𝕜 e X (e.symm (z τ))) s τ := by
  rw [e.vectorFieldPullback_apply X (e.map_target hτ) he (by rwa [e.right_inv hτ]),
    e.right_inv hτ]
  exact hs.hasFDerivAt.comp_hasDerivWithinAt τ hz

/-- **Curves with velocity the pullback push forward to curves with velocity `X`.** If a curve `γ`
has velocity the pullback of `X` at `τ` within `s`, with `γ τ` in the source of `e`, then
`t ↦ e (γ t)` has velocity `X (e (γ τ))` there. -/
theorem hasDerivWithinAt_comp_of_vectorFieldPullback {X : F → F} {γ : 𝕜 → E} {τ : 𝕜}
    {s : Set 𝕜} (hγ : HasDerivWithinAt γ (VectorField.pullback 𝕜 e X (γ τ)) s τ)
    (hτ : γ τ ∈ e.source) (he : DifferentiableAt 𝕜 e (γ τ))
    (hs : DifferentiableAt 𝕜 e.symm (e (γ τ))) :
    HasDerivWithinAt (fun t ↦ e (γ t)) (X (e (γ τ))) s τ := by
  rw [← VectorField.fderiv_pullback (𝕜 := 𝕜) e X (γ τ) (e.isInvertible_fderiv hτ he hs)]
  exact he.hasFDerivAt.comp_hasDerivWithinAt τ hγ

end OpenPartialHomeomorph
