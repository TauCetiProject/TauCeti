/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The derivative of the time maps of a flow on a manifold

The time maps of a flow that is jointly differentiable in time and space are differentiable
(`Flow.mdifferentiable_toFun`).

The group law `ϕ^(s+t) = ϕ^s ∘ ϕ^t` of a flow on a manifold differentiates to the chain rule
`Dϕ^(s+t)(x) = Dϕ^s(ϕ^t x) ∘ Dϕ^t(x)` (`Flow.mfderiv_add`, and `Flow.tangentMap_add` on the tangent
bundle). So `Dϕ^(-t)(ϕ^t x)` is a left inverse of `Dϕ^t(x)` (`Flow.mfderiv_neg_comp`). These
statements only assume that the two time maps are differentiable at the points concerned.
Likewise `d(f ∘ ϕ^(s+t)) = d(f ∘ ϕ^s) ∘ Dϕ^t` for a vector-valued function `f`
(`Flow.mvfderiv_comp_add`).

For flows on a normed space the same statements for `fderiv` are `Flow.fderiv_add` and
`Flow.fderiv_neg_comp`.
-/

public section

open Bundle Function
open scoped Manifold

namespace Flow

variable {𝕜 τ E H M : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace τ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]

section AddMonoid

variable [AddMonoid τ] {ϕ : Flow τ M} {s t : τ}

/-- The time maps of a jointly differentiable flow are differentiable. -/
theorem mdifferentiable_toFun {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G} [ChartedSpace G τ]
    (hϕ : MDifferentiable (J.prod I) I (uncurry ϕ.toFun)) (t : τ) :
    MDifferentiable I I (ϕ t) :=
  hϕ.comp (mdifferentiable_const.prodMk mdifferentiable_id)

/-- **The chain rule for the group law of a flow on a manifold**:
`Dϕ^(s+t)(x) = Dϕ^s(ϕ^t x) ∘ Dϕ^t(x)`. -/
theorem mfderiv_add {x : M} (hs : MDifferentiableAt I I (ϕ s) (ϕ t x))
    (ht : MDifferentiableAt I I (ϕ t) x) :
    mfderiv I I (ϕ (s + t)) x = (mfderiv I I (ϕ s) (ϕ t x)).comp (mfderiv I I (ϕ t) x) := by
  have h : ϕ (s + t) = ϕ s ∘ ϕ t := funext (ϕ.map_add s t)
  rw [h]
  exact mfderiv_comp x hs ht

/-- The chain rule for the group law of a flow, on the tangent bundle: the tangent map of
`ϕ^(s+t)` is that of `ϕ^s` after that of `ϕ^t`. -/
theorem tangentMap_add {v : TangentBundle I M}
    (hs : MDifferentiableAt I I (ϕ s) (ϕ t v.proj)) (ht : MDifferentiableAt I I (ϕ t) v.proj) :
    tangentMap I I (ϕ (s + t)) v = tangentMap I I (ϕ s) (tangentMap I I (ϕ t) v) := by
  have h : ϕ (s + t) = ϕ s ∘ ϕ t := funext (ϕ.map_add s t)
  rw [h]
  exact tangentMap_comp_at v hs ht

/-- The chain rule for the group law of a flow, for a function `f` along the flow:
`d(f ∘ ϕ^(s+t))(x) = d(f ∘ ϕ^s)(ϕ^t x) ∘ Dϕ^t(x)`. -/
theorem mvfderiv_comp_add {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F}
    {x : M} (hf : MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ f (ϕ s y)) (ϕ t x))
    (ht : MDifferentiableAt I I (ϕ t) x) :
    mvfderiv I (fun y ↦ f (ϕ (s + t) y)) x =
      (mvfderiv I (fun y ↦ f (ϕ s y)) (ϕ t x)).comp (mfderiv I I (ϕ t) x) := by
  simp only [ϕ.map_add]
  exact mvfderiv_comp x hf ht

/-- The chain rule for the group law of a flow, for a function `f` along the flow, at a tangent
vector: `d(f ∘ ϕ^(s+t))(v) = d(f ∘ ϕ^s)(Dϕ^t v)`. -/
theorem mvfderiv_comp_add_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F}
    {x : M} (hf : MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ f (ϕ s y)) (ϕ t x))
    (ht : MDifferentiableAt I I (ϕ t) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ f (ϕ (s + t) y)) x v =
      mvfderiv I (fun y ↦ f (ϕ s y)) (ϕ t x) (mfderiv I I (ϕ t) x v) := by
  rw [mvfderiv_comp_add hf ht, ContinuousLinearMap.comp_apply]

end AddMonoid

variable [AddGroup τ] {ϕ : Flow τ M} {t : τ} {x : M}

/-- The derivative of the time-`(-t)` map at `ϕ t x` is a left inverse of `Dϕ^t(x)`. -/
@[simp]
theorem mfderiv_neg_comp (hs : MDifferentiableAt I I (ϕ (-t)) (ϕ t x))
    (ht : MDifferentiableAt I I (ϕ t) x) :
    (mfderiv I I (ϕ (-t)) (ϕ t x)).comp (mfderiv I I (ϕ t) x) =
      ContinuousLinearMap.id 𝕜 (TangentSpace I x) := by
  have h : ϕ 0 = id := funext ϕ.map_zero_apply
  rw [← mfderiv_add hs ht, neg_add_cancel, h]
  exact mfderiv_id

end Flow
