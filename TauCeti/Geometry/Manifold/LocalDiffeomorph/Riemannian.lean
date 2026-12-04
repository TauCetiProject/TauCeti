/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Differential bounds for open partial homeomorphisms

At corresponding points where an open partial homeomorphism and its inverse are
differentiable, a lower bound on the forward differential is equivalent to an upper
bound on the inverse differential in the tangent-space norms.
-/

public section

open Bundle Manifold
open scoped Manifold NNReal

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- The inverse differential at `e x` has norm bound `C` if and only if
`‖v‖ ≤ C * ‖mfderiv I J e x v‖` for every tangent vector `v` at a source point `x`
where both maps are differentiable at the corresponding points. -/
theorem norm_mfderiv_symm_le_iff (e : OpenPartialHomeomorph M N) {x : M}
    (hx : x ∈ e.source) (he : MDifferentiableAt I J e x)
    (hes : MDifferentiableAt J I e.symm (e x)) {C : ℝ≥0} :
    (∀ v : TangentSpace J (e x), ‖mfderiv J I e.symm (e x) v‖ ≤ C * ‖v‖) ↔
      ∀ v : TangentSpace I x, ‖v‖ ≤ C * ‖mfderiv I J e x v‖ := by
  have hleft := e.left_inv hx
  constructor
  · intro h v
    have hv := h (mfderiv I J e x v)
    rwa [TauCeti.norm_tangentSpace_congr (I := I) hleft
      (e.mfderiv_symm_apply_mfderiv_apply hx he hes v)] at hv
  · intro h v
    have he' : MDifferentiableAt I J e (e.symm (e x)) := hleft.symm ▸ he
    let w : TangentSpace I x := mfderiv J I e.symm (e x) v
    have hright := e.mfderiv_apply_mfderiv_symm_apply (e.map_source hx) he' hes v
    -- Substituting the base point changes the tangent fiber. Compare the underlying
    -- model vectors first, then take both norms at the same base point.
    have hderiv : (mfderiv I J e x w : F) = v :=
      (congrArg (fun z : M ↦ (mfderiv I J e z w : F)) hleft.symm).trans hright
    calc
      ‖mfderiv J I e.symm (e x) v‖ = ‖w‖ :=
        TauCeti.norm_tangentSpace_congr (I := I) hleft rfl
      _ ≤ C * ‖mfderiv I J e x w‖ := h w
      _ = C * ‖v‖ := by
        rw [TauCeti.norm_tangentSpace_congr (I := J) (w := mfderiv I J e x w) (v := v) rfl hderiv]

end OpenPartialHomeomorph
