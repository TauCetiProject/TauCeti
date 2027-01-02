/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField

/-!
# The gauge curvature evaluated on vector fields

Let `A` be a smooth `𝔨`-valued one-form on a manifold, with curvature `F_A = dA + ½ [A ∧ A]`
(`TauCeti.gaugeCurvature`). If `V` and `W` are vector fields differentiable at `x` on which `A`
vanishes near `x`, the invariant formula for the exterior derivative gives
`A ([V, W] x) = -dA (V x, W x)`, and on `ker A` the curvature `F_A` is `dA`; so
`A ([V, W] x) = -F_A (V x, W x)`. This only uses that `A` vanishes on `V` and `W`, so it holds for
any bracket `β` defining the curvature.

## Main results

* `TauCeti.apply_mlieBracket_eq_neg_gaugeCurvature`: `A ([V, W]) = -F_A (V, W)` for vector fields
  in the kernel of a one-form `A` near a point.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5, Corollary 5.3 (the case of a connection form and horizontal vector fields, stated
  as `ω ([X, Y]) = -2 Ω (X, Y)`; the factor `2` comes from their convention
  `dω (X, Y) = ½ (X ω (Y) - Y ω (X) - ω ([X, Y]))`).
-/

public section

noncomputable section

open Bundle VectorField
open scoped Manifold Topology

namespace TauCeti

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨] (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨)

/-- **The value of a one-form on a bracket of fields in its kernel is minus the curvature.** If the
vector fields `V` and `W` are differentiable at `x` and the `𝔨`-valued one-form `A` vanishes on
them near `x`, then `A ([V, W] x) = -F_A (V x, W x)`, for the curvature `F_A` defined with any
bracket `β`. -/
theorem apply_mlieBracket_eq_neg_gaugeCurvature {A : SmoothForm I M 𝔨 1}
    {V W : Π y : M, TangentSpace I y} {x : M}
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x)
    (hW : MDifferentiableAt I I.tangent (fun y ↦ (W y : TangentBundle I M)) x)
    (hVA : ∀ᶠ y in 𝓝 x, A.val y ![V y] = 0) (hWA : ∀ᶠ y in 𝓝 x, A.val y ![W y] = 0) :
    A.val x ![mlieBracket I V W x] = -(gaugeCurvature β A).val x ![V x, W x] := by
  rw [gaugeCurvature_val_eq_mextDeriv_of_apply_eq_zero β A hVA.self_of_nhds]
  exact RoughForm.apply_mlieBracket_eq_neg_mextDeriv_of_eventually_eq_zero (A.mdifferentiableAt x)
    hV hW hVA hWA

end TauCeti
