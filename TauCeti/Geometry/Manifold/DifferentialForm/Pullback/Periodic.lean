/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import Mathlib.Algebra.Ring.Periodic
import TauCeti.Geometry.Manifold.MFDeriv.Translation

/-!
# Pullbacks of forms along periodic maps

Let `u : E' → M` be a map from a real normed space to a manifold which is periodic of period `c`,
and let `θ` be a form on `M`. The coefficients of the pullback `u^*θ` on fixed vectors of `E'` are
then periodic of period `c` (`Function.Periodic.mpullback_apply`); for a one-form `α` these are the
functions `w ↦ α(du_w(v))` (`Function.Periodic.apply_mfderiv`). For `u` periodic of period `i` on
`ℂ`, or of period `(0, 1)` on `ℝ × ℝ`, a map from the cylinder, they are the coefficients of a form
on the cylinder.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

variable {E H M E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousConstSMul ℝ F] {u : E' → M} {c : E'}

/-- The coefficients of the pullback `u^*θ` of a form `θ` along a map `u` of a normed space which is
periodic of period `c`, on fixed vectors `v i`, are periodic of period `c`. -/
theorem _root_.Function.Periodic.mpullback_apply {k : ℕ} (hper : Function.Periodic u c)
    (θ : RoughForm I M F k) (v : Fin k → E') :
    Function.Periodic (fun w ↦ TauCeti.mpullback 𝓘(ℝ, E') I u θ w v) c := fun w ↦ by
  refine (TauCeti.mpullback_apply u θ (w + c) v).trans
    (.trans ?_ (TauCeti.mpullback_apply u θ w v).symm)
  rw [← mfderiv_comp_add_right u w c, show (fun z ↦ u (z + c)) = u from funext hper, hper w]
  -- The two sides now differ only in implicit arguments of the coercion of the derivative to a
  -- function, which name its source as `TangentSpace 𝓘(ℝ, E') (w + c)` on the left and as
  -- `TangentSpace 𝓘(ℝ, E') w` on the right; both tangent spaces are `E'` by definition.
  rfl

omit [ContinuousAdd F] [ContinuousConstSMul ℝ F] in
/-- The coefficients `w ↦ α(du_w(v))` of the pullback `u^*α` of a one-form along a map `u` of a
normed space which is periodic of period `c` are periodic of period `c`. -/
theorem _root_.Function.Periodic.apply_mfderiv {α : RoughForm I M F 1}
    (hper : Function.Periodic u c) (v : E') :
    Function.Periodic (fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, E') I u w v]) c := fun w ↦ by
  dsimp only
  rw [← mfderiv_comp_add_right u w c, show (fun z ↦ u (z + c)) = u from funext hper, hper w]
  -- As in `Function.Periodic.mpullback_apply`, the two sides differ only in the tangent spaces
  -- `TangentSpace 𝓘(ℝ, E') (w + c)` and `TangentSpace 𝓘(ℝ, E') w` naming the source of the
  -- derivative, which are both `E'` by definition.
  rfl

end TauCeti
