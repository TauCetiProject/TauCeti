/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! # Time diffeomorphisms of a real flow

A jointly differentiable flow acts on a manifold by diffeomorphisms of the same regularity.
The construction `Flow.toDiffeomorph` specializes Mathlib's `Diffeomorph.vadd` to the additive
action `Flow.toAddAction` of the flow.
-/

public section

open Function
open scoped Manifold ContDiff

namespace Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {g : Flow ℝ M}

/-- A time map of a jointly differentiable flow, with inverse given by the opposite time. -/
noncomputable def toDiffeomorph (hg : ContMDiff (𝓘(ℝ).prod I) I n (uncurry g.toFun)) (t : ℝ) :
    M ≃ₘ^n⟮I, I⟯ M := by
  letI := g.toAddAction
  letI : ContMDiffVAdd 𝓘(ℝ) I n ℝ M := ⟨hg⟩
  exact Diffeomorph.vadd 𝓘(ℝ) I n t

/-- The forward map of the time diffeomorphism is the specified time map. -/
@[simp]
theorem coe_toDiffeomorph (hg : ContMDiff (𝓘(ℝ).prod I) I n (uncurry g.toFun)) (t : ℝ) :
    ⇑(g.toDiffeomorph hg t) = g t := by
  funext x
  simp only [toDiffeomorph, Diffeomorph.vadd_apply]
  rfl

/-- The inverse of the time diffeomorphism evaluates the flow at the opposite time. -/
@[simp]
theorem coe_toDiffeomorph_symm (hg : ContMDiff (𝓘(ℝ).prod I) I n (uncurry g.toFun)) (t : ℝ) :
    ⇑(g.toDiffeomorph hg t).symm = g (-t) := by
  funext x
  simp only [toDiffeomorph, Diffeomorph.vadd_symm_apply]
  rfl

end Flow
