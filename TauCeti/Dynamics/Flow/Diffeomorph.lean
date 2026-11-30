/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.Diffeomorph

/-! # Time diffeomorphisms of a flow

A flow whose time maps are all `C^n` acts on a manifold by `C^n` diffeomorphisms: the time-`t`
map `Flow.toDiffeomorph` upgrades Mathlib's homeomorphism `Flow.toHomeomorph` and has inverse the
time-`(-t)` map. Mathlib's `Diffeomorph.vadd` builds the same maps for a jointly `C^n` additive
action (`ContMDiffVAdd`); here only the regularity of each time map is assumed. For a real flow
that is jointly `C^n`, this regularity follows from `ContMDiff.curry_right`.
-/

public section

open scoped Manifold ContDiff

namespace Flow

variable {τ E H M : Type*} [TopologicalSpace τ] [AddGroup τ] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {n : ℕ∞ω} {g : Flow τ M}

/-- A time map of a flow whose time maps are `C^n`, with inverse given by the opposite time. -/
noncomputable def toDiffeomorph (hg : ∀ t, ContMDiff I I n (g t)) (t : τ) :
    M ≃ₘ^n⟮I, I⟯ M where
  toEquiv := (g.toHomeomorph t).toEquiv
  contMDiff_toFun := hg t
  contMDiff_invFun := hg (-t)

/-- The forward map of the time diffeomorphism is the specified time map. -/
@[simp]
theorem coe_toDiffeomorph (hg : ∀ t, ContMDiff I I n (g t)) (t : τ) :
    ⇑(g.toDiffeomorph hg t) = g t :=
  funext (g.toHomeomorph_apply t)

/-- The inverse of the time diffeomorphism evaluates the flow at the opposite time. -/
@[simp]
theorem coe_toDiffeomorph_symm (hg : ∀ t, ContMDiff I I n (g t)) (t : τ) :
    ⇑(g.toDiffeomorph hg t).symm = g (-t) :=
  funext (g.toHomeomorph_symm_apply t)

/-- The underlying homeomorphism of the time diffeomorphism is the flow's time homeomorphism. -/
@[simp]
theorem toDiffeomorph_toHomeomorph (hg : ∀ t, ContMDiff I I n (g t)) (t : τ) :
    (g.toDiffeomorph hg t).toHomeomorph = g.toHomeomorph t := by
  ext x
  simp

/-- The inverse of the time-`t` diffeomorphism is the time-`(-t)` diffeomorphism. -/
theorem toDiffeomorph_symm (hg : ∀ t, ContMDiff I I n (g t)) (t : τ) :
    (g.toDiffeomorph hg t).symm = g.toDiffeomorph hg (-t) := by
  ext x
  simp

/-- The time-zero diffeomorphism is the identity. -/
@[simp]
theorem toDiffeomorph_zero (hg : ∀ t, ContMDiff I I n (g t)) :
    g.toDiffeomorph hg 0 = Diffeomorph.refl I M n := by
  ext x
  simp

/-- The time-`(s + t)` diffeomorphism flows for time `t`, then for time `s`. -/
theorem toDiffeomorph_add (hg : ∀ t, ContMDiff I I n (g t)) (s t : τ) :
    g.toDiffeomorph hg (s + t) = (g.toDiffeomorph hg t).trans (g.toDiffeomorph hg s) := by
  ext x
  simp [map_add]

end Flow
