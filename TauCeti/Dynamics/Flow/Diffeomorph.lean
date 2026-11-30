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
action (`ContMDiffVAdd`); here only the regularity of each time map is assumed. For a flow that is
jointly `C^n` in time and space, this regularity is `Flow.contMDiff_apply_of_contMDiff_uncurry`.
-/

public section

open scoped Manifold ContDiff

namespace Flow

variable {𝕜 τ E H M : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace τ] [AddGroup τ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} {g : Flow τ M}

/-- If a flow is jointly `C^n` in time and space, each of its time maps is `C^n`. -/
theorem contMDiff_apply_of_contMDiff_uncurry {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G} [ChartedSpace G τ]
    (hg : ContMDiff (J.prod I) I n (Function.uncurry g)) (t : τ) : ContMDiff I I n (g t) :=
  hg.curry_right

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
@[simp]
theorem toDiffeomorph_symm (hg : ∀ t, ContMDiff I I n (g t)) (t : τ) :
    (g.toDiffeomorph hg t).symm = g.toDiffeomorph hg (-t) := by
  ext x
  simp [coe_toDiffeomorph_symm]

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

/-- Flowing for time `t`, then for time `s`, is the time-`(s + t)` diffeomorphism. -/
@[simp]
theorem toDiffeomorph_trans (hg : ∀ t, ContMDiff I I n (g t)) (s t : τ) :
    (g.toDiffeomorph hg t).trans (g.toDiffeomorph hg s) = g.toDiffeomorph hg (s + t) :=
  (toDiffeomorph_add hg s t).symm

end Flow
