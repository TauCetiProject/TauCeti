/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Diffeomorphism.Group

/-! # Time diffeomorphisms of a flow

A flow whose time maps are all `C^n` acts on a manifold by `C^n` diffeomorphisms: the time-`t`
map `Flow.toDiffeomorph` upgrades Mathlib's homeomorphism `Flow.toHomeomorph` and has inverse the
time-`(-t)` map. Mathlib's `Diffeomorph.vadd` builds the same maps for a jointly `C^n` additive
action (`ContMDiffVAdd`); here only the regularity of each time map is assumed. For a flow that is
jointly `C^n` in time and space, this regularity is Mathlib's `ContMDiff.curry_right`.
`Flow.toDiffeomorphHom` packages the time diffeomorphisms as a homomorphism from the additive group
of times to the group of `C^n` self-diffeomorphisms.
-/

public section

open scoped Manifold ContDiff

namespace Flow

variable {𝕜 τ E H M : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace τ] [AddGroup τ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} {g : Flow τ M}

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
theorem toDiffeomorph_zero (hg : ∀ t, ContMDiff I I n (g t)) : g.toDiffeomorph hg 0 = 1 := by
  ext x
  simp

/-- The time-`(s + t)` diffeomorphism is the time-`s` diffeomorphism after the time-`t` one. -/
theorem toDiffeomorph_add (hg : ∀ t, ContMDiff I I n (g t)) (s t : τ) :
    g.toDiffeomorph hg (s + t) = g.toDiffeomorph hg s * g.toDiffeomorph hg t := by
  ext x
  simp [map_add]

/-- Flowing for time `t`, then for time `s`, is the time-`(s + t)` diffeomorphism. -/
@[simp]
theorem toDiffeomorph_trans (hg : ∀ t, ContMDiff I I n (g t)) (s t : τ) :
    (g.toDiffeomorph hg t).trans (g.toDiffeomorph hg s) = g.toDiffeomorph hg (s + t) := by
  ext x
  simp [map_add]

/-- The time diffeomorphisms of a flow whose time maps are `C^n`, as a homomorphism from the
additive group of times to the group of `C^n` self-diffeomorphisms, written additively as for
`AddAction.toPermHom`: time `s + t` acts as time `s` after time `t`. -/
noncomputable def toDiffeomorphHom (hg : ∀ t, ContMDiff I I n (g t)) :
    τ →+ Additive (M ≃ₘ^n⟮I, I⟯ M) where
  toFun t := Additive.ofMul (g.toDiffeomorph hg t)
  map_zero' := congrArg Additive.ofMul (toDiffeomorph_zero hg)
  map_add' s t := congrArg Additive.ofMul (toDiffeomorph_add hg s t)

/-- The image of a time under `Flow.toDiffeomorphHom` is the time diffeomorphism. -/
@[simp]
theorem toMul_toDiffeomorphHom (hg : ∀ t, ContMDiff I I n (g t)) (t : τ) :
    (g.toDiffeomorphHom hg t).toMul = g.toDiffeomorph hg t :=
  (rfl)

section Semiconj

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
  [TopologicalSpace N] [ChartedSpace G N] {J : ModelWithCorners 𝕜 F G}

/-- A flow `C^n` conjugate to a jointly `C^n` flow is jointly `C^n`: `ψ^t y = h (g^t (h⁻¹ y))`. -/
theorem contMDiff_uncurry_of_semiconj {g : Flow 𝕜 M} {ψ : Flow 𝕜 N} (h : M ≃ₘ^n⟮I, J⟯ N)
    (hc : ∀ t, Function.Semiconj h (g t) (ψ t))
    (hg : ContMDiff (𝓘(𝕜).prod I) I n (Function.uncurry g.toFun)) :
    ContMDiff (𝓘(𝕜).prod J) J n (Function.uncurry ψ.toFun) := by
  have heq : Function.uncurry ψ.toFun =
      fun p : 𝕜 × N ↦ h (Function.uncurry g.toFun (p.1, h.symm p.2)) := by
    funext ⟨t, y⟩
    simp only [Function.uncurry_apply_pair]
    rw [hc t (h.symm y), h.apply_symm_apply]
  rw [heq]
  exact h.contMDiff.comp (hg.comp (contMDiff_fst.prodMk (h.symm.contMDiff.comp contMDiff_snd)))

end Semiconj

end Flow
