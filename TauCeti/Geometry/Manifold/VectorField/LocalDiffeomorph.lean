/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Vector fields related by a local diffeomorphism

Let `p : N → M` be a `C^m` local diffeomorphism. Vector fields `V` on `N` and `V'` on `M` are
`p`-related when `dp_z (V z) = V' (p z)` for every `z`. Near `p z`, the field `V'` is then the image
of `V` under the tangent map of `p`, read through a local inverse `σ` of `p`:
`V' y = dp_{σ y} (V (σ y))`. So `V'` is `C^n` at `p z` when `V` is `C^n` and `n + 1 ≤ m`
(`IsLocalDiffeomorph.contMDiffAt_of_related`), and `V'` is `C^n` when moreover `p` is onto
(`IsLocalDiffeomorph.contMDiff_of_related`). This is how a vector field defined on a quotient,
such as the negative gradient of a function for a metric which descends along a covering map, is
seen to be smooth from a smooth field upstairs.

## Main results

* `IsLocalDiffeomorph.contMDiffAt_of_related`: a vector field `p`-related to a `C^n` field is `C^n`
  at every point of the image of `p`.
* `IsLocalDiffeomorph.contMDiff_of_related`: a vector field `p`-related to a `C^n` field along a
  surjective local diffeomorphism is `C^n`.
-/

public section

open Function Filter Bundle
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {m n : ℕ∞ω} {p : N → M} {V : Π z : N, TangentSpace J z} {V' : Π y : M, TangentSpace I y}

/-- **Related vector fields are smooth.** Let `p` be a `C^m` local diffeomorphism and `V'` a vector
field `p`-related to a `C^n` vector field `V`, `dp_z (V z) = V' (p z)`, with `n + 1 ≤ m`. Then `V'`
is `C^n` at every point `p z`: near `p z` it is the tangent map of `p` applied to `V ∘ σ`, for a
local inverse `σ` of `p`. -/
theorem IsLocalDiffeomorph.contMDiffAt_of_related (hp : IsLocalDiffeomorph J I m p)
    (hmn : n + 1 ≤ m) (hV : ContMDiff J J.tangent n fun z ↦ (⟨z, V z⟩ : TangentBundle J N))
    (hVV' : ∀ z, mfderiv J I p z (V z) = V' (p z)) (z : N) :
    ContMDiffAt I I.tangent n (fun y ↦ (⟨y, V' y⟩ : TangentBundle I M)) (p z) := by
  set σ := (hp z).localInverse
  have hσz : σ (p z) = z := (hp z).localInverse_left_inv (hp z).localInverse_mem_target
  -- Near `p z` the section `V'` is the tangent map of `p` applied to `V ∘ σ`.
  have heq : (fun y ↦ (⟨y, V' y⟩ : TangentBundle I M)) =ᶠ[𝓝 (p z)]
      tangentMap J I p ∘ (fun z' ↦ (⟨z', V z'⟩ : TangentBundle J N)) ∘ σ := by
    filter_upwards [σ.open_source.mem_nhds (hp z).localInverse_mem_source] with y hy
    simp only [comp_apply, tangentMap, hVV']
    exact (congrArg (fun y ↦ (⟨y, V' y⟩ : TangentBundle I M))
      ((hp z).localInverse_right_inv hy)).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  refine ((ContMDiff.contMDiff_tangentMap hp.contMDiff hmn) _).comp _
    (ContMDiffAt.comp _ ?_ (((hp z).contMDiffAt_localInverse).of_le
      (le_trans (le_add_of_nonneg_right zero_le_one) hmn)))
  rw [hσz]
  exact hV z

/-- **Related vector fields along a surjective local diffeomorphism are smooth.** If `p` is a
surjective `C^m` local diffeomorphism and `V'` is `p`-related to a `C^n` vector field `V`, with
`n + 1 ≤ m`, then `V'` is `C^n`. -/
theorem IsLocalDiffeomorph.contMDiff_of_related (hp : IsLocalDiffeomorph J I m p)
    (hsurj : Surjective p) (hmn : n + 1 ≤ m)
    (hV : ContMDiff J J.tangent n fun z ↦ (⟨z, V z⟩ : TangentBundle J N))
    (hVV' : ∀ z, mfderiv J I p z (V z) = V' (p z)) :
    ContMDiff I I.tangent n fun y ↦ (⟨y, V' y⟩ : TangentBundle I M) := fun y ↦ by
  obtain ⟨z, rfl⟩ := hsurj y
  exact hp.contMDiffAt_of_related hmn hV hVV' z
