/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Vector fields related by a local diffeomorphism

Let `p : N → M` be a `C^m` map. Vector fields `V` on `N` and `V'` on `M` are `p`-related when
`dp_z (V z) = V' (p z)` for every `z`. If `p` is a local diffeomorphism at `z`, then near `p z` the
field `V'` is the image of `V` under the tangent map of `p`, read through a local inverse `σ` of
`p`: `V' y = dp_{σ y} (V (σ y))`. So `V'` is `C^n` at `p z` when `V` is `C^n` at `z`, the
fields are `p`-related near `z` and `n + 1 ≤ m` (`IsLocalDiffeomorphAt.contMDiffAt_of_related`),
and `V'` is `C^n` when `V` is `C^n` and `p` is a surjective local diffeomorphism
(`IsLocalDiffeomorph.contMDiff_of_related`). This is
how a vector field defined on a quotient, such as the negative gradient of a function for a metric
which descends along a covering map, is seen to be smooth from a smooth field upstairs.

Conversely, the pullback `mpullback J I p V'` of a vector field `V'` on `M` is `p`-related to `V'`
where `p` is a local diffeomorphism (`IsLocalDiffeomorphAt.mfderiv_mpullback_apply`), so it has the
same zeros (`IsLocalDiffeomorphAt.mpullback_vectorField_apply_eq_zero_iff`), and it is `C^n` when
`V'` is (`IsLocalDiffeomorph.contMDiff_mpullback_vectorField`). More generally, of two fields which
are `p`-related near `z`, one is `C^n` at `z` exactly when the other is `C^n` at `p z`
(`IsLocalDiffeomorphAt.contMDiffAt_iff_of_related`). No model space needs to be complete.

## Main results

* `IsLocalDiffeomorphAt.contMDiffAt_of_related`: a vector field `p`-related to a field which is
  `C^n` at `z` is `C^n` at `p z`.
* `IsLocalDiffeomorphAt.contMDiffAt_iff_of_related`: of two `p`-related fields, one is `C^n` at `z`
  exactly when the other is `C^n` at `p z`.
* `IsLocalDiffeomorph.contMDiff_of_related`: a vector field `p`-related to a `C^n` field along a
  surjective local diffeomorphism is `C^n`.
* `IsLocalDiffeomorphAt.mfderiv_mpullback_apply`: the pullback of a vector field along a local
  diffeomorphism is related to it.
* `IsLocalDiffeomorphAt.mpullback_vectorField_apply_eq_zero_iff`: the pullback vanishes exactly
  where the field vanishes.
* `IsLocalDiffeomorph.contMDiff_mpullback_vectorField`: the pullback of a `C^n` vector field along a
  local diffeomorphism is `C^n`.
* `IsLocalDiffeomorph.continuous_mpullback`: the pullback of a continuous vector field along a `C¹`
  local diffeomorphism is continuous.
-/

public section

open Function Filter Bundle VectorField
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {m n : ℕ∞ω} {p : N → M} {V : Π z : N, TangentSpace J z} {V' : Π y : M, TangentSpace I y}

/-- **Related vector fields are smooth.** Let `p` be a `C^m` local diffeomorphism at `z` and `V'` a
vector field `p`-related near `z` to a vector field `V` which is `C^n` at `z`,
`dp_w (V w) = V' (p w)` for `w` near `z`, with `n + 1 ≤ m`. Then `V'` is `C^n` at `p z`: near
`p z` it is the tangent map of `p` applied to `V ∘ σ`, for a local inverse `σ` of `p`. -/
theorem IsLocalDiffeomorphAt.contMDiffAt_of_related {z : N} (hp : IsLocalDiffeomorphAt J I m p z)
    (hmn : n + 1 ≤ m) (hV : ContMDiffAt J J.tangent n (fun z ↦ (⟨z, V z⟩ : TangentBundle J N)) z)
    (hVV' : ∀ᶠ w in 𝓝 z, mfderiv J I p w (V w) = V' (p w)) :
    ContMDiffAt I I.tangent n (fun y ↦ (⟨y, V' y⟩ : TangentBundle I M)) (p z) := by
  set σ := hp.localInverse
  have hσz : σ (p z) = z := hp.localInverse_left_inv hp.localInverse_mem_target
  have hσ : Tendsto σ (𝓝 (p z)) (𝓝 z) := by
    have := hp.contMDiffAt_localInverse.continuousAt
    rwa [ContinuousAt, hσz] at this
  -- Near `p z` the section `V'` is the tangent map of `p` applied to `V ∘ σ`.
  have heq : (fun y ↦ (⟨y, V' y⟩ : TangentBundle I M)) =ᶠ[𝓝 (p z)]
      tangentMap J I p ∘ (fun z' ↦ (⟨z', V z'⟩ : TangentBundle J N)) ∘ σ := by
    filter_upwards [σ.open_source.mem_nhds hp.localInverse_mem_source, hσ.eventually hVV']
      with y hy hy'
    simp only [comp_apply, tangentMap, hy']
    exact (congrArg (fun y ↦ (⟨y, V' y⟩ : TangentBundle I M))
      (hp.localInverse_right_inv hy)).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  have hpσ : ContMDiffAt J I m p (σ (p z)) := by rw [hσz]; exact hp.contMDiffAt
  refine (hpσ.contMDiffAt_tangentMap hmn).comp _ (ContMDiffAt.comp _ ?_
    (hp.contMDiffAt_localInverse.of_le (le_trans (le_add_of_nonneg_right zero_le_one) hmn)))
  rw [hσz]
  exact hV

/-- **Regularity of related vector fields.** Let `p` be a `C^m` local diffeomorphism at `z` and let
the vector fields `V` and `V'` be `p`-related near `z`, `dp_w (V w) = V' (p w)`. For `n + 1 ≤ m`,
`V'` is `C^n` at `p z` exactly when `V` is `C^n` at `z`. -/
theorem IsLocalDiffeomorphAt.contMDiffAt_iff_of_related {z : N}
    (hp : IsLocalDiffeomorphAt J I m p z) (hmn : n + 1 ≤ m)
    (hVV' : ∀ᶠ w in 𝓝 z, mfderiv J I p w (V w) = V' (p w)) :
    ContMDiffAt I I.tangent n (fun y ↦ (⟨y, V' y⟩ : TangentBundle I M)) (p z) ↔
      ContMDiffAt J J.tangent n (fun z ↦ (⟨z, V z⟩ : TangentBundle J N)) z := by
  refine ⟨fun hV' ↦ ?_, fun hV ↦ hp.contMDiffAt_of_related hmn hV hVV'⟩
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hmn
  set σ := hp.localInverse
  have hσz : σ (p z) = z := hp.localInverse_left_inv hp.localInverse_mem_target
  have hσ : Tendsto σ (𝓝 (p z)) (𝓝 z) := by
    have := hp.contMDiffAt_localInverse.continuousAt
    rwa [ContinuousAt, hσz] at this
  -- The local inverse `σ` relates `V'` to `V` near `p z`, since `dσ ∘ dp = id` near `z`.
  have h := hp.localInverse_isLocalDiffeomorphAt.contMDiffAt_of_related (V' := V) hmn hV' <| by
    filter_upwards [σ.open_source.mem_nhds hp.localInverse_mem_source, hσ.eventually hVV',
      hσ.eventually hp.eventually] with y hy hVy hpy
    have hpσ : p (σ y) = y := hp.localInverse_right_inv hy
    have hid : σ ∘ p =ᶠ[𝓝 (σ y)] id := eventuallyEq_of_mem
      (σ.open_target.mem_nhds (σ.map_source hy)) fun _ hw ↦ hp.localInverse_left_inv hw
    have hd := mfderiv_comp_apply (σ y) (I'' := J) (g := σ) (f := p)
      (by rw [hpσ]; exact σ.mdifferentiableAt hm hy) (hpy.mdifferentiableAt hm) (V (σ y))
    rw [hid.mfderiv_eq, mfderiv_id, hVy, hpσ] at hd
    exact hd.symm
  rwa [hσz] at h

/-- **Related vector fields along a surjective local diffeomorphism are smooth.** If `p` is a
surjective `C^m` local diffeomorphism and `V'` is `p`-related to a `C^n` vector field `V`, with
`n + 1 ≤ m`, then `V'` is `C^n`. -/
theorem IsLocalDiffeomorph.contMDiff_of_related (hp : IsLocalDiffeomorph J I m p)
    (hsurj : Surjective p) (hmn : n + 1 ≤ m)
    (hV : ContMDiff J J.tangent n fun z ↦ (⟨z, V z⟩ : TangentBundle J N))
    (hVV' : ∀ z, mfderiv J I p z (V z) = V' (p z)) :
    ContMDiff I I.tangent n fun y ↦ (⟨y, V' y⟩ : TangentBundle I M) := fun y ↦ by
  obtain ⟨z, rfl⟩ := hsurj y
  exact (hp z).contMDiffAt_of_related hmn (hV z) (.of_forall hVV')

omit [IsManifold I 1 M] [IsManifold J 1 N] in
/-- **The pullback of a vector field along a local diffeomorphism is related to it.** If `p` is a
local diffeomorphism at `z`, its derivative at `z` carries the pullback of `V'` at `z` to
`V' (p z)`. -/
theorem IsLocalDiffeomorphAt.mfderiv_mpullback_apply {z : N} (hp : IsLocalDiffeomorphAt J I m p z)
    (hm : m ≠ 0) (V' : Π y : M, TangentSpace I y) :
    mfderiv J I p z (mpullback J I p V' z) = V' (p z) :=
  (hp.isInvertible_mfderiv hm).self_apply_inverse _

omit [IsManifold I 1 M] [IsManifold J 1 N] in
/-- The pullback of a vector field along a local diffeomorphism at `z` vanishes at `z` exactly when
the field vanishes at the image of `z`. -/
theorem IsLocalDiffeomorphAt.mpullback_vectorField_apply_eq_zero_iff {z : N}
    (hp : IsLocalDiffeomorphAt J I m p z) (hm : m ≠ 0) (V' : Π y : M, TangentSpace I y) :
    mpullback J I p V' z = 0 ↔ V' (p z) = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← hp.mfderiv_mpullback_apply hm V', h, map_zero]
  · rw [mpullback_apply, h, map_zero]

/-- **The pullback of a `C^n` vector field is `C^n`.** The pullback of a `C^n` vector field along a
`C^m` local diffeomorphism is `C^n` for `n + 1 ≤ m`. The model spaces need not be complete. -/
theorem IsLocalDiffeomorph.contMDiff_mpullback_vectorField (hp : IsLocalDiffeomorph J I m p)
    (hmn : n + 1 ≤ m) (hV' : ContMDiff I I.tangent n fun y ↦ (⟨y, V' y⟩ : TangentBundle I M)) :
    ContMDiff J J.tangent n fun z ↦ (⟨z, mpullback J I p V' z⟩ : TangentBundle J N) := fun z ↦
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hmn
  ((hp z).contMDiffAt_iff_of_related hmn
    (.of_forall fun w ↦ (hp w).mfderiv_mpullback_apply hm V')).1 (hV' (p z))

/-- **The pullback of a continuous vector field is continuous.** The pullback of a continuous
vector field along a `C^m` local diffeomorphism, `1 ≤ m`, is continuous. -/
theorem IsLocalDiffeomorph.continuous_mpullback (hp : IsLocalDiffeomorph J I m p) (hm : 1 ≤ m)
    (hV' : Continuous fun y ↦ (⟨y, V' y⟩ : TangentBundle I M)) :
    Continuous fun z ↦ (⟨z, mpullback J I p V' z⟩ : TangentBundle J N) :=
  (hp.contMDiff_mpullback_vectorField (n := 0) (by simpa using hm)
    (contMDiff_zero_iff.2 hV')).continuous
