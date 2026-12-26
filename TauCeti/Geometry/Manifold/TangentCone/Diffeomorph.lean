/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Tangent cones under diffeomorphisms

The differential of a diffeomorphism `h : M → N` at `x` carries the span of the tangent cone of a
preimage `h⁻¹ t` at `x` onto the span of the tangent cone of `t` at `h x`
(`Diffeomorph.map_span_mtangentConeAt_preimage`). As the differential is a linear equivalence,
a set `s` meets `h⁻¹ t` transversally at `x` exactly when its image under the differential meets
the tangent space of `t` transversally at `h x`
(`Diffeomorph.map_span_mtangentConeAt_sup_eq_top_iff`). In particular `h⁻¹ s` and `h⁻¹ t` are
transverse at `x` exactly when `s` and `t` are transverse at `h x`
(`Diffeomorph.span_mtangentConeAt_preimage_sup_eq_top_iff`).
-/

public section

open Set
open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω}

namespace Diffeomorph

/-- **A diffeomorphism carries the tangent space of a preimage onto the tangent space.** The
differential of a diffeomorphism `h` at `x` maps the span of the tangent cone of `h⁻¹ t` at `x`
onto the span of the tangent cone of `t` at `h x`. -/
theorem map_span_mtangentConeAt_preimage (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (t : Set N) (x : M) :
    (Submodule.span 𝕜 (TauCeti.mtangentConeAt I (h ⁻¹' t) x)).map
        ((mfderiv I J h x).toLinearMap : E →ₗ[𝕜] F) =
      Submodule.span 𝕜 (TauCeti.mtangentConeAt J t (h x)) := by
  refine le_antisymm (((h.mdifferentiable hn x).hasMFDerivAt.hasMFDerivWithinAt
    |>.map_span_mtangentConeAt_le).trans
      (Submodule.span_mono (TauCeti.mtangentConeAt_mono (image_preimage_subset h t) _)))
    fun v hv ↦ ?_
  -- The differential of `h⁻¹` carries `v` into the tangent space of `h⁻¹ t`, and `dh` undoes it.
  have hbwd := (h.symm.mdifferentiable hn (h x)).hasMFDerivAt.hasMFDerivWithinAt
    |>.map_span_mtangentConeAt_le (s := t)
  rw [h.symm_image_eq_preimage, h.symm_apply_apply] at hbwd
  exact ⟨_, hbwd (Submodule.mem_map_of_mem hv), h.mfderiv_apply_mfderiv_symm_apply hn x v⟩

/-- **A diffeomorphism preserves transversality to a preimage.** For a diffeomorphism `h`, a set
`s` and the preimage `h⁻¹ t` have tangent spaces spanning the tangent space at `x` exactly when the
image of the tangent space of `s` under the differential of `h` and the tangent space of `t` span
the tangent space at `h x`. -/
theorem map_span_mtangentConeAt_sup_eq_top_iff (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (s : Set M)
    (t : Set N) (x : M) :
    ((Submodule.span 𝕜 (TauCeti.mtangentConeAt I s x)).map
        ((mfderiv I J h x).toLinearMap : E →ₗ[𝕜] F) : Submodule 𝕜 F) ⊔
        Submodule.span 𝕜 (TauCeti.mtangentConeAt J t (h x)) = ⊤ ↔
      Submodule.span 𝕜 (TauCeti.mtangentConeAt I s x) ⊔
        Submodule.span 𝕜 (TauCeti.mtangentConeAt I (h ⁻¹' t) x) = ⊤ := by
  -- The differential is a linear equivalence, so it maps a subspace onto everything exactly when
  -- the subspace is everything.
  let D : E →ₗ[𝕜] F := (mfderiv I J h x).toLinearMap
  have hD : Function.Bijective D := (h.isInvertible_mfderiv hn (x := x)).bijective
  have key : (Submodule.span 𝕜 (TauCeti.mtangentConeAt I s x) ⊔
      Submodule.span 𝕜 (TauCeti.mtangentConeAt I (h ⁻¹' t) x)).map D = ⊤ ↔
        Submodule.span 𝕜 (TauCeti.mtangentConeAt I s x) ⊔
          Submodule.span 𝕜 (TauCeti.mtangentConeAt I (h ⁻¹' t) x) = ⊤ := by
    rw [LinearMap.map_eq_top_iff (LinearMap.range_eq_top.2 hD.2), LinearMap.ker_eq_bot.2 hD.1,
      sup_bot_eq]
  rw [Submodule.map_sup] at key
  rwa [← h.map_span_mtangentConeAt_preimage hn]

/-- **Transversality is invariant under diffeomorphisms.** For a diffeomorphism `h`, the preimages
of `s` and `t` have tangent spaces spanning the tangent space at `x` exactly when the tangent spaces
of `s` and `t` span the tangent space at `h x`. -/
theorem span_mtangentConeAt_preimage_sup_eq_top_iff (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (s t : Set N) (x : M) :
    Submodule.span 𝕜 (TauCeti.mtangentConeAt I (h ⁻¹' s) x) ⊔
        Submodule.span 𝕜 (TauCeti.mtangentConeAt I (h ⁻¹' t) x) = ⊤ ↔
      Submodule.span 𝕜 (TauCeti.mtangentConeAt J s (h x)) ⊔
        Submodule.span 𝕜 (TauCeti.mtangentConeAt J t (h x)) = ⊤ :=
  (h.map_span_mtangentConeAt_sup_eq_top_iff hn (h ⁻¹' s) t x).symm.trans (iff_of_eq
    (congrArg (fun S : Submodule 𝕜 F ↦ S ⊔ Submodule.span 𝕜 (TauCeti.mtangentConeAt J t (h x)) = ⊤)
      (h.map_span_mtangentConeAt_preimage hn s x)))

end Diffeomorph

end
