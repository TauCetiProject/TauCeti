/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Map
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Cotangent maps of local diffeomorphisms

A local diffeomorphism `f : M → N` has invertible differentials, so it has a cotangent map

`T*M → T*N, (x, p) ↦ (f x, p ∘ (df_x)⁻¹)`

(`TauCeti.CotangentBundle.cotangentMap`), whose graph is the cotangent relation of `f` and which is
injective, or surjective, exactly when `f` is; see
`TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Map`. For a diffeomorphism it is the cotangent
lift `Diffeomorph.cotangent` (`Diffeomorph.coe_cotangent`).

For a local diffeomorphism the cotangent map is smooth (`IsLocalDiffeomorph.contMDiff_cotangentMap`)
and is itself a local diffeomorphism (`IsLocalDiffeomorph.isLocalDiffeomorph_cotangentMap`): near
the covectors over a point, it is inverted by pulling covectors back along `df` at the points of a
local inverse of `f`. The model spaces need not be complete here, since the inverse of `df_x` is the
differential of a local inverse of `f`.

So a covering map such as `ℝ → ℝ / 2πℤ` has a cotangent map which is a surjective local
diffeomorphism without a global inverse: the cotangent relation is locally, but not globally,
invertible. This example is worked out in
`TauCeti.Geometry.Manifold.Instances.AddCircle.Cotangent`. The cotangent map preserves the
Liouville and canonical symplectic forms; see `TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift`.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 2 (cotangent lifts).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapters 4 and 11 (local diffeomorphisms and pullbacks of covectors).
-/

public section

noncomputable section

open Bundle Function Set
open scoped ContDiff Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N}

open TauCeti TauCeti.CotangentBundle

/-- The cotangent lift of a diffeomorphism is its cotangent map. -/
theorem Diffeomorph.coe_cotangent [IsManifold I 2 M] [IsManifold J 2 N] (h : M ≃ₘ⟮I, J⟯ N) :
    ⇑h.cotangent = cotangentMap I J h :=
  funext fun z ↦ ((cotangentRel_iff_of_isInvertible_mfderiv (h.isInvertible_mfderiv (by simp)) _).1
    ((cotangentRel_diffeomorph_iff I J h z _).2 rfl)).symm

namespace IsLocalDiffeomorph

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- **The cotangent map of a local diffeomorphism is smooth.** -/
theorem contMDiff_cotangentMap (hf : IsLocalDiffeomorph I J ∞ f) :
    ContMDiff (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (J.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) ∞ (cotangentMap I J f) := by
  intro z₀
  obtain ⟨Φ, hx₀, hfΦ⟩ := hf z₀.proj
  have hU : ∀ᶠ z in 𝓝 z₀, z.proj ∈ Φ.source :=
    (FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hx₀)
  -- Every fibre of `T*M` is `E →L[𝕜] 𝕜`, so `z.2` may be placed over `Φ⁻¹ (f z.proj)`; near `z₀`
  -- this point is `z.proj`, and the cotangent map pulls `z.2` back along `dΦ⁻¹`.
  have hΨ : (fun z : CotangentBundle I M ↦
      TotalSpace.mk' (E →L[𝕜] 𝕜) (E := fun x : M ↦ TangentSpace I x →L[𝕜] 𝕜)
        (Φ.symm (f z.proj)) z.snd) =ᶠ[𝓝 z₀] id := by
    filter_upwards [hU] with z hz
    exact CotangentBundle.ext (by simp [hfΦ hz, Φ.left_inv hz]) fun _ ↦ rfl
  refine (contMDiffAt_mk_comp_mfderiv (g := fun z : CotangentBundle I M ↦ f z.proj)
    (f := Φ.symm) (fun _ ↦ rfl) (contMDiffAt_id.congr_of_eventuallyEq hΨ)
    (hf.contMDiff.comp (contMDiff_proj _) z₀)
    (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds ((hfΦ hx₀).symm ▸ Φ.map_source hx₀)))
    (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [hU] with z hz
  refine CotangentBundle.ext (proj_cotangentMap f z) fun w ↦
    (cotangentMap_snd_apply f z w).trans (congrArg z.snd ?_)
  rw [← (hf z.proj).mfderivToContinuousLinearEquiv_coe (by simp), ContinuousLinearMap.inverse_equiv]
  exact (hf z.proj).mfderivToContinuousLinearEquiv_symm_apply (by simp) hfΦ hz w

/-- Near the covectors over the source of a partial diffeomorphism `Φ` agreeing with `f`, the
cotangent map of `f` is a partial diffeomorphism. Its inverse pulls a covector at `y` back along
`df` at `Φ⁻¹ y`. -/
private def cotangentPartialDiffeomorph (hf : IsLocalDiffeomorph I J ∞ f)
    {Φ : PartialDiffeomorph I J M N ∞} (hfΦ : EqOn f Φ Φ.source) :
    PartialDiffeomorph (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (J.prod 𝓘(𝕜, F →L[𝕜] 𝕜))
      (CotangentBundle I M) (CotangentBundle J N) ∞ where
  toFun := cotangentMap I J f
  invFun w := TotalSpace.mk' (E →L[𝕜] 𝕜) (Φ.symm w.proj) (w.snd ∘L mfderiv I J f (Φ.symm w.proj))
  source := TotalSpace.proj ⁻¹' Φ.source
  target := TotalSpace.proj ⁻¹' Φ.target
  map_source' z hz := by
    rw [mem_preimage, proj_cotangentMap, hfΦ hz]
    exact Φ.map_source hz
  map_target' _ hw := Φ.map_target hw
  left_inv' z hz := by
    have hx : Φ.symm (cotangentMap I J f z).proj = z.proj := by
      rw [proj_cotangentMap, hfΦ hz]
      exact Φ.left_inv hz
    refine CotangentBundle.ext hx fun v ↦ ?_
    -- Transport the differential of `f` from `Φ⁻¹ (f x)` to `x`, then cancel it.
    exact (congrArg (fun y : M ↦ (cotangentMap I J f z).snd (mfderiv I J f y v)) hx).trans
      (cotangentMap_snd_apply_mfderiv (hf.isInvertible_mfderiv (by simp) z.proj) v)
  right_inv' w hw := by
    have hy : f (Φ.symm w.proj) = w.proj := (hfΦ (Φ.map_target hw)).trans (Φ.right_inv hw)
    refine CotangentBundle.ext ((proj_cotangentMap f _).trans hy) fun v ↦ ?_
    exact (cotangentMap_snd_apply f _ v).trans
      (congrArg w.snd ((hf.isInvertible_mfderiv (by simp) _).self_apply_inverse v))
  open_source := Φ.open_source.preimage (FiberBundle.continuous_proj _ _)
  open_target := Φ.open_target.preimage (FiberBundle.continuous_proj _ _)
  contMDiffOn_toFun := hf.contMDiff_cotangentMap.contMDiffOn
  contMDiffOn_invFun w₀ hw₀ := by
    have hV : ∀ᶠ w in 𝓝 w₀, w.proj ∈ Φ.target :=
      (FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hw₀)
    -- Place `w.2` over `f (Φ⁻¹ w.proj)`, which is `w.proj` near `w₀`, and pull it back along `df`.
    have hΨ : (fun w : CotangentBundle J N ↦
        TotalSpace.mk' (F →L[𝕜] 𝕜) (E := fun y : N ↦ TangentSpace J y →L[𝕜] 𝕜)
          (f (Φ.symm w.proj)) w.snd) =ᶠ[𝓝 w₀] id := by
      filter_upwards [hV] with w hw
      exact CotangentBundle.ext ((hfΦ (Φ.map_target hw)).trans (Φ.right_inv hw)) fun _ ↦ rfl
    exact (contMDiffAt_mk_comp_mfderiv (g := fun w : CotangentBundle J N ↦ Φ.symm w.proj)
      (f := f) (fun _ ↦ rfl) (contMDiffAt_id.congr_of_eventuallyEq hΨ)
      ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hw₀)).comp w₀
        (contMDiff_proj _ w₀)) (hf.contMDiff _) (by simp)).contMDiffWithinAt

/-- **The cotangent map of a local diffeomorphism is a local diffeomorphism.** -/
theorem isLocalDiffeomorph_cotangentMap (hf : IsLocalDiffeomorph I J ∞ f) :
    IsLocalDiffeomorph (I.prod 𝓘(𝕜, E →L[𝕜] 𝕜)) (J.prod 𝓘(𝕜, F →L[𝕜] 𝕜)) ∞
      (cotangentMap I J f) := by
  intro z
  obtain ⟨Φ, hx, hfΦ⟩ := hf z.proj
  exact ⟨cotangentPartialDiffeomorph hf hfΦ, hx, fun _ _ ↦ rfl⟩

end IsLocalDiffeomorph
