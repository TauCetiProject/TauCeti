/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Map
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Cotangent

/-!
# Cotangent maps of local isometries

Let `ρ : M → N` be a map of Riemannian manifolds whose differentials are invertible and preserve
the norms of tangent vectors, for instance a covering map with the lifted metric. Its cotangent map
`ρ̂ : T*M → T*N`, `(x, p) ↦ (ρ x, p ∘ (dρ_x)⁻¹)` (`TauCeti.CotangentBundle.cotangentMap`), preserves
the norms of covectors. A compact set of covectors of `N` lies over a compact set and has bounded
norm, so if preimages under `ρ` of compact sets lie in compact sets, then the same holds for `ρ̂`.

## Main results

* `TauCeti.CotangentBundle.norm_cotangentMap_snd`: the cotangent map of a local isometry preserves
  the norms of covectors.
* `TauCeti.CotangentBundle.tendsto_cotangentMap_cocompact`: the cotangent map of a cocompact local
  isometry is cocompact.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (the metric on covectors).
-/

public section

noncomputable section

open Bundle Filter Set
open scoped Manifold

namespace TauCeti

namespace CotangentBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {ρ : M → N}

/-- **Cotangent maps of local isometries preserve the norms of covectors.** If the differential of
`ρ` at `x` is invertible and preserves the norms of tangent vectors, then the cotangent map of `ρ`
sends a covector at `x` to a covector of the same norm. -/
theorem norm_cotangentMap_snd {z : CotangentBundle I M}
    (hd : (mfderiv I J ρ z.proj).IsInvertible)
    (hρ : ∀ v : TangentSpace I z.proj, ‖mfderiv I J ρ z.proj v‖ = ‖v‖) :
    ‖(cotangentMap I J ρ z).snd‖ = ‖z.snd‖ := by
  -- The differential is a linear isometry, so it preserves inner products, and pulling the image
  -- covector back along it recovers `z.snd`.
  let e : TangentSpace I z.proj →ₗᵢ[ℝ] TangentSpace J (ρ z.proj) :=
    ⟨(mfderiv I J ρ z.proj : _ →ₗ[ℝ] _), hρ⟩
  refine (norm_comp_mfderiv_of_isInvertible (proj_cotangentMap ρ z).symm hd e.inner_map_map
    _).symm.trans (congrArg _ ?_)
  ext v
  exact cotangentMap_snd_apply_mfderiv hd v

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold J 1 N]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y)]

/-- **Cotangent maps of cocompact local isometries are cocompact.** If every differential of `ρ`
is invertible and preserves the norms of tangent vectors, and preimages under `ρ` of compact sets
lie in compact sets, then the same holds for the cotangent map of `ρ`: a compact set of covectors
of `N` lies over a compact set and has bounded norm, and so has its preimage. -/
theorem tendsto_cotangentMap_cocompact (hd : ∀ x, (mfderiv I J ρ x).IsInvertible)
    (hρ : ∀ x (v : TangentSpace I x), ‖mfderiv I J ρ x v‖ = ‖v‖)
    (hcpt : Tendsto ρ (cocompact M) (cocompact N)) :
    Tendsto (cotangentMap I J ρ) (cocompact (CotangentBundle I M))
      (cocompact (CotangentBundle J N)) := by
  -- Over an empty base there is nothing to prove; otherwise `F ≃ E` is finite-dimensional.
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · have : IsEmpty (CotangentBundle I M) := ⟨fun z ↦ hM.false z.proj⟩
    rw [filter_eq_bot_of_isEmpty (cocompact (CotangentBundle I M))]
    exact tendsto_bot
  obtain ⟨d, -⟩ := hd x
  have : FiniteDimensional ℝ F := d.toLinearEquiv.finiteDimensional
  refine (hasBasis_cocompact.tendsto_iff hasBasis_cocompact).2 fun K hK ↦ ?_
  -- The base points of the preimage of `K` lie in a compact set `L`, and their norms are bounded.
  obtain ⟨L, hL, hLsub⟩ := mem_cocompact'.1
    (hcpt (hK.image (FiberBundle.continuous_proj (F →L[ℝ] ℝ) _)).compl_mem_cocompact)
  obtain ⟨C, hC⟩ := hK.bddAbove_image continuous_norm_snd.continuousOn
  refine ⟨_, isCompact_setOf_norm_snd_le_inter_preimage_proj hL C, fun z hz hzK ↦ hz ⟨?_,
    hLsub fun h ↦ h ⟨_, hzK, proj_cotangentMap ρ z⟩⟩⟩
  rw [mem_ofPred_eq, ← norm_cotangentMap_snd (hd z.proj) (hρ z.proj)]
  exact hC ⟨_, hzK, rfl⟩

end CotangentBundle

end TauCeti
