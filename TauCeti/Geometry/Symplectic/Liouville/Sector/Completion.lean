/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelTransport.HalfSpace
public import TauCeti.Geometry.Symplectic.Liouville.LinearAtInfinity
public import TauCeti.Geometry.Symplectic.Liouville.Sector.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Symplectic.Liouville.CylindricalEnd

/-!
# Liouville sectors inside completed Liouville domains

Let `N` be the completion of a Liouville domain `W` (`TauCeti.IsLiouvilleCompletion`), with
Liouville field `Y`. This file produces Liouville manifolds-with-boundary of the same dimension
mapping to `N`. Let `φ : M → N` be a smooth map from a manifold with boundary whose differentials
are bijective and which sends the complements of large compact sets to complements of large compact
sets, for instance the inclusion of a closed domain with smooth boundary. If `Y` is tangent to
`∂M` outside a compact set, then `M` with the pulled back forms is a Liouville
manifold-with-boundary
(`TauCeti.IsLiouvilleCompletion.isLiouvilleManifoldWithBoundary_mpullback`): the radial coordinate
of the completion, composed with `φ`, is a radial coordinate of `M`.

For the identity map, with the atlas of `N` read in the half-space
(`TauCeti.HalfSpaceModel`), whose boundary is empty, this says that the completion of a Liouville
domain is a Liouville sector (`TauCeti.IsLiouvilleCompletion.isLiouvilleSector_halfSpaceModel`).

## Main results

* `TauCeti.IsLiouvilleCompletion.isLiouvilleManifoldWithBoundary_mpullback`: Liouville
  manifolds-with-boundary in a completion.
* `TauCeti.IsLiouvilleCompletion.isLiouvilleSector_halfSpaceModel`: the completion of a Liouville
  domain is a Liouville sector.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Section 2.4.
-/

public section

noncomputable section

open Set Filter
open scoped Manifold Topology

namespace TauCeti

namespace IsLiouvilleCompletion

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I (⊤ : ℕ∞) N] [T2Space N]
  {σ : SmoothTwoForm I N} {β : SmoothForm I N ℝ 1} {W : Set N} {Y : (y : N) → TangentSpace I y}

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) (⊤ : ℕ∞) M] {φ : M → N}

/-- **Liouville manifolds-with-boundary in the completion of a Liouville domain.** Let `N` be a
completion of a Liouville domain, with Liouville field `Y`, and let `φ : M → N` be a smooth map with
bijective differentials from a manifold with boundary, which tends to infinity at infinity. If the
vectors of `TM` over `Y` are tangent to `∂M` outside a compact set, then the pulled back forms make
`M` a Liouville manifold-with-boundary. -/
theorem isLiouvilleManifoldWithBoundary_mpullback (h : IsLiouvilleCompletion σ β W)
    (hY : RoughForm.interior Y σ.val = β.val) (hφ : ContMDiff (𝓡∂ (n + 1)) I (⊤ : ℕ∞) φ)
    (hφd : ∀ x, Function.Bijective (mfderiv (𝓡∂ (n + 1)) I φ x))
    (hφc : Tendsto φ (cocompact M) (cocompact N))
    (htan : ∀ᶠ x in cocompact M, ∀ (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
      (v : TangentSpace (𝓡∂ (n + 1)) x),
      mfderiv (𝓡∂ (n + 1)) I φ x v = Y (φ x) → v ∈ boundaryTangentSpace ⟨x, hx⟩) :
    IsLiouvilleManifoldWithBoundary (SmoothForm.mpullback φ hφ σ)
      (SmoothForm.mpullback φ hφ β) where
  isNondegenerate := SmoothTwoForm.isNondegenerate_iff_separatingLeft.2 fun x v hv ↦ by
    refine (map_eq_zero_iff _ (hφd x).injective).1
      (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 h.isNondegenerate (φ x) _ fun w ↦ ?_)
    obtain ⟨w, rfl⟩ := (hφd x).surjective w
    exact (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm.trans (hv w)
  mextDeriv_eq := by
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, ← h.mextDeriv_eq]
    exact (mpullback_mextDeriv (hφ.of_le (by simp))
      ((isSmoothBundleForm_def 1 β.val).2 (β.contMDiff.of_le (by simp)))).symm
  exists_cylindricalEnd := by
    choose Z hZ using fun x ↦ (hφd x).surjective (Y (φ x))
    have hr : ∀ᶠ x in cocompact M, φ x ∉ W := hφc.eventually h.isCompact.compl_mem_cocompact
    -- A nonempty completion is finite-dimensional, and on the empty manifold the claim is trivial.
    rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
    · exact ⟨Z, funext isEmptyElim, .of_forall isEmptyElim, 0, continuous_const,
        by simp [cocompact_eq_bot], .of_forall isEmptyElim, .of_forall isEmptyElim⟩
    have := h.finiteDimensional (φ x₀)
    refine ⟨Z, ?_, htan.mono fun x hx hxb ↦ hx hxb _ (hZ x), liouvilleRadialCoordinate Y W ∘ φ,
      (h.continuous_liouvilleRadialCoordinate hY).comp hφ.continuous,
      (h.tendsto_liouvilleRadialCoordinate hY).comp hφc,
      hr.mono fun x hx ↦ (h.contMDiffAt_liouvilleRadialCoordinate hY hx).comp x (hφ x), ?_⟩
    · rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, ← hY]
      exact (mpullback_interior φ Z Y σ.val hZ).symm
    · refine isHomogeneousAtInfinity_def.2 (hr.mono fun x hx ↦ ?_)
      rw [mvfderiv_comp_apply x ((h.contMDiffAt_liouvilleRadialCoordinate hY hx).mdifferentiableAt
        (by simp)) (hφ.mdifferentiableAt (by simp)), hZ,
        h.mvfderiv_liouvilleRadialCoordinate_apply hY hx, one_mul, Function.comp_apply]

/-- **The completion of a Liouville domain is a Liouville sector.** Here the completion `N` is read
with charts in the half-space `EuclideanHalfSpace (n + 1)`, for which its boundary is empty, and
its forms are transported by the identity diffeomorphism. -/
theorem isLiouvilleSector_halfSpaceModel {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) N] [IsManifold (𝓡 (n + 1)) (⊤ : ℕ∞) N]
    [T2Space N] {σ : SmoothTwoForm (𝓡 (n + 1)) N} {β : SmoothForm (𝓡 (n + 1)) N ℝ 1} {W : Set N}
    (h : IsLiouvilleCompletion σ β W) :
    IsLiouvilleSector
      (SmoothForm.mpullback _ (HalfSpaceModel.diffeomorph n N (⊤ : ℕ∞)).symm.contMDiff σ)
      (SmoothForm.mpullback _ (HalfSpaceModel.diffeomorph n N (⊤ : ℕ∞)).symm.contMDiff β) := by
  obtain ⟨Y, hY, -⟩ := h.exists_isCompleteVectorField
  set Φ := (HalfSpaceModel.diffeomorph n N (⊤ : ℕ∞)).symm
  refine (h.isLiouvilleManifoldWithBoundary_mpullback hY Φ.contMDiff (fun x ↦ ?_)
    Φ.toHomeomorph.isClosedEmbedding.tendsto_cocompact
    (.of_forall fun x hx ↦ isEmptyElim (⟨x, hx⟩ : (𝓡∂ (n + 1)).boundary _))).isLiouvilleSector
  have hinv := Φ.isLocalDiffeomorph.isInvertible_mfderiv (by simp) x
  exact ⟨hinv.injective, hinv.surjective⟩

end IsLiouvilleCompletion

end TauCeti
