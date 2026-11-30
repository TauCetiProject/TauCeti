/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.DoubledBundle.MaslovIndex
public import TauCeti.Topology.VectorBundle.FiniteRank.DoubleAlong.Pullback
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Maslov indices under change of bordered base

A continuous change of base which takes boundary to boundary pulls back the complex bundle
pair and induces a map of its Schottky double. For compact bases with preconnected target
double, the Maslov index of the pullback is multiplied by the homological degree of the
doubled map.

For a homeomorphism of pairs, its degree is the orientation sign at a regular interior point.
The calculation uses the original interior with its complex orientation and requires no
smoothness of the doubled map across the seam.
-/

public noncomputable section

open CategoryTheory Function Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti.SchottkyDouble

open FiniteRankBundleCore Manifold.Orientation

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ClosedUpperHalfPlane M] [ChartedSpace ClosedUpperHalfPlane N]
  [HasGroupoid M borderedHolomorphicGroupoid] [HasGroupoid N borderedHolomorphicGroupoid]

local notation "S" X => (borderedInterior X : Set X)ᶜ
local notation "I" => 𝓘(ℝ, ℂ)
local notation "D" X => SchottkyDouble X

/-- The real orientation of a Riemann surface used in its native homological orientation. -/
def maslovSurfaceOrientation (X : Type) [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] : Manifold.Orientation I X (Fin 2) :=
  (complexManifoldOrientation ℂ X).reindex
    (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))

section Interior

/-- The induced map on the bordered interiors of a homeomorphism of bordered pairs. -/
def interiorMap (f : M ≃ₜ N) (hf : ∀ x, f x ∈ (S N) ↔ x ∈ (S M))
    (x : borderedInterior M) : borderedInterior N :=
  ⟨f x, by
    by_contra h
    exact ((hf x).1 h) x.property⟩

variable (f : M ≃ₜ N) (hf : ∀ x, f x ∈ (S N) ↔ x ∈ (S M))

/-- The actual map of topological Schottky doubles induced by a homeomorphism of pairs. -/
abbrev mapDouble : (D M) ≃ₜ (D N) := DoubleAlong.mapPairHomeomorph f hf

/-- The induced doubled map on the first open sheet is the original map on the interior. -/
theorem mapDouble_comp_interiorInl :
    mapDouble f hf ∘ interiorInl M = interiorInl N ∘ interiorMap f hf := by
  funext x
  let g : C(M, N) := ⟨f, f.continuous⟩
  let hg : MapsTo g (S M) (S N) := fun z hz ↦ (hf z).2 hz
  have h := congrArg (fun G : C(D M, D N) ↦ G (DoubleAlong.inl (S M) x.val))
    (DoubleAlong.mapPairHomeomorph_toContinuousMap f hf)
  rw [Function.comp_apply, Function.comp_apply, interiorInl_apply, interiorInl_apply]
  exact h.trans (DoubleAlong.mapPair_inl g hg x.val)

private theorem interiorInl_isLocal (x : borderedInterior M) :
    IsLocalDiffeomorphAt I I ∞ (interiorInl M) x := by
  apply isLocalDiffeomorphAt_of_writtenInExtChartAt (BoundarylessManifold.isInteriorPoint)
    (BoundarylessManifold.isInteriorPoint) isOpenEmbedding_interiorInl.continuous.continuousAt
  exact ((Diffeomorph.refl I ℂ ∞).isLocalDiffeomorph _).congr_of_eventuallyEq
    (writtenInExtChartAt_interiorInl_eventuallyEq_id (𝕜 := ℝ) x)

private theorem interiorInl_derivative (x : borderedInterior M) :
    mfderiv I I (interiorInl M) x = ContinuousLinearMap.id ℝ ℂ := by
  apply HasMFDerivAt.mfderiv
  apply ContinuousAt.hasMFDerivAt_of_writtenInExtChartAt_eventuallyEq
    isOpenEmbedding_interiorInl.continuous.continuousAt
  rw [ModelWithCorners.Boundaryless.range_eq_univ, nhdsWithin_univ]
  exact writtenInExtChartAt_interiorInl_eventuallyEq_id (𝕜 := ℝ) x

private theorem interiorInl_preserves (x : borderedInterior M) :
    IsOrientationPreservingAt (maslovSurfaceOrientation (borderedInterior M))
      (maslovSurfaceOrientation (D M)) (interiorInl M) x := by
  let e : TangentSpace I x ≃L[ℝ] TangentSpace I (interiorInl M x) :=
    ContinuousLinearEquiv.refl ℝ ℂ
  apply (isOrientationPreservingAt_iff_of_coe_eq _ _ _ _ e (interiorInl_derivative x).symm).2
  simp only [maslovSurfaceOrientation, orientationAt_reindex_complexManifoldOrientation_complex]
  rfl

/-- The doubled homeomorphism has the same orientation sign as the original interior map
on the first sheet. Only differentiability at the specified interior point is required. -/
theorem orientationSign_mapDouble_interiorInl (x : borderedInterior M)
    (hx : MDifferentiableAt I I (interiorMap f hf) x) :
    orientationSign (maslovSurfaceOrientation (D M)) (maslovSurfaceOrientation (D N))
      (mapDouble f hf) (interiorInl M x) =
    orientationSign (maslovSurfaceOrientation (borderedInterior M))
      (maslovSurfaceOrientation (borderedInterior N)) (interiorMap f hf) x := by
  have hi : MDifferentiableAt I I (interiorInl N) (interiorMap f hf x) :=
    (contMDiff_interiorInl (M := N) (𝕜 := ℝ) (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero
  have hdm : MDifferentiableAt I I (mapDouble f hf) (interiorInl M x) := by
    apply ((interiorInl_isLocal x).mdifferentiableAt_comp_iff (by simp)).1
    rw [mapDouble_comp_interiorInl]
    exact hi.comp x hx
  have h₁ := Manifold.Orientation.orientationSign_comp
    (o := maslovSurfaceOrientation (borderedInterior M))
    (o' := maslovSurfaceOrientation (D M)) (o'' := maslovSurfaceOrientation (D N))
    hdm ((interiorInl_isLocal x).mdifferentiableAt (by simp))
  have h₂ := Manifold.Orientation.orientationSign_comp
    (o := maslovSurfaceOrientation (borderedInterior M))
    (o' := maslovSurfaceOrientation (borderedInterior N)) (o'' := maslovSurfaceOrientation (D N))
    hi hx
  rw [orientationSign_of_isOrientationPreservingAt (interiorInl_preserves x), mul_one] at h₁
  rw [orientationSign_of_isOrientationPreservingAt (interiorInl_preserves (interiorMap f hf x)),
    one_mul] at h₂
  rw [← h₁, mapDouble_comp_interiorInl, h₂]

end Interior

section Evaluation

variable [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] [PreconnectedSpace (D N)]
  (C : FiniteRankBundleCore ℂ N) (hC : C.IsRealAlong (S N))

/-- For a seam-compatible continuous map, the pullback's Maslov number is the degree of
the actual doubled map times the original Maslov number. -/
theorem maslovIndex_pullback_eq_doubleDegree (f : C(M, N)) (hf : MapsTo f (S M) (S N)) :
    (C.pullback f).maslovIndex (hC.pullback f hf) =
      (complexHomologicalOrientation (D M)).degree (complexHomologicalOrientation (D N))
        Complex.finrank_real_complex (DoubleAlong.mapPair f hf) * C.maslovIndex hC := by
  have hClass : ((C.doubleAlong hC).pullback (DoubleAlong.mapPair f hf)).firstChernClass =
      TopCat.singularCohomologyMap (TopCat.ofHom (DoubleAlong.mapPair f hf)) 2
        (C.doubleAlong hC).firstChernClass := by
    rw [FiniteRankBundleCore.firstChernClass_def, FiniteRankBundleCore.firstChernClass_def]
    refine TauCeti.firstChernClass_eq_singularCohomologyMap_of_fiberwise
      (g := DoubleAlong.mapPair f hf)
      (φ := fun _ ↦ ContinuousLinearEquiv.refl ℂ (Fin C.rank → ℂ)) ?_
    apply ((C.doubleAlong hC).continuous_pullbackLift (DoubleAlong.mapPair f hf)).congr
    rintro ⟨x, v⟩
    rw [pullbackLift_mk]
    rfl
  rw [maslovIndex_def, maslovIndex_def, doubledBundleCore_eq, doubledBundleCore_eq,
    firstChernClass_eq_of_iso (doubleAlongPullbackIso C hC f hf), hClass]
  have he := HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap_eq_degree_smul
      (complexHomologicalOrientation (D M)) Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ))
      (complexHomologicalOrientation (D N)) Complex.finrank_real_complex
      (DoubleAlong.mapPair f hf) (C.doubleAlong hC).firstChernClass
  exact congrArg ULift.down he

variable (f : M ≃ₜ N) (hf : ∀ x, f x ∈ (S N) ↔ x ∈ (S M))

private abbrev baseMap : C(M, N) := ⟨f, f.continuous⟩
private abbrev baseCompatible : MapsTo (baseMap f) (S M) (S N) := fun x hx ↦ (hf x).2 hx

omit [CompactSpace N] in
private theorem doubleDegree_eq_sign (z : D M)
    (hz : (mfderiv I I (mapDouble f hf) z).IsInvertible) :
    (complexHomologicalOrientation (D M)).degree (complexHomologicalOrientation (D N))
      Complex.finrank_real_complex
      (DoubleAlong.mapPair (baseMap f) (baseCompatible f hf)) =
      orientationSign (maslovSurfaceOrientation (D M)) (maslovSurfaceOrientation (D N))
        (mapDouble f hf) z := by
  let g : C(D M, D N) := ⟨mapDouble f hf, (mapDouble f hf).continuous⟩
  have hy : IsRegularValue I I g (g z) := by
    rw [isRegularValue_iff]
    intro z' he
    have he' : z' = z := (mapDouble f hf).injective he
    subst z'
    exact (isRegularPoint_iff_isInvertible_mfderiv rfl).2 hz
  have hg : g = DoubleAlong.mapPair (baseMap f) (baseCompatible f hf) :=
    DoubleAlong.mapPairHomeomorph_toContinuousMap f hf
  rw [← hg, complexHomologicalOrientation_def, complexHomologicalOrientation_def]
  change ((maslovSurfaceOrientation (D M)).toHomologicalOrientation
      Complex.finrank_real_complex).degree
    ((maslovSurfaceOrientation (D N)).toHomologicalOrientation Complex.finrank_real_complex)
    Complex.finrank_real_complex g = _
  rw [degree_toHomologicalOrientation Complex.finrank_real_complex Complex.finrank_real_complex
    _ _ g.continuous.isProperMap hy,
    degreeAtRegularValue_eq_sum (s := {z}) (fun z' ↦ by
      rw [Finset.mem_singleton]
      exact (mapDouble f hf).injective.eq_iff.symm),
    Finset.sum_singleton]
  rfl

/-- Signed naturality for a change of bordered base, read from the canonical complex orientations
of the interiors. The two-sheet map is required to be smooth only through the single regular
interior point used to compute its degree. -/
theorem maslovIndex_pullback_homeomorph (x : borderedInterior M)
    (hx : (mfderiv I I (interiorMap f hf) x).IsInvertible) :
    let g : C(M, N) := ⟨f, f.continuous⟩
    (C.pullback g).maslovIndex (hC.pullback g (fun a ha ↦ (hf a).2 ha)) =
      orientationSign (maslovSurfaceOrientation (borderedInterior M))
        (maslovSurfaceOrientation (borderedInterior N)) (interiorMap f hf) x *
      C.maslovIndex hC := by
  dsimp only
  have hx' := mdifferentiableAt_of_isInvertible_mfderiv hx
  have hs := orientationSign_mapDouble_interiorInl f hf x hx'
  have hz : (mfderiv I I (mapDouble f hf) (interiorInl M x)).IsInvertible := by
    by_contra hn
    rw [orientationSign_of_not_isInvertible hn] at hs
    exact (orientationSign_eq_zero_iff.1 hs.symm) hx
  rw [maslovIndex_pullback_eq_doubleDegree C hC (baseMap f) (baseCompatible f hf),
    doubleDegree_eq_sign f hf _ hz, hs]

/-- An orientation-preserving change of bordered base preserves the native Maslov index. -/
theorem maslovIndex_pullback_of_preservesOrientation (x : borderedInterior M)
    (h : IsOrientationPreservingAt (maslovSurfaceOrientation (borderedInterior M))
      (maslovSurfaceOrientation (borderedInterior N)) (interiorMap f hf) x) :
    let g : C(M, N) := ⟨f, f.continuous⟩
    (C.pullback g).maslovIndex (hC.pullback g (fun a ha ↦ (hf a).2 ha)) =
      C.maslovIndex hC := by
  simpa only [orientationSign_of_isOrientationPreservingAt h, one_mul] using
    maslovIndex_pullback_homeomorph C hC f hf x h.isInvertible_mfderiv

/-- An orientation-reversing change of bordered base negates the native Maslov index. -/
theorem maslovIndex_pullback_of_reversesOrientation (x : borderedInterior M)
    (h : IsOrientationReversingAt (maslovSurfaceOrientation (borderedInterior M))
      (maslovSurfaceOrientation (borderedInterior N)) (interiorMap f hf) x) :
    let g : C(M, N) := ⟨f, f.continuous⟩
    (C.pullback g).maslovIndex (hC.pullback g (fun a ha ↦ (hf a).2 ha)) =
      -C.maslovIndex hC := by
  simpa only [orientationSign_of_isOrientationReversingAt h, neg_one_mul] using
    maslovIndex_pullback_homeomorph C hC f hf x h.isInvertible_mfderiv

end Evaluation

end TauCeti.SchottkyDouble
