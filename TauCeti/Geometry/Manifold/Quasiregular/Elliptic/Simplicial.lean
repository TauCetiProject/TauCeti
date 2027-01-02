/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.Elliptic
public import TauCeti.Geometry.Manifold.Quasiregular.Simplicial
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Lattice
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Manifold
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.Comparison
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Geometry.Manifold.ContMDiff.Holder.Comp.Basic
import TauCeti.Geometry.Manifold.Measure.Submersion
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Quasiregular.ContMDiff
import TauCeti.Geometry.Manifold.Quasiregular.Lipschitz
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.SmoothTriangulation.Null
import TauCeti.Geometry.Manifold.SmoothTriangulation.Piecewise
import TauCeti.Geometry.Manifold.SmoothTriangulation.SimplicialMap.Nonconstant

/-!
# Quasiregular ellipticity from simplicial maps

An orientation-preserving simplicial map of oriented Riemannian manifolds with C¹ triangulations
and bounded simplexwise outer distortion makes its positive-dimensional target quasiregularly
elliptic whenever the source admits a quasiregular C¹ local diffeomorphism from Euclidean space.
The target may have boundary or corners. The open range of the local diffeomorphism meets an
open top simplex, where the simplicial map has invertible differential. A Euclidean local
Riemannian isometry supplies a local diffeomorphism of distortion one, with a reflection
precomposed if the isometry reverses orientation. For flat tori, compactness supplies the finite
simplexwise bound.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1.1 and Appendix B, Proposition B.1.
-/

public section

open MeasureTheory Bundle AbstractSimplicialComplex Module Set Filter
open TauCeti.Manifold.Orientation
open _root_.PreAbstractSimplicialComplex (SimplicialMap)
open scoped ENNReal Manifold

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

variable {α β : Type*} [DecidableEq β] {A : AbstractSimplicialComplex α}
  {B : AbstractSimplicialComplex β} {s : SimplicialMap A.toPreAbstractSimplicialComplex
    B.toPreAbstractSimplicialComplex}
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N] {n : ℕ} [NeZero n] {oN : Manifold.Orientation J N (Fin n)}
  {κN : Realization B ≃ₜ N}

namespace IsOrientationPreservingSimplicialMap

section Composition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {oM : Manifold.Orientation I M (Fin n)} {κM : Realization A ≃ₜ M}

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Precomposing a bounded-distortion, orientation-preserving simplicial map between
positive-dimensional oriented Riemannian manifolds with C¹ triangulations by a quasiregular C¹
local diffeomorphism from Euclidean space gives a non-constant quasiregular map with the product
of the two distortion bounds. -/
theorem isKQuasiregularMap_comp_isLocalDiffeomorph
    (h : IsOrientationPreservingSimplicialMap oM oN κM κN s)
    (hM : IsSmoothTriangulation I 1 κM) (hN : IsSmoothTriangulation J 1 κN)
    (hK : oM.simplicialOuterDistortion oN κM κN s < ⊤)
    {q : (ℝ^n) → M} {K : ℝ} (hq : IsLocalDiffeomorph 𝓘(ℝ, ℝ^n) I 1 q)
    (hqK : IsKQuasiregularMap (euclideanSpace n) oM K q) :
    IsKQuasiregularMap (euclideanSpace n) oN
        (K * max 1 (oM.simplicialOuterDistortion oN κM κN s).toReal)
        (simplicialManifoldMap κM κN s ∘ q) ∧
      ∃ x y, (simplicialManifoldMap κM κN s ∘ q) x ≠
        (simplicialManifoldMap κM κN s ∘ q) y := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  refine ⟨?_, h.exists_ne_comp_of_nonempty_interior_range
    (hq.isOpen_range.interior_eq.symm ▸ range_nonempty q)⟩
  let p := simplicialManifoldMap κM κN s
  have hpLip := hM.contMDiffHolder_simplicialManifoldMap (s := s) hN
  have hLip := hpLip.comp_of_order_zero_of_contMDiff_right hq.contMDiff
  refine (isKQuasiregularMap_iff_ae_outerDistortion_le hLip.hasWeakMFDerivMap_mfderiv).mpr
    ⟨one_le_mul_of_one_le_of_one_le hqK.one_le (le_max_left _ _), hLip.isSobolevMap, ?_⟩
  have hqD := (hq.contMDiff.outerDistortion_le_iff.mp
    (isKQuasiregularMap_iff_outerDistortion_le_ofReal.mp hqK)).2
  have hpU : ContMDiffOn I J 1 p
      {y | (κM.symm y).val.support.card = finrank ℝ E + 1} :=
    contMDiffOn_setOf_card_support_symm_eq κM fun σ hσ ↦
      hM.contMDiffOn_simplicialManifoldMap (n := 1) hN σ hσ
  filter_upwards [(hq.tendsto_ae le_rfl).eventually hM.ae_card_support_eq] with x hx
  have hp := hpU.contMDiffAt ((isOpen_setOf_card_support_symm_eq I κM).mem_nhds hx)
  let := (euclideanSpace n).fact_finrank_tangentSpace x
  let := oM.fact_finrank_tangentSpace (q x)
  let := oN.fact_finrank_tangentSpace (p (q x))
  change ((euclideanSpace n).orientationAt x).outerDistortion (oN.orientationAt (p (q x)))
      (mfderiv 𝓘(ℝ, ℝ^n) J (p ∘ q) x).toLinearMap ≤ _
  rw [mfderiv_comp x (hp.mdifferentiableAt one_ne_zero)
      ((hq.contMDiff x).mdifferentiableAt one_ne_zero),
    ContinuousLinearMap.toLinearMap_comp, ENNReal.ofReal_mul (zero_le_one.trans hqK.one_le),
    ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_toReal hK.ne]
  exact (_root_.Orientation.outerDistortion_comp_le _ (oM.orientationAt (q x)) _
    (NeZero.pos n) (mfderiv 𝓘(ℝ, ℝ^n) I q x).toLinearMap
    (mfderiv I J p (q x)).toLinearMap).trans
      ((mul_le_mul' (le_max_of_le_right (outerDistortion_mfderiv_le_simplicialOuterDistortion
        (oM := oM) (oN := oN) (κ₂ := κN) (s := s) hx)) (hqD x)).trans_eq (mul_comm _ _))

/-- The composition of a bounded-distortion orientation-preserving simplicial map between
positive-dimensional oriented Riemannian manifolds with C¹ triangulations and a quasiregular C¹
local diffeomorphism from Euclidean space witnesses ellipticity with the product bound. -/
theorem isKQuasiregularlyElliptic_of_isLocalDiffeomorph
    (h : IsOrientationPreservingSimplicialMap oM oN κM κN s)
    (hM : IsSmoothTriangulation I 1 κM) (hN : IsSmoothTriangulation J 1 κN)
    (hK : oM.simplicialOuterDistortion oN κM κN s < ⊤)
    {q : (ℝ^n) → M} {K : ℝ} (hq : IsLocalDiffeomorph 𝓘(ℝ, ℝ^n) I 1 q)
    (hqK : IsKQuasiregularMap (euclideanSpace n) oM K q) :
    IsKQuasiregularlyElliptic oN (K * max 1 (oM.simplicialOuterDistortion oN κM κN s).toReal) :=
  isKQuasiregularlyElliptic_iff.mpr
    ⟨_, h.isKQuasiregularMap_comp_isLocalDiffeomorph hM hN hK hq hqK⟩

/-- An orientation-preserving simplicial map between positive-dimensional oriented Riemannian
manifolds with C¹ triangulations and finite simplexwise outer distortion makes the target
quasiregularly elliptic if the source admits a Euclidean local Riemannian isometry. Either
orientation of the source is allowed. -/
theorem isKQuasiregularlyElliptic_of_isLocalRiemannianIsometry
    (h : IsOrientationPreservingSimplicialMap oM oN κM κN s)
    (hM : IsSmoothTriangulation I 1 κM) (hN : IsSmoothTriangulation J 1 κN)
    (hK : oM.simplicialOuterDistortion oN κM κN s < ⊤)
    {q : (ℝ^n) → M} (hiso : IsLocalRiemannianIsometry 𝓘(ℝ, ℝ^n) I q) :
    IsKQuasiregularlyElliptic oN (max 1 (oM.simplicialOuterDistortion oN κM κN s).toReal) := by
  have hq := hiso.isLocalDiffeomorph (n := 1) le_rfl (by simp)
  obtain hp | hp := forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt
    hq.contMDiff hiso.isInvertible_mfderiv (euclideanSpace n) oM
  · simpa only [one_mul] using
      h.isKQuasiregularlyElliptic_of_isLocalDiffeomorph hM hN hK hq
        (hiso.isKQuasiregularMap_one hp)
  · obtain ⟨R, hR⟩ := exists_det_neg (F := ℝ^n)
    have hRiso : IsLocalRiemannianIsometry 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) R := by
      simpa only [AffineIsometryEquiv.coe_toRiemannianIsometry,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv] using
        R.toAffineIsometryEquiv.toRiemannianIsometry.isLocalRiemannianIsometry
    have hqR := hiso.comp hRiso
    have hrev (x : ℝ^n) : IsOrientationReversingAt (euclideanSpace n) (euclideanSpace n) R x := by
      simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
        isOrientationReversingAt_of_det_neg (euclideanSpace n) R.toContinuousLinearEquiv hR x
    simpa only [one_mul] using
      h.isKQuasiregularlyElliptic_of_isLocalDiffeomorph hM hN hK
        (hqR.isLocalDiffeomorph (n := 1) le_rfl (by simp))
        (hqR.isKQuasiregularMap_one fun x ↦ (hp (R x)).comp (hrev x))

end Composition

/-- An orientation-preserving simplicial map from a positive-dimensional flat torus to an oriented
Riemannian manifold, both with C¹ triangulations, makes the target quasiregularly elliptic with the
maximum of one and the simplexwise outer distortion. Compactness of the torus gives finiteness. -/
theorem isKQuasiregularlyElliptic_of_flatQuotient
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    {L : Submodule ℤ (ℝ^n)} [DiscreteTopology L] [IsZLattice ℝ L]
    {oT : Manifold.Orientation 𝓘(ℝ, ℝ^n) (Submodule.FlatQuotient L) (Fin n)}
    {κT : Realization A ≃ₜ Submodule.FlatQuotient L}
    (h : IsOrientationPreservingSimplicialMap oT oN κT κN s)
    (hT : IsSmoothTriangulation 𝓘(ℝ, ℝ^n) 1 κT) (hN : IsSmoothTriangulation J 1 κN) :
    IsKQuasiregularlyElliptic oN (max 1 (oT.simplicialOuterDistortion oN κT κN s).toReal) :=
  h.isKQuasiregularlyElliptic_of_isLocalRiemannianIsometry hT hN
    (h.simplicialOuterDistortion_lt_top_of_compactSpace hT hN)
    (EuclideanAddOrbitSpace.isLocalRiemannianIsometry_mk L (E := ℝ^n))

end IsOrientationPreservingSimplicialMap

end TauCeti
