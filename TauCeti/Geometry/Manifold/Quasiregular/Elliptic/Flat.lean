/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Quotient
public import TauCeti.Geometry.Manifold.Quasiregular.Elliptic
public import TauCeti.Geometry.Manifold.Quasiregular.OuterDistortion
public import TauCeti.Geometry.Manifold.Riemannian.EuclideanOrbitSpace
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Lattice
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Orientation
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Orientation
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Quasiregular.ContMDiff
import TauCeti.Geometry.Manifold.Quasiregular.Elliptic.Orientation
import TauCeti.Geometry.Manifold.Riemannian.Orientation.Preserving

/-!
# Conformal maps and flat manifolds as quasiregularly elliptic manifolds

Let `N` be an oriented Riemannian manifold of dimension `n ≥ 1`. A non-constant `C¹` map `ℝⁿ → N`
whose differential at each point is zero or a positive multiple of an orientation-preserving linear
isometry is `1`-quasiregular, so it makes `N` a `1`-quasiregularly elliptic manifold
(`ContMDiff.isKQuasiregularlyElliptic_one`).

A local Riemannian isometry `π : ℝⁿ → N` has isometric differentials, but it need not preserve
orientations. The pullback of the orientation of `N` along `π` is the standard orientation of `ℝⁿ`
or its opposite, since `ℝⁿ` is connected, so `π` preserves orientations into `N` with one of its two
orientations. Quasiregular ellipticity does not depend on the orientation, so `N` is
`K`-quasiregularly elliptic exactly when `1 ≤ K`, for each of its orientations
(`TauCeti.IsLocalRiemannianIsometry.isKQuasiregularlyElliptic_iff`).

This applies to the following flat manifolds.

* The orbit space `ℝⁿ ⧸ Γ` of a free, properly discontinuous action by isometries
  (`TauCeti.EuclideanOrbitSpace.isKQuasiregularlyElliptic_iff`). It carries an orientation exactly
  when every element of `Γ` preserves the orientation of `ℝⁿ`
  (`TauCeti.EuclideanOrbitSpace.nonempty_orientation_iff`), and its orientations are then the
  descended one and its opposite
  (`TauCeti.EuclideanOrbitSpace.eq_withMetric_quotient_or_eq_neg`).
* The quotient of `ℝⁿ` by the translations in a discrete subgroup
  (`Submodule.isKQuasiregularlyElliptic_flatQuotient_iff`).
* The flat torus `ℝⁿ / ℤⁿ` (`TauCeti.FlatTorus.isKQuasiregularlyElliptic_iff`), whose projection
  from `ℝⁿ` has oriented Jacobian and outer distortion one
  (`TauCeti.FlatTorus.orientedJacobian_mfderiv_mk`, `TauCeti.FlatTorus.outerDistortion_mk`).

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1, p. 2.
-/

public section

open Bundle MeasureTheory TauCeti TauCeti.Manifold.Orientation
open scoped Manifold

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
  {n : ℕ} [NeZero n] {oN : Manifold.Orientation J N (Fin n)} {K : ℝ}

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

/-- The Euclidean metric is a continuous Riemannian metric. -/
private theorem isContinuousRiemannianBundle_euclideanSpace (n : ℕ) :
    IsContinuousRiemannianBundle (ℝ^n) (fun x : ℝ^n ↦ TangentSpace 𝓘(ℝ, ℝ^n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℝ^n)) (n := 1)

/-- **Orientation-preserving conformal maps.** If `f : ℝⁿ → N` is a non-constant `C¹` map and each
of its differentials is zero or a positive multiple of a linear isometry of oriented Jacobian one,
then `N` is `1`-quasiregularly elliptic. -/
theorem ContMDiff.isKQuasiregularlyElliptic_one {f : (ℝ^n) → N}
    (hf : ContMDiff 𝓘(ℝ, ℝ^n) J 1 f) (hne : ∃ x y, f x ≠ f y)
    (hconf : ∀ x,
      letI := (euclideanSpace n).fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (mfderiv 𝓘(ℝ, ℝ^n) J f x).toLinearMap = 0 ∨ ∃ c : ℝ, 0 < c ∧
        ∃ U : TangentSpace 𝓘(ℝ, ℝ^n) x →ₗᵢ[ℝ] TangentSpace J (f x),
          ((euclideanSpace n).orientationAt x).orientedJacobian (oN.orientationAt (f x))
            U.toLinearMap = 1 ∧ (mfderiv 𝓘(ℝ, ℝ^n) J f x).toLinearMap = c • U.toLinearMap) :
    IsKQuasiregularlyElliptic oN 1 := by
  have := isContinuousRiemannianBundle_euclideanSpace n
  exact isKQuasiregularlyElliptic_iff.2 ⟨f, hf.isKQuasiregularMap_one_iff.2 hconf, hne⟩

namespace TauCeti

omit [FiniteDimensional ℝ F] [IsManifold J 1 N]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] in
/-- A local Riemannian isometry from `ℝⁿ`, `n ≥ 1`, is not constant: its differentials preserve
norms. -/
private theorem IsLocalRiemannianIsometry.exists_ne {f : (ℝ^n) → N}
    (hf : IsLocalRiemannianIsometry 𝓘(ℝ, ℝ^n) J f) : ∃ x y, f x ≠ f y := by
  by_contra! h
  obtain ⟨v, hv⟩ := _root_.exists_ne (0 : ℝ^n)
  have hnorm := hf.norm_mfderiv 0 ((NormedSpace.fromTangentSpace (0 : ℝ^n)).symm v)
  rw [show f = fun _ ↦ f 0 from funext fun x ↦ h x 0, mfderiv_const, zero_apply, norm_zero,
    norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply] at hnorm
  exact hv (norm_eq_zero.1 hnorm.symm)

/-- **Manifolds with a local isometry from Euclidean space.** If there is a local Riemannian
isometry `ℝⁿ → N`, then `N` is `K`-quasiregularly elliptic exactly when `1 ≤ K`, for each of its
orientations. The isometry need not preserve orientations. -/
theorem IsLocalRiemannianIsometry.isKQuasiregularlyElliptic_iff [J.Boundaryless] {f : (ℝ^n) → N}
    (hf : IsLocalRiemannianIsometry 𝓘(ℝ, ℝ^n) J f) (oN : Manifold.Orientation J N (Fin n)) :
    IsKQuasiregularlyElliptic oN K ↔ 1 ≤ K := by
  refine ⟨IsKQuasiregularlyElliptic.one_le, fun hK ↦ IsKQuasiregularlyElliptic.weaken ?_ hK⟩
  have := isContinuousRiemannianBundle_euclideanSpace n
  have key (o : Manifold.Orientation J N (Fin n))
      (h : ∀ x, IsOrientationPreservingAt (euclideanSpace n) o f x) :
      IsKQuasiregularlyElliptic o 1 :=
    TauCeti.isKQuasiregularlyElliptic_iff.2 ⟨f, hf.isKQuasiregularMap_one h, hf.exists_ne⟩
  have hf₁ : ContMDiff 𝓘(ℝ, ℝ^n) J 1 f := hf.contMDiff.of_le (by simp)
  have hpull := oN.isOrientationPreservingAt_pullback hf₁ hf.isInvertible_mfderiv (by simp)
  obtain h | h := (oN.pullback hf₁ hf.isInvertible_mfderiv (by simp)).eq_or_eq_neg
    (euclideanSpace n)
  · exact key oN (h ▸ hpull)
  · rw [h] at hpull
    exact isKQuasiregularlyElliptic_neg_iff.1 (key (-oN) fun x ↦ by simpa using hpull x)

/-- A manifold that admits a local Riemannian isometry from `ℝⁿ` is quasiregularly elliptic, for
each of its orientations. -/
theorem IsLocalRiemannianIsometry.isQuasiregularlyElliptic [J.Boundaryless] {f : (ℝ^n) → N}
    (hf : IsLocalRiemannianIsometry 𝓘(ℝ, ℝ^n) J f) (oN : Manifold.Orientation J N (Fin n)) :
    IsQuasiregularlyElliptic oN :=
  ((hf.isKQuasiregularlyElliptic_iff oN).2 le_rfl).isQuasiregularlyElliptic

/-! ### Orbit spaces of Euclidean space -/

/-- The orbit space `ℝⁿ ⧸ Γ` of a free, properly discontinuous action by isometries, with the
descended Euclidean metric, is `K`-quasiregularly elliptic exactly when `1 ≤ K`, for each of its
orientations. -/
theorem EuclideanOrbitSpace.isKQuasiregularlyElliptic_iff {Γ : Type*} [Group Γ]
    [MulAction Γ (ℝ^n)] [IsIsometricSMul Γ (ℝ^n)] [ProperlyDiscontinuousSMul Γ (ℝ^n)]
    [IsCancelSMul Γ (ℝ^n)]
    (o : Manifold.Orientation 𝓘(ℝ, ℝ^n) (WithMetric (metric Γ (ℝ^n))) (Fin n)) :
    IsKQuasiregularlyElliptic o K ↔ 1 ≤ K :=
  (isLocalRiemannianIsometry_mk Γ).isKQuasiregularlyElliptic_iff o

omit [NeZero n] in
/-- The orbit space `ℝⁿ ⧸ Γ` of a free, properly discontinuous action by isometries carries an
orientation exactly when every element of `Γ` preserves the standard orientation of `ℝⁿ`. -/
theorem EuclideanOrbitSpace.nonempty_orientation_iff {Γ : Type*} [Group Γ]
    [MulAction Γ (ℝ^n)] [IsIsometricSMul Γ (ℝ^n)] [ProperlyDiscontinuousSMul Γ (ℝ^n)]
    [IsCancelSMul Γ (ℝ^n)] :
    Nonempty (Manifold.Orientation 𝓘(ℝ, ℝ^n) (WithMetric (metric Γ (ℝ^n))) (Fin n)) ↔
      ∀ (γ : Γ) x, IsOrientationPreservingAt (euclideanSpace n) (euclideanSpace n) (γ • ·) x := by
  rw [← nonempty_orientation_quotient_iff (G := Γ)]
  refine ⟨fun ⟨o⟩ ↦ ?_, fun ⟨o⟩ ↦ ⟨o.withMetric _⟩⟩
  have hd := (WithMetric.diffeomorph (metric Γ (ℝ^n)) 1).symm.isLocalDiffeomorph
  exact ⟨o.pullback hd.contMDiff (hd.isInvertible_mfderiv one_ne_zero) o.card_eq⟩

omit [NeZero n] in
/-- If every element of `Γ` preserves the standard orientation of `ℝⁿ`, the only orientations of
`ℝⁿ ⧸ Γ` are the one descended from `ℝⁿ` and its negative. -/
theorem EuclideanOrbitSpace.eq_withMetric_quotient_or_eq_neg {Γ : Type*} [Group Γ]
    [MulAction Γ (ℝ^n)] [IsIsometricSMul Γ (ℝ^n)] [ProperlyDiscontinuousSMul Γ (ℝ^n)]
    [IsCancelSMul Γ (ℝ^n)]
    (h : ∀ (γ : Γ) x, IsOrientationPreservingAt (euclideanSpace n) (euclideanSpace n) (γ • ·) x)
    (o : Manifold.Orientation 𝓘(ℝ, ℝ^n) (WithMetric (metric Γ (ℝ^n))) (Fin n)) :
    o = ((euclideanSpace n).quotient h).withMetric _ ∨
      o = -((euclideanSpace n).quotient h).withMetric _ :=
  have : PreconnectedSpace (WithMetric (metric Γ (ℝ^n))) :=
    (mk_surjective Γ).denseRange.preconnectedSpace
      (isLocalRiemannianIsometry_mk Γ).contMDiff.continuous
  o.eq_or_eq_neg _

/-! ### Flat tori -/

/-- The quotient of `ℝⁿ` by the translations in a discrete subgroup, with the descended Euclidean
metric, is `K`-quasiregularly elliptic exactly when `1 ≤ K`, for each of its orientations. -/
theorem _root_.Submodule.isKQuasiregularlyElliptic_flatQuotient_iff (L : Submodule ℤ (ℝ^n))
    [DiscreteTopology L] (o : Manifold.Orientation 𝓘(ℝ, ℝ^n) L.FlatQuotient (Fin n)) :
    IsKQuasiregularlyElliptic o K ↔ 1 ≤ K :=
  L.isLocalRiemannianIsometry_flatQuotientMk.isKQuasiregularlyElliptic_iff o

namespace FlatTorus

/-- The flat torus `ℝⁿ / ℤⁿ` is `K`-quasiregularly elliptic exactly when `1 ≤ K`, for each of its
orientations. -/
theorem isKQuasiregularlyElliptic_iff (o : Manifold.Orientation 𝓘(ℝ, ℝ^n) (FlatTorus n) (Fin n)) :
    IsKQuasiregularlyElliptic o K ↔ 1 ≤ K :=
  isLocalRiemannianIsometry_mk.isKQuasiregularlyElliptic_iff o

/-- The projection `ℝⁿ → ℝⁿ / ℤⁿ` is `1`-quasiregular for the standard orientations. -/
theorem isKQuasiregularMap_mk :
    IsKQuasiregularMap (euclideanSpace n) (orientation n) 1 (mk : (ℝ^n) → FlatTorus n) := by
  have := isContinuousRiemannianBundle_euclideanSpace n
  exact isLocalRiemannianIsometry_mk.isKQuasiregularMap_one isOrientationPreservingAt_mk

/-- The projection `ℝⁿ → ℝⁿ / ℤⁿ` has outer distortion one. -/
@[simp]
theorem outerDistortion_mk :
    (euclideanSpace n).outerDistortion (orientation n) (mk : (ℝ^n) → FlatTorus n) = 1 :=
  le_antisymm (by simpa using
    isKQuasiregularMap_iff_outerDistortion_le_ofReal.1 (isKQuasiregularMap_mk (n := n)))
    one_le_outerDistortion

omit [NeZero n] in
/-- The projection `ℝⁿ → ℝⁿ / ℤⁿ` has oriented Jacobian one at every point. -/
theorem orientedJacobian_mfderiv_mk (x : ℝ^n) :
    letI := (euclideanSpace n).fact_finrank_tangentSpace x
    letI := (orientation n).fact_finrank_tangentSpace (mk x)
    ((euclideanSpace n).orientationAt x).orientedJacobian ((orientation n).orientationAt (mk x))
      (mfderiv 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) mk x).toLinearMap = 1 := by
  let := (euclideanSpace n).fact_finrank_tangentSpace x
  let := (orientation n).fact_finrank_tangentSpace (mk x)
  obtain ⟨e, he⟩ := (isLocalRiemannianIsometry_mk (n := n)).exists_linearIsometryEquiv_eq_mfderiv x
  have he' : (mfderiv 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) mk x).toLinearMap = e.toLinearIsometry.toLinearMap :=
    LinearMap.ext fun v ↦ (he v).symm
  have hpos := isOrientationPreservingAt_iff_orientedJacobian_pos.1
    (isOrientationPreservingAt_mk x)
  rw [he'] at hpos ⊢
  exact (abs_of_pos hpos).symm.trans
    (_root_.Orientation.abs_orientedJacobian_linearIsometry _ _ e.toLinearIsometry)

end FlatTorus

end TauCeti
