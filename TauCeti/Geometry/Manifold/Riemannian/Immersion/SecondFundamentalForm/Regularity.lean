/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Projection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Regularity of the second fundamental form, the normal connection and the shape operator

Along an immersion that is `C^{k+2}`, the second fundamental form of a `C^k` field and a
`C^{k+1}` field is a `C^k` field along the map
(`TauCeti.contMDiffAt_immersionSecondFundamentalForm`). At a point where the map has injective
differential, the normal connection and the shape operator of a `C^{k+1}` field along the map in
the direction of a `C^k` field are `C^k` (`TauCeti.contMDiffAt_immersionNormalConnection`,
`TauCeti.contMDiffAt_immersionShapeOperator`). These statements include boundary and corner
points of the source.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 8.
-/

public section

open Bundle ContinuousLinearMap CovariantDerivative Manifold
open TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

variable
  {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

section Regularity

variable [IsManifold J ∞ N] [T2Space N] {k : ℕ∞ω} [ENat.LEInfty k]
  [IsContMDiffRiemannianBundle J k F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (TangentSpace J : N → Type _)} [ContMDiffCovariantDerivative cov k]
  {f : M → N} {x : M}

/-- **The normal connection is `C^k`**: at a point where `f` has injective differential,
`∇^⊥_X ν` is a `C^k` field along `f` for a `C^{k+1}` field `ν` along `f` and a `C^k` field `X`,
a `C^k` covariant derivative and a `C^k` metric on `N`. This includes boundary and corner points
of the source. -/
theorem contMDiffAt_immersionNormalConnection
    (hinj : Function.Injective (mfderiv I J f x)) {ν : Π y : M, TangentSpace J (f y)}
    (hν : ContMDiffAt I J.tangent (k + 1) (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    {X : Π y : M, TangentSpace I y} (hX : CMDiffAt k (T% X) x) :
    ContMDiffAt I J.tangent k
      (fun y ↦ TotalSpace.mk' F (f y) (immersionNormalConnection cov f ν X y)) x := by
  have hf : ContMDiffAt I J (k + 1) f x := (contMDiffAt_proj (TangentSpace J)).comp x hν
  simpa only [immersionNormalConnection_def, orthogonalNormalSpace_def] using
    hf.starProjection_orthogonal_range_mfderiv_apply le_rfl hinj
      (cov.contMDiffAt_alongMap_apply hν hX)

/-- **The second fundamental form is `C^k`**: at a point where `f` is `C^{k+2}` with injective
differential, `B(X, Y)` is a `C^k` field along `f` for a `C^k` field `X` and a `C^{k+1}` field `Y`,
a `C^k` covariant derivative and a `C^k` metric on `N`. This includes boundary and corner points
of the source. -/
theorem contMDiffAt_immersionSecondFundamentalForm (hf : ContMDiffAt I J (k + 1 + 1) f x)
    (hinj : Function.Injective (mfderiv I J f x)) {X Y : Π y : M, TangentSpace I y}
    (hX : CMDiffAt k (T% X) x) (hY : CMDiffAt (k + 1) (T% Y) x) :
    ContMDiffAt I J.tangent k
      (fun y ↦ TotalSpace.mk' F (f y) (immersionSecondFundamentalForm cov f X Y y)) x := by
  have hdf : ContMDiffAt I J.tangent (k + 1)
      (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (Y y))) x := by
    simpa only [id_eq] using hf.mfderiv_apply_sectionAlong (b := id) hY le_rfl
  simpa only [immersionSecondFundamentalForm_def, immersionNormalConnection_def] using
    contMDiffAt_immersionNormalConnection (cov := cov) hinj hdf hX

/-- **The shape operator is `C^k`**: at a point where `f` has injective differential, `A_ν X` is
a `C^k` field along `f` for a `C^{k+1}` field `ν` along `f` and a `C^k` field `X`, a `C^k`
covariant derivative and a `C^k` metric on `N`. This includes boundary and corner points of the
source. -/
theorem contMDiffAt_immersionShapeOperator
    (hinj : Function.Injective (mfderiv I J f x)) {ν : Π y : M, TangentSpace J (f y)}
    (hν : ContMDiffAt I J.tangent (k + 1) (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
    {X : Π y : M, TangentSpace I y} (hX : CMDiffAt k (T% X) x) :
    ContMDiffAt I J.tangent k
      (fun y ↦ TotalSpace.mk' F (f y) (immersionShapeOperator cov f ν X y)) x := by
  simpa only [immersionShapeOperator_eq_immersionNormalConnection_sub] using
    ContMDiffAt.sub_sectionAlong (contMDiffAt_immersionNormalConnection (cov := cov) hinj hν hX)
      (cov.contMDiffAt_alongMap_apply hν hX)

end Regularity

end TauCeti
