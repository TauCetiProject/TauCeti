/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.SMul.Isometric
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Orbit spaces of Euclidean space

Let a group `Γ` act by isometries on a real inner product space `E`. Every isometry of `E` onto
itself is affine by the Mazur–Ulam theorem, so the action is smooth
(`TauCeti.instContMDiffConstSMulOfIsIsometricSMul`) and its differentials preserve the inner
product. If the action is free and properly discontinuous, the Euclidean metric therefore descends
to the orbit space `E ⧸ Γ` (`TauCeti.EuclideanOrbitSpace.metric`), and the orbit projection is a
local Riemannian isometry (`TauCeti.EuclideanOrbitSpace.isLocalRiemannianIsometry_mk`).

The quotient of `E` by the translations in a discrete subgroup, such as a flat torus, is treated in
`TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Lattice`.

## Main definitions

* `TauCeti.EuclideanOrbitSpace.metric Γ`: the Euclidean metric on the orbit space of a free,
  properly discontinuous action by isometries.

## Main results

* `TauCeti.EuclideanOrbitSpace.metric_inner_mfderiv`: the orbit projection carries the inner product
  to this metric.
* `TauCeti.EuclideanOrbitSpace.isLocalRiemannianIsometry_mk`: the orbit projection is a local
  Riemannian isometry.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (quotients by isometric group actions).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.EuclideanOrbitSpace

variable (Γ : Type*) {E : Type*} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MulAction Γ E] [IsIsometricSMul Γ E]

variable {Γ} in
/-- The differentials of a group action by isometries preserve the inner product. -/
theorem inner_mfderiv_smul (γ : Γ) (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    ((riemannianMetricVectorSpace E).ofLE (m := ∞) le_top).inner (γ • x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (γ • ·) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (γ • ·) x w) =
      ((riemannianMetricVectorSpace E).ofLE (m := ∞) le_top).inner x v w := by
  let f : E ≃ᵃⁱ[ℝ] E := (IsometryEquiv.constSMul γ : E ≃ᵢ E).toRealAffineIsometryEquiv
  have hf (x : E) : f x = γ • x := by simp [f]
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (γ • ·) x =
      (f.linearIsometryEquiv.toContinuousLinearEquiv : E →L[ℝ] E) := by
    rw [← funext hf]
    exact f.hasFDerivAt.hasMFDerivAt.mfderiv
  rw [h, ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner,
    riemannianMetricVectorSpace_inner]
  exact f.linearIsometryEquiv.inner_map_map v w

variable [ProperlyDiscontinuousSMul Γ E] [IsCancelSMul Γ E] [FiniteDimensional ℝ E]

variable (E) in
/-- The Euclidean metric on the orbit space of a free, properly discontinuous action of `Γ` on `E`
by isometries. -/
def metric : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
    (fun x : MulAction.orbitRel.Quotient Γ E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  ((riemannianMetricVectorSpace E).ofLE le_top).quotient inner_mfderiv_smul

/-- The inner product of the images of two tangent vectors of `E` under the differential of the
orbit projection is their inner product in `E`. -/
@[simp]
theorem metric_inner_mfderiv (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (metric Γ E).inner (Quotient.mk _ x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ E)) x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ E)) x w) =
      ⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w⟫_ℝ := by
  rw [metric, ContMDiffRiemannianMetric.quotient_inner_mfderiv,
    ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner]

variable (E) in
/-- The projection from `E` to its orbit space with the Euclidean metric. -/
def mk (x : E) : WithMetric (metric Γ E) :=
  WithMetric.toWithMetric _ (Quotient.mk (MulAction.orbitRel Γ E) x)

theorem mk_eq_comp :
    mk Γ E = WithMetric.toWithMetric (metric Γ E) ∘ Quotient.mk (MulAction.orbitRel Γ E) :=
  (rfl)

@[simp]
theorem ofWithMetric_mk (x : E) :
    WithMetric.ofWithMetric (mk Γ E x) = Quotient.mk (MulAction.orbitRel Γ E) x :=
  (rfl)

theorem mk_surjective : Function.Surjective (mk Γ E) := by
  rintro ⟨x⟩
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective x
  exact ⟨y, rfl⟩

/-- Two points of `E` have the same image in the orbit space exactly when they lie in one orbit. -/
theorem mk_eq_mk_iff {x y : E} : mk Γ E x = mk Γ E y ↔ x ∈ MulAction.orbit Γ y := by
  rw [mk, mk, WithMetric.toWithMetric_inj]
  exact Quotient.eq.trans MulAction.orbitRel_apply

/-- The projection from `E` to its orbit space is a local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_mk :
    IsLocalRiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E) (mk Γ E) := by
  let : RiemannianBundle (fun x : MulAction.orbitRel.Quotient Γ E ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨(metric Γ E).toRiemannianMetric⟩
  have hd : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Quotient.mk (MulAction.orbitRel Γ E)) :=
    isLocalDiffeomorph_quotientMk
  have h : IsLocalRiemannianIsometry (N := MulAction.orbitRel.Quotient Γ E) 𝓘(ℝ, E) 𝓘(ℝ, E)
      (Quotient.mk (MulAction.orbitRel Γ E)) := by
    refine ⟨hd.contMDiff, hd.isInvertible_mfderiv (by simp), fun x v w ↦ ?_⟩
    exact (metric_inner_mfderiv Γ x v w).trans (Manifold.inner_tangentSpace_vectorSpace v w).symm
  rw [mk_eq_comp]
  simpa only [WithMetric.coe_riemannianIsometry_symm] using
    (WithMetric.riemannianIsometry (metric Γ E)).symm.isLocalRiemannianIsometry.comp h

end TauCeti.EuclideanOrbitSpace
