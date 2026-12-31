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
public import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Covering.Quotient
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean

/-!
# Orbit spaces of Euclidean space

Let a group `Γ` act by isometries on a real inner product space `E`. Every isometry of `E` onto
itself is affine by the Mazur–Ulam theorem, so the action is smooth
(`TauCeti.instContMDiffConstSMulOfIsIsometricSMul`) and its differentials preserve the inner
product (`TauCeti.inner_mfderiv_smul_of_isIsometricSMul`). If the action is free and properly
discontinuous, the Euclidean metric therefore descends to the orbit space `E ⧸ Γ`
(`TauCeti.EuclideanOrbitSpace`), and the orbit projection is a local Riemannian isometry
(`TauCeti.EuclideanOrbitSpace.isLocalRiemannianIsometry_mk`).

Each declaration has a version for actions of additive groups, in the namespace
`TauCeti.EuclideanAddOrbitSpace`. The quotient of `E` by the translations in a discrete subgroup,
such as a flat torus, is an instance of it, treated in
`TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Lattice`. Orientations of the orbit space are in
`TauCeti.Geometry.Manifold.Riemannian.EuclideanOrbitSpace.Orientation`.

## Main definitions

* `TauCeti.EuclideanOrbitSpace.metric Γ`: the Euclidean metric on the orbit space of a free,
  properly discontinuous action by isometries.
* `TauCeti.EuclideanOrbitSpace Γ E`: the orbit space with this metric.
* `TauCeti.EuclideanOrbitSpace.mk Γ E`: the projection from `E` to the orbit space with this metric.

## Main results

* `TauCeti.EuclideanOrbitSpace.metric_inner_mfderiv`: the orbit projection carries the inner product
  to this metric.
* `TauCeti.EuclideanOrbitSpace.metric_inner_quotientMk`: in the charts of the orbit space, this
  metric is the inner product of `E`.
* `TauCeti.EuclideanOrbitSpace.mk_eq_mk_iff`, `TauCeti.EuclideanOrbitSpace.mk_smul`: the fibres of
  the orbit projection are the orbits.
* `TauCeti.EuclideanOrbitSpace.isCoveringMap_mk`,
  `TauCeti.EuclideanOrbitSpace.isLocalDiffeomorph_mk`: the orbit projection is a covering map and a
  local diffeomorphism.
* `TauCeti.EuclideanOrbitSpace.contMDiff_mk`, `TauCeti.EuclideanOrbitSpace.continuous_mk`: the
  orbit projection is smooth and continuous.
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

namespace TauCeti

variable (Γ : Type*) {E : Type*} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MulAction Γ E] [IsIsometricSMul Γ E]

variable [ProperlyDiscontinuousSMul Γ E] [IsCancelSMul Γ E] [FiniteDimensional ℝ E]

namespace EuclideanOrbitSpace

variable (E) in
/-- The Euclidean metric on the orbit space of a free, properly discontinuous action of `Γ` on `E`
by isometries. -/
@[to_additive EuclideanAddOrbitSpace.metric /-- The Euclidean metric on the orbit space of a free,
properly discontinuous additive action of `Γ` on `E` by isometries. -/]
def metric : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
    (fun x : MulAction.orbitRel.Quotient Γ E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  ((riemannianMetricVectorSpace E).ofLE le_top).quotient inner_mfderiv_smul_of_isIsometricSMul

end EuclideanOrbitSpace

variable (E) in
/-- The orbit space `E ⧸ Γ` of a free, properly discontinuous action of `Γ` on `E` by isometries,
with the Euclidean metric descended from `E`. The projection from `E` is
`TauCeti.EuclideanOrbitSpace.mk Γ E`. -/
@[to_additive EuclideanAddOrbitSpace /-- The orbit space of a free, properly discontinuous additive
action of `Γ` on `E` by isometries, with the Euclidean metric descended from `E`. The projection
from `E` is `TauCeti.EuclideanAddOrbitSpace.mk Γ E`. -/]
abbrev EuclideanOrbitSpace := WithMetric (EuclideanOrbitSpace.metric Γ E)

namespace EuclideanOrbitSpace

/-- The inner product of the images of two tangent vectors of `E` under the differential of the
orbit projection is their inner product in `E`. This is a `simp↓` lemma, since for translations by a
submodule `simp` rewrites the differential itself to the identity
(`Submodule.mfderiv_orbitRelQuotient_mk`). -/
@[to_additive (attr := simp↓) /-- The inner product of the images of two tangent vectors of `E`
under the differential of the additive orbit projection is their inner product in `E`. -/]
theorem metric_inner_mfderiv (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (metric Γ E).inner (Quotient.mk _ x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ E)) x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ E)) x w) =
      ⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w⟫_ℝ := by
  rw [metric, ContMDiffRiemannianMetric.quotient_inner_mfderiv,
    ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner]

/-- Read in the charts of the orbit space, whose tangent spaces are `E`, the metric is the inner
product of `E`. This is not a `simp` lemma, since it would rewrite the left side of
`TauCeti.EuclideanOrbitSpace.metric_inner_mfderiv`. -/
@[to_additive EuclideanAddOrbitSpace.metric_inner_addQuotientMk /-- Read in the charts of the
additive orbit space, whose tangent spaces are `E`, the metric is the inner product of `E`. -/]
theorem metric_inner_quotientMk (x v w : E) :
    (metric Γ E).inner (Quotient.mk (MulAction.orbitRel Γ E) x) v w = ⟪v, w⟫_ℝ := by
  generalize Quotient.mk (MulAction.orbitRel Γ E) x = y
  have h := metric_inner_mfderiv Γ (chartAt E y y) v w
  rw [mfderiv_quotientMk_chartAt_self, quotientMk_chartAt_self] at h
  -- `h` is the goal up to two identity maps: `ContinuousLinearMap.id ℝ E` on the left, and on the
  -- right `NormedSpace.fromTangentSpace`, the identification of a tangent space of `E` with `E`.
  -- Both unfold to the identity of `E`. Rewriting with their `apply` lemmas fails, because `v` and
  -- `w` are typed as vectors of `E` rather than as tangent vectors.
  exact h

variable (E) in
/-- The projection from `E` to its orbit space with the Euclidean metric. -/
@[to_additive /-- The projection from `E` to its additive orbit space with the Euclidean metric. -/]
def mk (x : E) : EuclideanOrbitSpace Γ E :=
  WithMetric.toWithMetric _ (Quotient.mk (MulAction.orbitRel Γ E) x)

/-- The projection is the orbit projection followed by the inclusion into the copy of the orbit
space carrying the Euclidean metric. -/
@[to_additive /-- The projection is the additive orbit projection followed by the inclusion into the
copy of the orbit space carrying the Euclidean metric. -/]
theorem mk_eq_comp :
    mk Γ E = WithMetric.toWithMetric (metric Γ E) ∘ Quotient.mk (MulAction.orbitRel Γ E) :=
  (rfl)

/-- Forgetting the metric recovers the orbit projection. -/
@[to_additive (attr := simp) /-- Forgetting the metric recovers the additive orbit projection. -/]
theorem ofWithMetric_mk (x : E) :
    WithMetric.ofWithMetric (mk Γ E x) = Quotient.mk (MulAction.orbitRel Γ E) x :=
  (rfl)

/-- Every point of the orbit space is the image of a point of `E`. -/
@[to_additive /-- Every point of the additive orbit space is the image of a point of `E`. -/]
theorem mk_surjective : Function.Surjective (mk Γ E) := by
  rintro ⟨x⟩
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective x
  exact ⟨y, rfl⟩

/-- Two points of `E` have the same image in the orbit space exactly when they lie in one orbit. -/
@[to_additive (attr := simp) /-- Two points of `E` have the same image in the additive orbit space
exactly when they lie in one orbit. -/]
theorem mk_eq_mk_iff {x y : E} : mk Γ E x = mk Γ E y ↔ x ∈ MulAction.orbit Γ y := by
  rw [mk, mk, WithMetric.toWithMetric_inj]
  exact Quotient.eq.trans MulAction.orbitRel_apply

/-- The projection from `E` to its orbit space is invariant under the action. -/
@[to_additive (attr := simp) /-- The projection from `E` to its additive orbit space is invariant
under the action. -/]
theorem mk_smul (γ : Γ) (x : E) : mk Γ E (γ • x) = mk Γ E x :=
  (mk_eq_mk_iff Γ).2 (MulAction.mem_orbit x γ)

/-- The projection from `E` to its orbit space is a covering map. -/
@[to_additive /-- The projection from `E` to its additive orbit space is a covering map. -/]
theorem isCoveringMap_mk : IsCoveringMap (mk Γ E) := by
  rw [mk_eq_comp, ← WithMetric.coe_homeomorph_symm]
  exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ)
    (E := E)).isCoveringMap.homeomorph_comp _

/-- The projection from `E` to its orbit space is a local diffeomorphism of every order. -/
@[to_additive /-- The projection from `E` to its additive orbit space is a local diffeomorphism of
every order. -/]
theorem isLocalDiffeomorph_mk {k : ℕ∞ω} : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) k (mk Γ E) := by
  rw [mk_eq_comp, ← WithMetric.coe_diffeomorph_symm (g := metric Γ E) k]
  intro x
  exact (isLocalDiffeomorph_quotientMk x).comp 𝓘(ℝ, E) (EuclideanOrbitSpace Γ E)
    ((WithMetric.diffeomorph (metric Γ E) k).symm.isLocalDiffeomorph _)

/-- The projection from `E` to its orbit space is smooth of every order. -/
@[to_additive /-- The projection from `E` to its additive orbit space is smooth of every order. -/]
theorem contMDiff_mk {k : ℕ∞ω} : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) k (mk Γ E) :=
  (isLocalDiffeomorph_mk Γ).contMDiff

/-- The projection from `E` to its orbit space is continuous. -/
@[to_additive /-- The projection from `E` to its additive orbit space is continuous. -/]
theorem continuous_mk : Continuous (mk Γ E) :=
  (contMDiff_mk Γ (k := 0)).continuous

/-- With the Euclidean metric installed on the orbit space, the orbit projection is a local
Riemannian isometry. -/
@[to_additive EuclideanAddOrbitSpace.isLocalRiemannianIsometry_addQuotientMk /-- With the Euclidean
metric installed on the additive orbit space, the orbit projection is a local Riemannian isometry.
-/]
theorem isLocalRiemannianIsometry_quotientMk :
    letI : RiemannianBundle
        (fun x : MulAction.orbitRel.Quotient Γ E ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨(metric Γ E).toRiemannianMetric⟩
    IsLocalRiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ E)) := by
  -- `isLocalRiemannianIsometry_quotient` installs the Euclidean metric as the `RiemannianBundle`
  -- of `E`; Mathlib's standard instance is defined as this metric, which the rewrite records.
  have h := ContMDiffRiemannianMetric.isLocalRiemannianIsometry_quotient
    ((riemannianMetricVectorSpace E).ofLE (m := ∞) le_top)
    (inner_mfderiv_smul_of_isIsometricSMul (Γ := Γ))
  rwa [show @Eq (RiemannianBundle (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x))
      ⟨((riemannianMetricVectorSpace E).ofLE (m := ∞) le_top).toRiemannianMetric⟩ inferInstance from
    congrArg RiemannianBundle.mk (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _)] at h

/-- The projection from `E` to its orbit space is a local Riemannian isometry. -/
@[to_additive /-- The projection from `E` to its additive orbit space is a local Riemannian
isometry. -/]
theorem isLocalRiemannianIsometry_mk :
    IsLocalRiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E) (mk Γ E) := by
  let : RiemannianBundle (fun x : MulAction.orbitRel.Quotient Γ E ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨(metric Γ E).toRiemannianMetric⟩
  rw [mk_eq_comp]
  simpa only [WithMetric.coe_riemannianIsometry_symm] using
    (WithMetric.riemannianIsometry (metric Γ E)).symm.isLocalRiemannianIsometry.comp
      (isLocalRiemannianIsometry_quotientMk Γ)

end EuclideanOrbitSpace

end TauCeti
