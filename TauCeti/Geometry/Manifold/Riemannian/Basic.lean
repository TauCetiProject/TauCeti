/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Basic Riemannian bundle constructions

This file provides conversions between Mathlib's Riemannian bundle classes and bundled
Riemannian metrics, and records that the Riemannian norm of the differential of a `C¹` map
depends continuously on both the base point and the tangent vector. It also gives a
differentiability criterion for maps whose tangent maps preserve inner products.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle`: package the metric of a
  `C^n` Riemannian bundle.
* `Bundle.ContMDiffRiemannianMetric.InducesRiemannianDistance`: express that a smooth metric
  induces the ambient Riemannian distance.
* `Bundle.ContMDiffRiemannianMetric.ext`: smooth Riemannian metrics with the same fibrewise inner
  products are equal.
* `Bundle.ContMDiffRiemannianMetric.InducesRiemannianDistance.toIsRiemannianManifold`: a metric
  that induces the Riemannian distance makes the manifold a Riemannian manifold once its metric
  bundle is installed.
* `Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner`: the packaged metric is
  the bundle's inner product.
* `Bundle.ContMDiffRiemannianMetric.ofInnerProductSpace`: package the inner products of the
  fibres of a `C^n` Riemannian bundle, rather than those of a `RiemannianBundle` instance, as a
  `C^n` Riemannian metric; `Bundle.ContMDiffRiemannianMetric.ofInnerProductSpace_inner` says it is
  the fibre inner product.
* `Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofIsContMDiffRiemannianBundle`: forgetting
  regularity after packaging recovers the bundle's metric.
* `Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle`: conversely, installing a metric as the
  `RiemannianBundle` instance makes its inner product the fiber inner product.
* `Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_eq`: installing a metric as the
  `RiemannianBundle` instance and packaging it back recovers the metric.
* `Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero`: view a continuous Riemannian bundle as
  a `C^0` Riemannian bundle.
* `IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle`: conversely, view a `C^n`
  Riemannian bundle as a continuous Riemannian bundle.
* `IsContMDiffRiemannianBundle.of_discreteTopology`: over a discrete base, inner products on the
  fibres always form a `C^n` Riemannian bundle.
* `IsContMDiffRiemannianBundle.tangentOneOfInfty`, `IsContMDiffRiemannianBundle.tangentTwoOfInfty`:
  a smooth metric on the tangent bundle is of class `C¹` and `C²`.
* `IsContMDiffRiemannianBundle.vectorSpace`,
  `TauCeti.instIsContinuousRiemannianBundleInnerProductSpace`: the standard metric of an inner
  product space is analytic, in particular continuous.
* `TauCeti.injective_mfderiv_of_inner_mfderiv`, `TauCeti.mdifferentiableAt_of_inner_mfderiv`: a
  map whose tangent map preserves the inner products has injective tangent map and is
  differentiable.
* `TauCeti.subsingleton_tangentSpace_of_inner_mfderiv_of_eventuallyEq_const`: a map which is
  locally constant at `x` and whose tangent map preserves the inner products has a trivial tangent
  space at `x`.
* `TauCeti.exists_linearIsometryEquiv_eq_mfderiv_of_isInvertible`: an invertible differential
  preserving the inner products is a linear isometric equivalence of tangent spaces.
* `ContMDiffOn.continuousOn_norm_mfderiv_apply`: the norm `‖df_z ξ‖` is jointly continuous
  in `z` and `ξ` on an open domain.
* `ContMDiffOn.continuousOn_norm_mfderiv`: for a `C¹` map `f` from an open subset of a normed space
  to a Riemannian manifold, `z ↦ ‖df_z ξ‖` is continuous.
* `ContMDiff.isClosed_setOf_norm_mfderiv_le`: for a `C¹` map `f` between manifolds whose tangent
  spaces carry continuous Riemannian metrics, the tangent vectors `v` with `‖df v‖ ≤ c‖v‖` form a
  closed subset of the tangent bundle.
* `ContMDiffOn.contDiffOn_inner_mfderiv`: for a `C^(m+1)` map `f` from an open subset of a normed
  space to a `C^m` Riemannian manifold, `z ↦ ⟪df_z ξ, df_z η⟫` is `C^m`.
* `TauCeti.fromTangentSpaceₗᵢ x`: the identification of a tangent space of a real inner product
  space with the space itself, as a linear isometry for the standard Riemannian metric. It
  evaluates as `NormedSpace.fromTangentSpace x` (`TauCeti.fromTangentSpaceₗᵢ_apply`), and its
  underlying linear equivalence is the identity (`TauCeti.fromTangentSpaceₗᵢ_toLinearEquiv`), so
  conjugation by it is the identity (`TauCeti.conjStarAlgEquiv_fromTangentSpaceₗᵢ`).
* `TauCeti.inner_tangentSpace_congr` and `TauCeti.norm_tangentSpace_congr`: inner products and
  norms of vectors in the tangent spaces at two equal points agree.
* `TauCeti.mfderiv_mem_ball_of_apply_eq_self`: if `f` fixes `p` and its differential at `p`
  preserves the metric there, it maps every ball around the origin of `T_p M` into itself.
* `TauCeti.Manifold.inner_tangentSpace_vectorSpace` and
  `TauCeti.Manifold.inner_mfderiv_eq_inner_mvfderiv`: the canonical identification of a tangent
  space of a real inner-product space with the model space preserves inner products, and rewrites
  inner products of `mfderiv` into `mvfderiv`.
* `TauCeti.Manifold.norm_mvfderiv_eq_norm_mfderiv`: for a map into an inner product space, the
  differentials `mvfderiv` and `mfderiv` have the same operator norm.
* `TauCeti.Manifold.fromTangentSpace_normalize`: the same identification commutes with
  normalizing a vector.
* `ContinuousLinearMap.norm_mfderiv_iterate_apply`: for a continuous linear map `A` of a real
  inner product space, the norm of the derivative of `Aⁿ` applied to a tangent vector is the norm
  of `Aⁿ` applied to that vector.
-/

public section

open Bundle Manifold
open scoped Bundle ContDiff Manifold

noncomputable section

/-- The bundled metric of a real inner product space has the canonical tangent-bundle metric
as its underlying Riemannian metric. -/
theorem TauCeti.toRiemannianMetric_riemannianMetricVectorSpace
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    (riemannianMetricVectorSpace F).toRiemannianMetric =
      RiemannianBundle.g (E := fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) := (rfl)

/-- The native tangent-space metric on a real inner product space has the same inner products
as its standard bundled Riemannian metric. -/
theorem TauCeti.riemannianBundle_g_inner_vectorSpace
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    (RiemannianBundle.g (E := fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)).inner =
      (riemannianMetricVectorSpace F).inner :=
  congrArg RiemannianMetric.inner (TauCeti.toRiemannianMetric_riemannianMetricVectorSpace F).symm

namespace Bundle.ContMDiffRiemannianMetric

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, TopologicalSpace (V b)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousConstSMul ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

omit [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousConstSMul ℝ (V b)] in
/-- Smooth Riemannian metrics are equal when all their fibrewise inner products agree. -/
@[ext]
theorem ext {g h : ContMDiffRiemannianMetric IB n F V}
    (heq : ∀ x v w, g.inner x v w = h.inner x v w) : g = h := by
  cases g with
  | mk ginner gsymm gpos gisVonNBounded gcontMDiff =>
    cases h with
    | mk hinner hsymm hpos hisVonNBounded hcontMDiff =>
      congr 1
      funext x
      ext v w
      exact heq x v w

/-- Package the metric of a `C^n` Riemannian bundle as a `C^n` Riemannian metric. -/
noncomputable def ofIsContMDiffRiemannianBundle
    [RiemannianBundle V] [IsContMDiffRiemannianBundle IB n F V] :
    ContMDiffRiemannianMetric IB n F V where
  inner := RiemannianBundle.g.inner
  symm := RiemannianBundle.g.symm
  pos := RiemannianBundle.g.pos
  isVonNBounded := RiemannianBundle.g.isVonNBounded
  contMDiff := by
    obtain ⟨g, hg, hinner⟩ :=
      IsContMDiffRiemannianBundle.exists_contMDiff (IB := IB) (n := n) (F := F) (E := V)
    convert hg using 1
    funext x
    congr 1
    ext v w
    exact hinner x v w

/-- The Riemannian metric packaged from a `C^n` Riemannian bundle is its inner product. -/
@[simp]
theorem ofIsContMDiffRiemannianBundle_inner
    [RiemannianBundle V] [IsContMDiffRiemannianBundle IB n F V]
    (x : B) (v w : V x) :
    (ofIsContMDiffRiemannianBundle (IB := IB) (n := n) (F := F) (V := V)).inner x v w =
      RiemannianBundle.g.inner x v w := by
  rfl

/-- The bundled metric recovered from a Riemannian bundle agrees with the ambient fibre
inner product. -/
theorem ofIsContMDiffRiemannianBundle_inner_eq_inner
    [RiemannianBundle V] [IsContMDiffRiemannianBundle IB n F V]
    (x : B) (v w : V x) :
    (ofIsContMDiffRiemannianBundle (IB := IB) (n := n) (F := F) (V := V)).inner x v w =
      Inner.inner ℝ v w :=
  (ofIsContMDiffRiemannianBundle_inner x v w).trans (by
    -- The fibre inner-product instance is induced by the bundle metric.
    rfl)

/-- Forgetting regularity after packaging a Riemannian bundle recovers its metric. -/
@[simp]
theorem toRiemannianMetric_ofIsContMDiffRiemannianBundle
    [RiemannianBundle V] [IsContMDiffRiemannianBundle IB n F V] :
    (ofIsContMDiffRiemannianBundle (IB := IB) (n := n) (F := F) (V := V)).toRiemannianMetric =
      RiemannianBundle.g := (rfl)

/-- Once a `C^n` Riemannian metric `g` is installed as the `RiemannianBundle` instance, the inner
product of each fiber is `g.inner`. -/
theorem inner_riemannianBundle (g : ContMDiffRiemannianMetric IB n F V) (x : B) (v w : V x) :
    letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
    Inner.inner ℝ v w = g.inner x v w := by
  rfl

/-- Installing a `C^n` Riemannian metric `g` as the `RiemannianBundle` instance and packaging the
metric of the bundle back as a `C^n` Riemannian metric gives `g`. -/
theorem ofIsContMDiffRiemannianBundle_eq (g : ContMDiffRiemannianMetric IB n F V) :
    letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
    ofIsContMDiffRiemannianBundle (IB := IB) (n := n) (F := F) (V := V) = g :=
  letI : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  ext fun x v w ↦
    (ofIsContMDiffRiemannianBundle_inner x v w).trans (inner_riemannianBundle g x v w)

end Bundle.ContMDiffRiemannianMetric

namespace Bundle.ContMDiffRiemannianMetric

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable (IB n F V) in
/-- The inner products of the fibres of a `C^n` Riemannian bundle, as a `C^n` Riemannian metric.
Unlike `Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle`, it takes the inner
products from the inner product spaces of the fibres, not from a `RiemannianBundle` instance. -/
def ofInnerProductSpace [IsContMDiffRiemannianBundle IB n F V] :
    ContMDiffRiemannianMetric IB n F V :=
  let h := IsContMDiffRiemannianBundle.exists_contMDiff (IB := IB) (n := n) (F := F) (E := V)
  let hg := fun x ↦
    (ContinuousLinearEquiv.refl ℝ (V x)).mem_setOfPred_symm_pos_isVonNBounded_of_inner
      (g := h.choose x) fun v w ↦ (h.choose_spec.2 x v w).symm
  { inner := h.choose
    symm := fun x ↦ (hg x).1
    pos := fun x ↦ (hg x).2.1
    isVonNBounded := fun x ↦ (hg x).2.2
    contMDiff := h.choose_spec.1 }

/-- The metric `Bundle.ContMDiffRiemannianMetric.ofInnerProductSpace` is the inner product of the
fibres. -/
@[simp]
theorem ofInnerProductSpace_inner [IsContMDiffRiemannianBundle IB n F V] (x : B) (v w : V x) :
    (ofInnerProductSpace IB n F V).inner x v w = Inner.inner ℝ v w :=
  ((IsContMDiffRiemannianBundle.exists_contMDiff (IB := IB) (n := n) (F := F)
    (E := V)).choose_spec.2 x v w).symm

end Bundle.ContMDiffRiemannianMetric

namespace Bundle.IsContinuousRiemannianBundle

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- A continuous Riemannian bundle is a `C^0` Riemannian bundle. This is deliberately a theorem,
not an instance, because Mathlib avoids the corresponding inference path. -/
theorem toIsContMDiffZero [IsContinuousRiemannianBundle F V] :
    IsContMDiffRiemannianBundle IB 0 F V := by
  obtain ⟨g, hg, hinner⟩ := IsContinuousRiemannianBundle.exists_continuous (F := F) (E := V)
  exact ⟨g, contMDiff_zero_iff.mpr hg, hinner⟩

end Bundle.IsContinuousRiemannianBundle

namespace IsContMDiffRiemannianBundle

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- A `C^n` Riemannian bundle is a continuous Riemannian bundle. Like
`Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero`, this is a theorem rather than an instance:
the model `IB` and the smoothness `n` do not appear in its conclusion. -/
theorem toIsContinuousRiemannianBundle [IsContMDiffRiemannianBundle IB n F V] :
    IsContinuousRiemannianBundle F V := by
  obtain ⟨g, hg, hinner⟩ :=
    IsContMDiffRiemannianBundle.exists_contMDiff (IB := IB) (n := n) (F := F) (E := V)
  exact ⟨⟨g, hg.continuous, hinner⟩⟩

/-- Over a discrete base, any inner products on the fibres that induce their topologies form a `C^n`
Riemannian bundle. -/
theorem of_discreteTopology [DiscreteTopology B] : IsContMDiffRiemannianBundle IB n F V :=
  ⟨fun _ ↦ innerSL ℝ, contMDiff_of_discreteTopology, fun _ _ _ ↦ rfl⟩

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [TopologicalSpace (TangentBundle I M)] [FiberBundle E (TangentSpace I : M → Type _)]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]

/-- Local instance passing from a `C¹` tangent metric to a continuous one. -/
local instance toIsContinuousRiemannianBundleTangentOfOne
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- Local instance passing from a smooth tangent metric to a continuous one. -/
local instance toIsContinuousRiemannianBundleTangentOfInfty
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- A smooth Riemannian metric on the tangent bundle is of class `C¹`. This is an instance of
`IsContMDiffRiemannianBundle.of_le`; as a local instance it shortcuts the search for the `C¹` metric
needed by `leviCivitaConnection`, which otherwise exceeds its limit. -/
theorem tangentOneOfInfty [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  of_le (n := ∞) (by exact_mod_cast le_top)

/-- A smooth Riemannian metric on the tangent bundle is of class `C²`. This is an instance of
`IsContMDiffRiemannianBundle.of_le`, for use as a local instance where instance search does not find
it, as on homogeneous spaces. -/
theorem tangentTwoOfInfty [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
  of_le (n := ∞) (by simp)

end Tangent

/-- The standard Riemannian metric of a real inner product space, given by its inner product on
every tangent space (`riemannianMetricVectorSpace`), is analytic, in particular smooth. -/
instance vectorSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ω E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  Bundle.instIsContMDiffRiemannianBundle (riemannianMetricVectorSpace E)

end IsContMDiffRiemannianBundle

/-- The standard metric of a real inner product space is a continuous Riemannian metric. -/
instance TauCeti.instIsContinuousRiemannianBundleInnerProductSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsContinuousRiemannianBundle E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ω)

namespace Bundle.ContMDiffRiemannianMetric

/-- The canonical Riemannian metric on the real line is multiplication of tangent vectors. -/
theorem ofIsContMDiffRiemannianBundle_inner_real {n : ℕ∞ω} (s : ℝ) (a b : TangentSpace 𝓘(ℝ) s) :
    (ofIsContMDiffRiemannianBundle (IB := 𝓘(ℝ)) (n := n) (F := ℝ)
      (V := (TangentSpace 𝓘(ℝ) : ℝ → Type _))).inner s a b = @Mul.mul ℝ _ a b := by
  rw [ofIsContMDiffRiemannianBundle_inner]
  -- The tangent metric of the real line is induced by its usual scalar inner product.
  change @Inner.inner ℝ ℝ _ a b = @Mul.mul ℝ _ a b
  exact Real.inner_apply _ _


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The metric `g` induces the Riemannian distance on `M` through the ambient metric space. -/
def InducesRiemannianDistance
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : Prop :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  IsRiemannianManifold I M

/-- The metric's induced-distance condition yields the corresponding Riemannian-manifold
structure after installing its metric bundle. -/
theorem InducesRiemannianDistance.toIsRiemannianManifold
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h : g.InducesRiemannianDistance (I := I) (M := M)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    IsRiemannianManifold I M := by
  simpa only [InducesRiemannianDistance] using h

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]

/-- A map whose tangent map at `x` preserves the Riemannian inner products has injective tangent
map at `x`. -/
theorem injective_mfderiv_of_inner_mfderiv {Φ : M → N} {x : M}
    (hinner : ∀ v : TangentSpace I x, ⟪mfderiv I I' Φ x v, mfderiv I I' Φ x v⟫_ℝ = ⟪v, v⟫_ℝ) :
    Function.Injective (mfderiv I I' Φ x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have h := hinner v
  rw [hv, inner_zero_left] at h
  exact inner_self_eq_zero (𝕜 := ℝ) (E := TangentSpace I x) |>.1 h.symm

/-- A map whose tangent map at `x` preserves the Riemannian inner products is differentiable at
`x`. -/
theorem mdifferentiableAt_of_inner_mfderiv {Φ : M → N} {x : M}
    (hinner : ∀ v : TangentSpace I x, ⟪mfderiv I I' Φ x v, mfderiv I I' Φ x v⟫_ℝ = ⟪v, v⟫_ℝ) :
    MDifferentiableAt I I' Φ x :=
  mdifferentiableAt_of_mfderiv_injective (injective_mfderiv_of_inner_mfderiv hinner)

/-- A map which is constant near `x` and whose tangent map at `x` preserves the Riemannian inner
products has a trivial tangent space at `x`. -/
theorem subsingleton_tangentSpace_of_inner_mfderiv_of_eventuallyEq_const {Φ : M → N} {x : M}
    {q : N}
    (hinner : ∀ v : TangentSpace I x, ⟪mfderiv I I' Φ x v, mfderiv I I' Φ x v⟫_ℝ = ⟪v, v⟫_ℝ)
    (hΦ : Φ =ᶠ[nhds x] fun _ ↦ q) : Subsingleton (TangentSpace I x) := by
  have h := injective_mfderiv_of_inner_mfderiv hinner
  rw [hΦ.mfderiv_eq, mfderiv_const] at h
  exact ⟨fun _ _ ↦ h rfl⟩

/-- At a point where the differential of `Φ` is invertible and preserves the Riemannian inner
products, it is a linear isometric equivalence of tangent spaces. -/
theorem exists_linearIsometryEquiv_eq_mfderiv_of_isInvertible {Φ : M → N} {x : M}
    (hinv : (mfderiv I I' Φ x).IsInvertible)
    (hinner : ∀ v w : TangentSpace I x, ⟪mfderiv I I' Φ x v, mfderiv I I' Φ x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    ∃ e : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I' (Φ x), ∀ v, e v = mfderiv I I' Φ x v := by
  obtain ⟨A, hA⟩ := hinv
  have hAv : ∀ v, A v = mfderiv I I' Φ x v := fun v ↦ by rw [← hA, ContinuousLinearEquiv.coe_coe]
  refine ⟨LinearEquiv.isometryOfInner A.toLinearEquiv fun v w ↦ ?_, hAv⟩
  simpa only [ContinuousLinearEquiv.coe_toLinearEquiv, hAv] using hinner v w

/-- The standard Riemannian metric of a real inner product space pairs two tangent vectors by the
inner product of the corresponding vectors of the space. -/
@[simp]
theorem riemannianMetricVectorSpace_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : V) (v w : TangentSpace 𝓘(ℝ, V) x) :
    (riemannianMetricVectorSpace V).inner x v w =
      ⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w⟫_ℝ :=
  -- The metric is `innerSL ℝ` on each fibre, and `TangentSpace` is a type synonym for `V` whose
  -- identification `fromTangentSpace` with `V` is the identity.
  rfl

/-- The canonical identification `NormedSpace.fromTangentSpace` of a tangent space of a real inner
product space `F` with `F`, as a linear isometry equivalence for the standard Riemannian metric. -/
noncomputable def fromTangentSpaceₗᵢ {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x : F) : TangentSpace 𝓘(ℝ, F) x ≃ₗᵢ[ℝ] F where
  toLinearEquiv := (NormedSpace.fromTangentSpace x).toLinearEquiv
  norm_map' _ := norm_tangentSpace_vectorSpace.symm

/-- `TauCeti.fromTangentSpaceₗᵢ x` applies `NormedSpace.fromTangentSpace x`. -/
@[simp]
theorem fromTangentSpaceₗᵢ_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    fromTangentSpaceₗᵢ x v = NormedSpace.fromTangentSpace x v :=
  (rfl)

/-- The inverse of `TauCeti.fromTangentSpaceₗᵢ x` applies the inverse of
`NormedSpace.fromTangentSpace x`. -/
@[simp]
theorem fromTangentSpaceₗᵢ_symm_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x : F) (u : F) :
    (fromTangentSpaceₗᵢ x).symm u = (NormedSpace.fromTangentSpace x).symm u :=
  (rfl)

/-- The linear equivalence underlying `TauCeti.fromTangentSpaceₗᵢ x` is the identity of `F`, since
`TangentSpace 𝓘(ℝ, F) x` is a type synonym for `F`. -/
@[simp]
theorem fromTangentSpaceₗᵢ_toLinearEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x : F) :
    (fromTangentSpaceₗᵢ x).toLinearEquiv = LinearEquiv.refl ℝ F :=
  (rfl)

/-- The linear equivalence underlying the inverse of `TauCeti.fromTangentSpaceₗᵢ x` is the identity
of `F`, since `TangentSpace 𝓘(ℝ, F) x` is a type synonym for `F`. Not `@[simp]`: simp first
rewrites the left side by `LinearIsometryEquiv.toLinearEquiv_symm`. -/
theorem fromTangentSpaceₗᵢ_symm_toLinearEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x : F) :
    (fromTangentSpaceₗᵢ x).symm.toLinearEquiv = LinearEquiv.refl ℝ F :=
  (rfl)

/-- Conjugation by `TauCeti.fromTangentSpaceₗᵢ x` does not change an endomorphism of the tangent
space, since `TangentSpace 𝓘(ℝ, F) x` is a type synonym for `F`. -/
@[simp]
theorem conjStarAlgEquiv_fromTangentSpaceₗᵢ {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (x : F)
    (A : TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x) :
    (fromTangentSpaceₗᵢ x).conjStarAlgEquiv A = (A : F →L[ℝ] F) :=
  (rfl)

end TauCeti

section NormMFDeriv

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Riemannian norm of the within-set differential of a `C¹` map is jointly continuous
in the base point and vector on a set with unique derivatives. -/
theorem ContMDiffOn.continuousOn_norm_mfderivWithin_apply
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : F → M} {S : Set F} {n : ℕ∞ω}
    (hf : ContMDiffOn 𝓘(ℝ, F) I n f S) (hn : 1 ≤ n) (hS : UniqueMDiffOn 𝓘(ℝ, F) S) :
    ContinuousOn (fun z : F × F ↦ ‖mfderivWithin 𝓘(ℝ, F) I f S z.1 z.2‖) (S ×ˢ Set.univ) := by
  have hm : Set.MapsTo (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm
      (S ×ˢ Set.univ) (π F (TangentSpace 𝓘(ℝ, F)) ⁻¹' S) :=
    fun _ hz ↦ hz.1
  exact (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp_continuousOn
    ((hf.continuousOn_tangentMapWithin hn hS).comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm.continuous.continuousOn hm)

/-- On a set with unique derivatives, the norm of the within-set differential of a `C¹` map
at a fixed vector depends continuously on the base point. -/
theorem ContMDiffOn.continuousOn_norm_mfderivWithin
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : F → M} {S : Set F} {n : ℕ∞ω}
    (hf : ContMDiffOn 𝓘(ℝ, F) I n f S) (hn : 1 ≤ n) (hS : UniqueMDiffOn 𝓘(ℝ, F) S) (ξ : F) :
    ContinuousOn (fun z ↦ ‖mfderivWithin 𝓘(ℝ, F) I f S z ξ‖) S :=
  (hf.continuousOn_norm_mfderivWithin_apply hn hS).comp
    (continuous_id.prodMk (continuous_const (y := ξ))).continuousOn
    (fun _ hz ↦ ⟨hz, Set.mem_univ _⟩)

/-- The Riemannian norm of the differential of a `C¹` map on an open subset of a normed
space is jointly continuous in the base point and the tangent vector. -/
theorem ContMDiffOn.continuousOn_norm_mfderiv_apply
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : F → M} {U : Set F} {n : ℕ∞ω}
    (hf : ContMDiffOn 𝓘(ℝ, F) I n f U) (hn : 1 ≤ n) (hU : IsOpen U) :
    ContinuousOn (fun z : F × F ↦ ‖mfderiv 𝓘(ℝ, F) I f z.1 z.2‖) (U ×ˢ Set.univ) := by
  refine (hf.continuousOn_norm_mfderivWithin_apply hn hU.uniqueMDiffOn).congr ?_
  intro z hz
  simp only [mfderivWithin_of_mem_nhds (hU.mem_nhds hz.1)]

/-- Let `f` be a `C^n` map, `1 ≤ n`, from an open subset `U` of a real normed space to a manifold
whose tangent spaces carry a continuous Riemannian metric. For each fixed vector `ξ`, the
Riemannian norm of `df_z ξ` depends continuously on `z ∈ U`. -/
theorem ContMDiffOn.continuousOn_norm_mfderiv
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : F → M} {U : Set F} {n : ℕ∞ω}
    (hf : ContMDiffOn 𝓘(ℝ, F) I n f U) (hn : 1 ≤ n) (hU : IsOpen U) (ξ : F) :
    ContinuousOn (fun z ↦ ‖mfderiv 𝓘(ℝ, F) I f z ξ‖) U := by
  refine (hf.continuousOn_norm_mfderivWithin hn hU.uniqueMDiffOn ξ).congr ?_
  intro z hz
  simp only [mfderivWithin_of_mem_nhds (hU.mem_nhds hz)]

/-- For a `C^n` map `f`, `1 ≤ n`, between manifolds whose tangent spaces carry continuous
Riemannian metrics, and a real `c`, the tangent vectors `v` with `‖df v‖ ≤ c‖v‖` form a closed
subset of the tangent bundle. -/
theorem ContMDiff.isClosed_setOf_norm_mfderiv_le
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
    [IsContinuousRiemannianBundle E' (fun y : N ↦ TangentSpace I' y)]
    {f : M → N} {n : ℕ∞ω} (hf : ContMDiff I I' n f) (hn : 1 ≤ n) (c : ℝ) :
    IsClosed {v : TangentBundle I M | ‖mfderiv I I' f v.proj v.snd‖ ≤ c * ‖v.snd‖} :=
  isClosed_le
    ((TauCeti.continuous_norm_bundle E' (fun y : N ↦ TangentSpace I' y)).comp
      (hf.continuous_tangentMap hn))
    (continuous_const.mul (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)))

/-- Let `f` be a `C^n` map from an open subset `U` of a real normed space to a manifold whose
tangent spaces carry a `C^m` Riemannian metric, with `m + 1 ≤ n`. For fixed vectors `ξ` and `η`,
the Riemannian inner product `⟪df_z ξ, df_z η⟫` is a `C^m` function of `z ∈ U`. -/
theorem ContMDiffOn.contDiffOn_inner_mfderiv {f : F → M} {U : Set F} {m n : ℕ∞ω}
    [IsContMDiffRiemannianBundle I m E (fun x : M ↦ TangentSpace I x)]
    (hf : ContMDiffOn 𝓘(ℝ, F) I n f U) (hmn : m + 1 ≤ n) (hU : IsOpen U) (ξ η : F) :
    ContDiffOn ℝ m
      (fun z ↦ inner ℝ (mfderiv 𝓘(ℝ, F) I f z ξ) (mfderiv 𝓘(ℝ, F) I f z η)) U := by
  -- the two lifted directional derivatives `z ↦ (f z, df_z ξ)` are `C^m` into `TM`, and the
  -- Riemannian inner product of two `C^m` sections over the same base map is `C^m`
  rw [← contMDiffOn_iff_contDiffOn]
  exact ContMDiffOn.inner_bundle (hf.contMDiffOn_totalSpaceMk_mfderiv_apply hmn hU ξ)
    (hf.contMDiffOn_totalSpaceMk_mfderiv_apply hmn hU η)

end NormMFDeriv

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The inner products of two vectors in the tangent spaces at two equal points agree. Both
tangent spaces are the model space, so the vectors are compared there. -/
theorem inner_tangentSpace_congr {q p : M} (h : q = p) {u w : TangentSpace I q}
    {u' w' : TangentSpace I p} (hu : (u : E) = u') (hw : (w : E) = w') :
    inner ℝ u w = inner ℝ u' w' := by
  subst h hu hw
  rfl

/-- The norms of a vector in the tangent spaces at two equal points agree. Both tangent spaces
are the model space, so the vectors are compared there. -/
theorem norm_tangentSpace_congr {q p : M} (h : q = p) {w : TangentSpace I q}
    {v : TangentSpace I p} (hw : (w : E) = v) : ‖w‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_tangentSpace_congr h hw hw]

/-- Normalization of equal model vectors at equal base points gives equal model vectors.
The metric used to normalize each vector is the metric at its base point. -/
theorem normalize_tangentSpace_congr {p q : M} (hp : p = q)
    {v : TangentSpace I p} {w : TangentSpace I q} (hv : (v : E) = w) :
    (NormedSpace.normalize (V := TangentSpace I p) v : E) =
      NormedSpace.normalize (V := TangentSpace I q) w := by
  subst hp hv
  rfl

/-- **Ball stability at a fixed point.** If `f` fixes `p` and its differential at `p` preserves
the metric there, that differential maps every ball around the origin of `T_p M` into itself. -/
theorem mfderiv_mem_ball_of_apply_eq_self {f : M → M} {p : M} (hfp : f p = p)
    (hf : ∀ u w : TangentSpace I p,
      inner ℝ (mfderiv I I f p u) (mfderiv I I f p w) = inner ℝ u w)
    {r : ℝ} {w : TangentSpace I p} (hw : w ∈ Metric.ball (0 : TangentSpace I p) r) :
    mfderiv I I f p w ∈ (Metric.ball 0 r : Set (TangentSpace I p)) := by
  -- Read the norm of `mfderiv I I f p w` at `f p` and at `p`.
  have hn : @norm (TangentSpace I p) _ (mfderiv I I f p w) = ‖w‖ := by
    rw [← norm_tangentSpace_congr (I := I) hfp (w := mfderiv I I f p w) rfl,
      norm_eq_sqrt_real_inner, hf w w, ← norm_eq_sqrt_real_inner]
  refine (mem_ball_zero_iff (E := TangentSpace I p)).2 ?_
  rw [hn]
  exact mem_ball_zero_iff.1 hw

end TauCeti

namespace TauCeti.Manifold

/-- The canonical identification of a tangent space of a real inner-product space with the
model space preserves inner products. -/
theorem inner_tangentSpace_vectorSpace {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {x : F}
    (v w : TangentSpace 𝓘(ℝ, F) x) :
    inner ℝ v w = inner ℝ (NormedSpace.fromTangentSpace x v)
      (NormedSpace.fromTangentSpace x w) := by
  -- `TangentSpace` is a type synonym for `F`, `fromTangentSpace` is its
  -- canonical `tangentSpaceCastModel`, and the standard metric has `innerSL` as
  -- its inner product. This is the same definitional transport used by
  -- Mathlib's `norm_tangentSpace_vectorSpace`.
  rfl

/-- In the standard flat metric, normalizing a tangent vector commutes with reading it in `F`. -/
@[simp]
theorem fromTangentSpace_normalize {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    NormedSpace.fromTangentSpace x (NormedSpace.normalize v) =
      NormedSpace.normalize (NormedSpace.fromTangentSpace x v) := by
  rw [NormedSpace.normalize, map_smul, norm_tangentSpace_vectorSpace, NormedSpace.normalize]

/-- For a map into a real inner product space, the inner product of `mfderiv` values in the target
tangent space equals the inner product of `mvfderiv` values in the model space. -/
theorem inner_mfderiv_eq_inner_mvfderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : M → F) (x : M) (v w : TangentSpace I x) :
    inner ℝ (mfderiv I 𝓘(ℝ, F) f x v) (mfderiv I 𝓘(ℝ, F) f x w) =
      inner ℝ (mvfderiv I f x v) (mvfderiv I f x w) := by
  simp [inner_tangentSpace_vectorSpace, mvfderiv]

/-- For a map into an inner product space `F`, the differential with values in `F` and the
differential with values in the tangent space of `F`, with its Riemannian norm, have the same
operator norm. -/
theorem norm_mvfderiv_eq_norm_mfderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle fun x : M ↦ TangentSpace I x]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : M → F) (x : M) :
    ‖mvfderiv I f x‖ = ‖mfderiv I 𝓘(ℝ, F) f x‖ :=
  ContinuousLinearMap.opNorm_ext _ _ fun v ↦ by simp [norm_tangentSpace_vectorSpace, mvfderiv]

end TauCeti.Manifold

/-- The norm of the derivative of an iterate of a continuous linear map `A` of a real inner product
space, applied to a tangent vector, is the norm of the iterate of `A` applied to that vector. -/
theorem ContinuousLinearMap.norm_mfderiv_iterate_apply {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (A : F →L[ℝ] F) (n : ℕ) (x : F) (v : TangentSpace 𝓘(ℝ, F) x) :
    ‖mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (⇑A)^[n] x v‖ = ‖(⇑A)^[n] v‖ := by
  rw [norm_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply, mfderiv_iterate_apply]
