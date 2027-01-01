/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Icc

/-!
# Restrictions of Riemannian metrics

This file restricts a `C^n` Riemannian metric to an open submanifold. Mathlib models the tangent
space of a manifold on the model vector space itself, so the restricted metric is pointwise the
ambient metric; the content is that this family is `C^n` for the inherited manifold and tangent
bundle structures.

It also restricts a `C^n` metric on `M × ℝ` to the manifold with boundary `M × [a, b]`, as the
pullback along the inclusion, whose differential is invertible also at the boundary.

## Main definitions

* `Bundle.RiemannianMetric.restrictOpenTangentSpace`: restriction of a fibrewise Riemannian metric.
* `Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace`: restriction of a `C^n` Riemannian
  metric.
* `Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_eq_of_inner_eq`: metrics that agree
  on an open set have equal restrictions to it.
* `Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_rescale`: restricting a conformally
  rescaled metric commutes with rescaling.
* `TauCeti.Manifold.contMDiffRiemannianMetricOpen`: the ambient instance metric restricted to an
  open submanifold.
* `TauCeti.Manifold.tangentSpaceOpenLinearIsometryEquiv`: for the inherited metric, the
  identification of the tangent spaces of an open submanifold and of the ambient manifold is a
  linear isometric equivalence. For an open subset of an inner product space it is the identity on
  vectors (`TauCeti.Manifold.tangentSpaceOpenLinearIsometryEquiv_trans_fromTangentSpaceₗᵢ_apply`).
* `TauCeti.Manifold.instRiemannianBundleOpen`,
  `TauCeti.Manifold.instIsContinuousRiemannianBundleOpen`, and
  `TauCeti.Manifold.instIsContMDiffRiemannianBundleOpen`: the corresponding scoped instances.
* `Bundle.ContMDiffRiemannianMetric.riemannianBundle_restrictOpenTangentSpace_eq`: restricting the
  ambient `RiemannianBundle` of a bundled metric `g` to an open submanifold agrees with installing
  `g.restrictOpenTangentSpace`.
* `TauCeti.IsLocalRiemannianIsometry.subtype_val` and
  `TauCeti.IsLocalRiemannianIsometry.inclusion`: the inclusions of open submanifolds equipped
  with `TauCeti.Manifold.instRiemannianBundleOpen` are local Riemannian isometries.
* `TauCeti.Manifold.pathELength_subtypeVal_comp`: the length of a curve in an open submanifold
  equals the length of its composition with the inclusion into the ambient manifold.
* `TopologicalSpace.Opens.riemannianEDist_le_riemannianEDist_subtype`: restriction to an open
  submanifold cannot decrease Riemannian distance.
* `Bundle.ContMDiffRiemannianMetric.restrictIcc`: the restriction of a metric on `M × ℝ` to
  `M × [a, b]`.

The three instances are in the `TauCeti` scope; use `open scoped TauCeti` to install them. In
particular, under the usual separation hypotheses this makes `EMetricSpace.ofRiemannianMetric`
available on the open submanifold.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 1, §2.
-/

public section

open Bundle Filter Manifold TopologicalSpace
open scoped Bundle ContDiff Manifold Topology

noncomputable section

namespace Bundle.RiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Restrict a Riemannian metric on a tangent bundle to an open submanifold. -/
noncomputable def restrictOpenTangentSpace
    (g : RiemannianMetric (fun x : M ↦ TangentSpace I x)) (U : Opens M) :
    RiemannianMetric (fun x : U ↦ TangentSpace I x) where
  inner := TauCeti.Manifold.restrictOpenTangentSpaceBilinear g.inner U
  symm x v w := by
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    exact g.symm x.val _ _
  pos x v hv := by
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    exact g.pos x.val _
      ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toLinearEquiv.map_ne_zero_iff.mpr hv)
  continuousAt x := by
    have h : ContinuousAt (fun v : TangentSpace I x ↦
        g.inner x.val (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v)) 0 :=
      (g.continuousAt x.val).comp_of_eq
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).continuousAt (map_zero _)
    simpa only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply] using h
  isVonNBounded x := by
    have heq : {v | TauCeti.Manifold.restrictOpenTangentSpaceBilinear g.inner U x v v < 1} =
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap ''
          {v | g.inner x.val v v < 1} := by
      simp only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.image_symm_eq_preimage,
        Set.preimage_ofPred_eq]
    rw [heq]
    exact (g.isVonNBounded x.val).image
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap

/-- Restricting a Riemannian metric evaluates the ambient metric through the canonical tangent-space
identification. -/
@[simp]
theorem restrictOpenTangentSpace_inner
    (g : RiemannianMetric (fun x : M ↦ TangentSpace I x)) (U : Opens M)
    (x : U) (v w : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).inner x v w =
      g.inner (x : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x w) :=
  TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply g.inner U x v w

/-- The restricted metric is the pullback of the ambient metric along the differential of the
open-submanifold inclusion. -/
theorem restrictOpenTangentSpace_inner_mfderiv_subtype_val
    (g : RiemannianMetric (fun x : M ↦ TangentSpace I x)) (U : Opens M)
    (x : U) (v w : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).inner x v w =
      g.inner (x : M) (mfderiv I I (Subtype.val : U → M) x v)
        (mfderiv I I (Subtype.val : U → M) x w) := by
  rw [TauCeti.Manifold.mfderiv_subtype_val]
  exact g.restrictOpenTangentSpace_inner U x v w

end Bundle.RiemannianMetric

namespace Bundle.ContMDiffRiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Restrict a `C^n` Riemannian metric on a manifold to an open submanifold. -/
noncomputable def restrictOpenTangentSpace
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (U : Opens M) :
    ContMDiffRiemannianMetric I n E (fun x : U ↦ TangentSpace I x) :=
  { g.toRiemannianMetric.restrictOpenTangentSpace U with
  contMDiff x := TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear (g.contMDiff x) }

/-- Restricting a `C^n` Riemannian metric evaluates the ambient metric through the canonical
tangent-space identification. -/
@[simp]
theorem restrictOpenTangentSpace_inner
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (U : Opens M)
    (x : U) (v w : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).inner x v w =
      g.inner (x : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x w) := by
  exact Bundle.RiemannianMetric.restrictOpenTangentSpace_inner g.toRiemannianMetric U x v w

/-- The restricted smooth metric evaluates the ambient metric along the differential of the
open-submanifold inclusion. -/
theorem restrictOpenTangentSpace_inner_mfderiv_subtype_val
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (U : Opens M)
    (x : U) (v w : TangentSpace I x) :
    (g.restrictOpenTangentSpace U).inner x v w =
      g.inner (x : M) (mfderiv I I (Subtype.val : U → M) x v)
        (mfderiv I I (Subtype.val : U → M) x w) :=
  g.toRiemannianMetric.restrictOpenTangentSpace_inner_mfderiv_subtype_val U x v w

/-- Restriction to an open submanifold is pullback along its inclusion. -/
theorem restrictOpenTangentSpace_eq_pullback [FiniteDimensional ℝ E]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (U : Opens M) :
    g.restrictOpenTangentSpace U = g.pullback (Subtype.val : U → M) contMDiff_subtypeVal
      (TauCeti.Manifold.mfderiv_subtype_val_injective (I := I)) := by
  ext x v w
  simp only [restrictOpenTangentSpace_inner, pullback_inner,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]

/-- Forgetting `C^n` regularity after restricting a metric gives its fibrewise restriction. -/
@[simp]
theorem restrictOpenTangentSpace_toRiemannianMetric
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (U : Opens M) :
    (g.restrictOpenTangentSpace U).toRiemannianMetric =
      g.toRiemannianMetric.restrictOpenTangentSpace U := by
  rfl

/-- Two `C^n` Riemannian metrics that agree on an open set `U` have equal restrictions to `U`. -/
theorem restrictOpenTangentSpace_eq_of_inner_eq
    {g₁ g₂ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)} (U : Opens M)
    (h : ∀ x ∈ U, g₁.inner x = g₂.inner x) :
    g₁.restrictOpenTangentSpace U = g₂.restrictOpenTangentSpace U := by
  ext x v w
  simp only [restrictOpenTangentSpace_inner, h x x.property]

/-- Restricting a conformally rescaled metric `f g` to an open submanifold `U` equals rescaling
the restricted metric by `f ∘ Subtype.val`. -/
@[simp]
theorem restrictOpenTangentSpace_rescale
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (U : Opens M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) n f) (hf_pos : ∀ x, 0 < f x) :
    (g.rescale f hf hf_pos).restrictOpenTangentSpace U =
      (g.restrictOpenTangentSpace U).rescale (f ∘ Subtype.val)
        (hf.comp contMDiff_subtypeVal) (fun y ↦ hf_pos y.val) := by
  ext y v w
  simp only [restrictOpenTangentSpace_inner, rescale_inner, Function.comp_apply]

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The `C^n` Riemannian metric on an open submanifold obtained by restricting the ambient
metric. -/
noncomputable def contMDiffRiemannianMetricOpen
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)] (U : Opens M) :
    ContMDiffRiemannianMetric I n E (fun x : U ↦ TangentSpace I x) :=
  (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := n) (F := E) (V := fun x : M ↦ TangentSpace I x)).restrictOpenTangentSpace U

/-- The restricted Riemannian metric is the ambient metric under the canonical identification of
tangent spaces. -/
@[simp]
theorem contMDiffRiemannianMetricOpen_inner
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (U : Opens M) (x : U) (v w : TangentSpace I x) :
    (contMDiffRiemannianMetricOpen (I := I) (n := n) U).inner x v w =
      RiemannianBundle.g.inner (x : M)
        (tangentSpaceOpenEquiv (I := I) x v)
        (tangentSpaceOpenEquiv (I := I) x w) := by
  simpa only [contMDiffRiemannianMetricOpen,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] using
    Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner
    (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := n) (F := E) (V := fun x : M ↦ TangentSpace I x)) U x v w

end TauCeti.Manifold

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An open submanifold inherits the ambient Riemannian bundle (fibrewise inner product). -/
@[instance_reducible]
noncomputable def Manifold.instRiemannianBundleOpen
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (U : Opens M) :
  RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
  ⟨RiemannianBundle.g.restrictOpenTangentSpace U⟩

scoped[TauCeti] attribute [instance] Manifold.instRiemannianBundleOpen

section IsManifold

variable {n : ℕ∞ω} [IsManifold I 1 M]

/-- The restricted Riemannian bundle is continuous whenever the ambient bundle is continuous. -/
theorem Manifold.instIsContinuousRiemannianBundleOpen
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (U : Opens M) :
    IsContinuousRiemannianBundle E (fun x : U ↦ TangentSpace I x) := by
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  let g := Manifold.contMDiffRiemannianMetricOpen (I := I) (n := 0) U
  exact ⟨g.inner, g.contMDiff.continuous, by
    intro x v w
    exact (Bundle.RiemannianMetric.restrictOpenTangentSpace_inner
      RiemannianBundle.g U x v w).trans
        (Manifold.contMDiffRiemannianMetricOpen_inner (I := I) (n := 0) U x v w).symm⟩

scoped[TauCeti] attribute [instance] Manifold.instIsContinuousRiemannianBundleOpen

/-- The restricted Riemannian bundle is as `C^n` as the ambient one. -/
theorem Manifold.instIsContMDiffRiemannianBundleOpen
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)] (U : Opens M) :
    IsContMDiffRiemannianBundle I n E (fun x : U ↦ TangentSpace I x) := by
  let g := Manifold.contMDiffRiemannianMetricOpen (I := I) (n := n) U
  exact ⟨g.inner, g.contMDiff, by
    intro x v w
    exact (Bundle.RiemannianMetric.restrictOpenTangentSpace_inner
      RiemannianBundle.g U x v w).trans
        (Manifold.contMDiffRiemannianMetricOpen_inner (I := I) (n := n) U x v w).symm⟩

scoped[TauCeti] attribute [instance] Manifold.instIsContMDiffRiemannianBundleOpen

end IsManifold

namespace Manifold

/-- The metric installed on an open submanifold is the fibrewise restriction of the ambient
metric. -/
@[simp]
theorem riemannianBundleOpen_g
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (U : Opens M) :
    letI := instRiemannianBundleOpen (I := I) U
    RiemannianBundle.g (E := fun x : U ↦ TangentSpace I x) =
      (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).restrictOpenTangentSpace U := by
  rfl

/-- The inner product installed on an open submanifold is the ambient inner product under the
canonical tangent-space identification. -/
@[simp]
theorem inner_tangentSpace_open
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (U : Opens M)
    (x : U) (v w : TangentSpace I x) :
    letI := instRiemannianBundleOpen (I := I) U
    inner ℝ v w = RiemannianBundle.g.inner (x : M)
      (tangentSpaceOpenEquiv (I := I) x v) (tangentSpaceOpenEquiv (I := I) x w) := by
  exact Bundle.RiemannianMetric.restrictOpenTangentSpace_inner RiemannianBundle.g U x v w

/-- On an open subset of a real inner product space, the inherited tangent inner product
is the ambient inner product of the coordinate velocities. -/
theorem inner_tangentSpace_open_vectorSpace
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : Opens F) (x : U) (v w : TangentSpace 𝓘(ℝ, F) x) :
    letI := instRiemannianBundleOpen (I := 𝓘(ℝ, F)) U
    inner ℝ v w = inner ℝ
      (mvfderiv 𝓘(ℝ, F) (Subtype.val : U → F) x v)
      (mvfderiv 𝓘(ℝ, F) (Subtype.val : U → F) x w) := by
  rw [inner_tangentSpace_open]
  simp only [mvfderiv, ContinuousLinearMap.comp_apply, mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe]
  -- The native model-space metric is the inner product transported along
  -- `NormedSpace.fromTangentSpace`.
  rfl

/-- On an open subset of Euclidean space, the tangent inner product inherited from the ambient
space is the dot product of the coordinates. -/
theorem inner_tangentSpace_open_euclideanSpace {ι : Type*} [Fintype ι]
    (U : Opens (EuclideanSpace ℝ ι)) (y : U)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ ι) y) :
    letI := instRiemannianBundleOpen (I := 𝓘(ℝ, EuclideanSpace ℝ ι)) U
    inner ℝ v w = (v : EuclideanSpace ℝ ι).ofLp ⬝ᵥ (w : EuclideanSpace ℝ ι).ofLp := by
  rw [inner_tangentSpace_open_vectorSpace, mvfderiv_subtype_val_apply, mvfderiv_subtype_val_apply]
  refine (EuclideanSpace.inner_eq_star_dotProduct (v : EuclideanSpace ℝ ι) w).trans ?_
  rw [star_trivial, dotProduct_comm]

/-- The norm installed on an open submanifold is the ambient Riemannian norm under the canonical
tangent-space identification. -/
@[simp]
theorem norm_tangentSpace_open
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (U : Opens M)
    (x : U) (v : TangentSpace I x) :
    letI := instRiemannianBundleOpen (I := I) U
    ‖v‖ = ‖tangentSpaceOpenEquiv (I := I) x v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_tangentSpace_open]
  congr 1

/-- The extended norm installed on an open submanifold is the ambient Riemannian extended norm
under the canonical tangent-space identification. -/
@[simp]
theorem enorm_tangentSpace_open
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (U : Opens M)
    (x : U) (v : TangentSpace I x) :
    letI := instRiemannianBundleOpen (I := I) U
    ‖v‖ₑ = ‖tangentSpaceOpenEquiv (I := I) x v‖ₑ := by
  simp only [eNorm, nnNorm, norm_tangentSpace_open]

/-- For the Riemannian metric inherited by an open submanifold `U`, the identification
`tangentSpaceOpenEquiv` of the tangent spaces of `U` and `M` at `x ∈ U` is a linear isometric
equivalence. -/
def tangentSpaceOpenLinearIsometryEquiv
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (U : Opens M) (x : U) :
    letI := instRiemannianBundleOpen (I := I) U
    TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I (x : M) :=
  letI := instRiemannianBundleOpen (I := I) U
  { (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv with
    norm_map' := fun v ↦ (norm_tangentSpace_open U x v).symm }

/-- As a function, `tangentSpaceOpenLinearIsometryEquiv` is `tangentSpaceOpenEquiv`. -/
@[simp]
theorem coe_tangentSpaceOpenLinearIsometryEquiv
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (U : Opens M) (x : U) :
    letI := instRiemannianBundleOpen (I := I) U
    ⇑(tangentSpaceOpenLinearIsometryEquiv (I := I) U x) = tangentSpaceOpenEquiv (I := I) x :=
  (rfl)

/-- As a linear equivalence, `tangentSpaceOpenLinearIsometryEquiv` is `tangentSpaceOpenEquiv`. -/
@[simp]
theorem toLinearEquiv_tangentSpaceOpenLinearIsometryEquiv
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (U : Opens M) (x : U) :
    letI := instRiemannianBundleOpen (I := I) U
    (tangentSpaceOpenLinearIsometryEquiv (I := I) U x).toLinearEquiv =
      (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv :=
  (rfl)

/-- For an open subset `U` of a real inner product space `F`, the identification of `T_x U` with
`T_x F`, followed by that of `T_x F` with `F`, does not change a vector. Not `@[simp]`: simp first
rewrites the left side by `LinearIsometryEquiv.trans_apply`. -/
theorem tangentSpaceOpenLinearIsometryEquiv_trans_fromTangentSpaceₗᵢ_apply {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U : Opens F} (x : U)
    (v : TangentSpace 𝓘(ℝ, F) x) :
    letI := instRiemannianBundleOpen (I := 𝓘(ℝ, F)) U
    ((tangentSpaceOpenLinearIsometryEquiv (I := 𝓘(ℝ, F)) U x).trans
      (fromTangentSpaceₗᵢ (x : F))) v = (v : F) :=
  (congrArg (fromTangentSpaceₗᵢ (x : F)) (tangentSpaceOpenEquiv_apply x v)).trans
    (fromTangentSpaceₗᵢ_apply (x : F) v)

/-- For the Riemannian metric inherited by an open submanifold `U`, precomposition with the inverse
of the identification `tangentSpaceOpenEquiv` preserves operator norms. -/
theorem opNorm_comp_tangentSpaceOpenEquiv_symm
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (U : Opens M) (x : U)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] :
    letI := instRiemannianBundleOpen (I := I) U
    ∀ ξ : TangentSpace I x →L[ℝ] G,
      ‖ξ.comp ((tangentSpaceOpenEquiv (I := I) x).symm : TangentSpace I (x : M) →L[ℝ] _)‖ = ‖ξ‖ :=
  letI := instRiemannianBundleOpen (I := I) U
  fun ξ ↦ by
    have h : ((tangentSpaceOpenEquiv (I := I) x).symm : TangentSpace I (x : M) →L[ℝ] _) =
        ((tangentSpaceOpenLinearIsometryEquiv (I := I) U x).symm :
          TangentSpace I (x : M) →L[ℝ] TangentSpace I x) :=
      -- The isometry is built from `tangentSpaceOpenEquiv`, so both inverses agree on vectors.
      ContinuousLinearMap.ext fun _ ↦ (rfl)
    rw [h, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

end Manifold

/-- The inclusion `(Subtype.val : U → M)` of an open submanifold, equipped with the restricted
Riemannian bundle `TauCeti.Manifold.instRiemannianBundleOpen U`, is a local Riemannian isometry. -/
theorem IsLocalRiemannianIsometry.subtype_val
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (U : Opens M) :
    IsLocalRiemannianIsometry I I (Subtype.val : U → M) where
  contMDiff := contMDiff_subtypeVal
  isInvertible_mfderiv x :=
    ⟨Manifold.tangentSpaceOpenEquiv (I := I) x, (Manifold.mfderiv_subtype_val x).symm⟩
  inner_mfderiv x v w := by
    rw [Manifold.inner_tangentSpace_open U x v w, Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe]
    -- `RiemannianBundle` installs `RiemannianBundle.g.inner` as the fibre `Inner.inner`.
    rfl

/-- The inclusion `Opens.inclusion h : U → V` between nested open submanifolds, each equipped with
the restricted Riemannian bundle `TauCeti.Manifold.instRiemannianBundleOpen`, is a local
Riemannian isometry. -/
theorem IsLocalRiemannianIsometry.inclusion
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {U V : Opens M} (h : U ≤ V) :
    IsLocalRiemannianIsometry I I (Opens.inclusion h) where
  contMDiff := contMDiff_inclusion h
  isInvertible_mfderiv x :=
    ⟨(Manifold.tangentSpaceOpenEquiv (I := I) x).trans
      (Manifold.tangentSpaceOpenEquiv (I := I) (Opens.inclusion h x)).symm, by
      ext v
      apply (Manifold.tangentSpaceOpenEquiv (I := I) (Opens.inclusion h x)).injective
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.apply_symm_apply] using
        (Manifold.tangentSpaceOpenEquiv_mfderiv_inclusion_apply h x v).symm⟩
  inner_mfderiv x v w := by
    rw [Manifold.inner_tangentSpace_open V, Manifold.inner_tangentSpace_open U,
      Manifold.tangentSpaceOpenEquiv_mfderiv_inclusion_apply,
      Manifold.tangentSpaceOpenEquiv_mfderiv_inclusion_apply]


/-- Installing a bundled `C^n` Riemannian metric `g` as the ambient `RiemannianBundle` instance and
restricting to an open submanifold `U` gives the same `RiemannianBundle` instance on `U` as
installing `g.restrictOpenTangentSpace U`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.riemannianBundle_restrictOpenTangentSpace_eq
    {n : ℕ∞ω} [IsManifold I 1 M]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (U : Opens M) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      TauCeti.Manifold.instRiemannianBundleOpen (I := I) U) =
      ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩ := by
  rfl

end TauCeti

namespace TauCeti.Manifold

open Set

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {U : Opens M}

/-- Path length is intrinsic: restricting the metric of `M` to an open submanifold `U` does not
change the length of a curve read in `U`. (Where the curve is not differentiable both integrands
take the junk value `0`.) -/
@[simp]
theorem pathELength_subtypeVal_comp {γ : ℝ → U} {a b : ℝ} :
    pathELength I γ a b = pathELength I ((Subtype.val : U → M) ∘ γ) a b := by
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc,
    ← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  by_cases hd : MDiffAt γ t
  swap
  · rw [mfderiv_zero_of_not_mdifferentiableAt hd, mfderiv_zero_of_not_mdifferentiableAt
      (fun h ↦ hd ((ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff γ Set.univ t).1 h))]
    simp
  have hv : MDiffAt (Subtype.val : U → M) (γ t) :=
    (contMDiff_subtypeVal (γ t)).mdifferentiableAt one_ne_zero
  rw [(HasMFDerivAt.comp t hv.hasMFDerivAt hd.hasMFDerivAt).mfderiv, mfderiv_subtype_val]
  simp

end TauCeti.Manifold

namespace TopologicalSpace.Opens

open scoped TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Restricting the Riemannian metric to an open submanifold cannot decrease distance: every
curve in the submanifold is an ambient curve of the same length. -/
theorem riemannianEDist_le_riemannianEDist_subtype (U : Opens M) (x y : U) :
    riemannianEDist I (x : M) (y : M) ≤ riemannianEDist I x y := by
  refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength (M := U)
    (I := I) fun γ h0 h1 hγ ↦ ?_
  rw [TauCeti.Manifold.pathELength_subtypeVal_comp]
  exact Manifold.riemannianEDist_le_pathELength
    (contMDiff_subtypeVal.comp_contMDiffOn hγ)
    (congrArg Subtype.val h0) (congrArg Subtype.val h1) zero_le_one

end TopologicalSpace.Opens

namespace Bundle.ContMDiffRiemannianMetric

open Set

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {a b : ℝ} [Fact (a < b)]
  (G : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ)) n (E × ℝ)
    (fun p : M × ℝ ↦ TangentSpace (I.prod 𝓘(ℝ)) p))

variable (a b) in
/-- The restriction of a metric `G` on `M × ℝ` to the manifold with boundary `M × [a, b]`: the
pullback of `G` along the inclusion. -/
noncomputable def restrictIcc :
    ContMDiffRiemannianMetric (I.prod (𝓡∂ 1)) n (E × EuclideanSpace ℝ (Fin 1))
      (fun p : M × Icc a b ↦ TangentSpace (I.prod (𝓡∂ 1)) p) :=
  G.pullback (Prod.map id Subtype.val) (contMDiff_id.prodMap contMDiff_subtypeVal_Icc)
    fun p ↦ (TauCeti.Manifold.isInvertible_mfderiv_prodMap_id_subtypeVal_Icc p).injective

/-- The restriction of `G` to `M × [a, b]` is the pullback of `G` along the inclusion. -/
theorem restrictIcc_eq_pullback :
    G.restrictIcc a b =
      G.pullback (Prod.map id Subtype.val) (contMDiff_id.prodMap contMDiff_subtypeVal_Icc)
        fun p ↦ (TauCeti.Manifold.isInvertible_mfderiv_prodMap_id_subtypeVal_Icc p).injective :=
  (rfl)

/-- The restriction of `G` to `M × [a, b]` at `(x, t)` is `G` at `(x, t)`, evaluated on the images
of the tangent vectors under the differential of the inclusion. -/
@[simp]
theorem restrictIcc_inner (p : M × Icc a b) (v w : TangentSpace (I.prod (𝓡∂ 1)) p) :
    (G.restrictIcc a b).inner p v w =
      G.inner (p.1, p.2)
        (mfderiv (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ)) (Prod.map id Subtype.val) p v)
        (mfderiv (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ)) (Prod.map id Subtype.val) p w) :=
  G.pullback_inner _ _ _ p v w

variable {G} in
/-- The restriction of `G` to `M × [a, b]` at `(x, t)` only depends on `G` at `(x, t)`. -/
theorem restrictIcc_inner_congr
    {G' : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ)) n (E × ℝ)
      (fun p : M × ℝ ↦ TangentSpace (I.prod 𝓘(ℝ)) p)} {p : M × Icc a b}
    (h : G.inner (p.1, p.2) = G'.inner (p.1, p.2)) :
    (G.restrictIcc a b).inner p = (G'.restrictIcc a b).inner p := by
  ext v w
  rw [restrictIcc_inner, restrictIcc_inner, h]

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The norm inherited by the tangent of an open Euclidean submanifold agrees with
its ambient coordinate norm. -/
theorem norm_tangentSpace_open_vectorSpace (Ω : Opens E) (x : Ω)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    letI := instRiemannianBundleOpen (I := 𝓘(ℝ, E)) Ω
    ‖v‖ = norm (E := E) v := by
  rw [norm_tangentSpace_open, norm_tangentSpace_vectorSpace, tangentSpaceOpenEquiv_apply]
  -- The model-space tangent is definitionally E; both sides now use its ambient norm.
  rfl

/-- For the flat Riemannian metrics of an open subset `Ω` of `E` and of `F`, the operator norm of a
map between tangent spaces is its operator norm as a map `E →L[ℝ] F`. -/
theorem norm_clm_tangentSpace_open_vectorSpace {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {Ω : Opens E} (x : Ω) (y : F) (A : E →L[ℝ] F) :
    letI := instRiemannianBundleOpen (I := 𝓘(ℝ, E)) Ω
    norm (E := TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, F) y) A = ‖A‖ := by
  have hE (v : E) : norm (E := TangentSpace 𝓘(ℝ, E) x) v = ‖v‖ :=
    norm_tangentSpace_open_vectorSpace Ω x v
  have hF (w : F) : norm (E := TangentSpace 𝓘(ℝ, F) y) w = ‖w‖ := norm_tangentSpace_vectorSpace
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v ↦ ?_)
  · exact ((hF (A v)).trans_le (A.le_opNorm v)).trans_eq (congrArg (‖A‖ * ·) (hE v).symm)
  · exact ((hF (A v)).symm.trans_le (ContinuousLinearMap.le_opNorm
      (E := TangentSpace 𝓘(ℝ, E) x) (F := TangentSpace 𝓘(ℝ, F) y) A v)).trans_eq
        (congrArg (_ * ·) (hE v))

end TauCeti.Manifold
