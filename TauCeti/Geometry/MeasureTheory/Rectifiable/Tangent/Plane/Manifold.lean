/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane.Field
import TauCeti.Geometry.Manifold.ExtChartAt.EuclideanCover
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.SubsetLipschitz
import TauCeti.Geometry.MeasureTheory.Rectifiable.ImmersedCover
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Function.Jacobian.Decomposition
import TauCeti.MeasureTheory.Function.LusinN.Hausdorff
import TauCeti.MeasureTheory.Function.LusinN.MeasurableImage

/-!
# Tangent planes of rectifiable subsets of a Riemannian manifold

Let `M` be a Riemannian manifold without boundary, with its Riemannian distance, and let `S ⊆ M` be
countably `k`-rectifiable. This file defines the tangent planes of `S`, as subspaces of the tangent
spaces of `M`.

An *immersed piece* of `S` is a map `f : ℝ^k → M` and a measurable set `U ⊆ ℝ^k` with `f(U) ⊆ S`,
such that `f` is differentiable with injective differential at every point of `U`. A field `T` of
subspaces `T x ⊆ T_x M` is a *tangent plane field* of `S`
(`TauCeti.Manifold.IsTangentPlaneField`) when for every immersed piece, `T x = df_u(ℝ^k)` at
almost every `x` and for all `u ∈ U` with `f u = x`. The definition uses no chart. In every chart it
is the notion for subsets of Euclidean space:

* it is invariant under `C¹` diffeomorphisms between open subsets of two Riemannian manifolds
  (`TauCeti.Manifold.isTangentPlaneField_image_iff`);
* for a rectifiable subset of a Euclidean space it agrees with `TauCeti.IsTangentPlaneField`, which
  is defined by approximate tangent planes (`TauCeti.Manifold.isTangentPlaneField_iff_euclidean`);
* so `T` is a tangent plane field of a rectifiable subset `S` of a chart domain exactly when its
  image under the differential of the chart is, almost everywhere, the field of approximate tangent
  planes of the image of `S` (`TauCeti.Manifold.isTangentPlaneField_iff_chart`).

A rectifiable set is covered by countably many of its immersed pieces, up to a null set
(`TauCeti.Manifold.exists_immersed_cover`). Therefore two tangent plane fields of rectifiable sets
agree almost everywhere on their intersection
(`TauCeti.Manifold.IsTangentPlaneField.ae_eq_of_mem_inter`).

## Main declarations

* `TauCeti.Manifold.IsTangentPlaneField`: tangent plane fields.
* `TauCeti.Manifold.exists_immersed_cover`: immersed pieces cover a rectifiable set.
* `TauCeti.Manifold.IsTangentPlaneField.ae_eq_of_mem_inter`: almost everywhere uniqueness.
* `TauCeti.Manifold.isTangentPlaneField_image_iff`,
  `TauCeti.Manifold.isTangentPlaneField_iff_chart`: change of charts, and comparison with the
  Euclidean notion.
* `TauCeti.Manifold.IsTangentPlaneField.ae_eq_range_mfderiv`: the tangent planes of an immersed
  `k`-dimensional manifold.

## References

* H. Federer, *Geometric Measure Theory*, 3.2.
* L. Simon, *Lectures on Geometric Measure Theory*, §11 (approximate tangent spaces) and §15
  (rectifiable varifolds).
-/

public section

open Bundle Filter Function MeasureTheory Measure Module Set TopologicalSpace
open scoped ENNReal Manifold NNReal Topology

namespace TauCeti

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M]
  {k : ℕ} {S S₁ S₂ : Set M}

/-! ### The definition -/

section Definition

variable [MeasurableSpace M] [BorelSpace M] {T T₁ T₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)}

variable (I k S T) in
/-- A field `T` of subspaces of the tangent spaces of `M` is a **tangent plane field** of a set
`S ⊆ M` when it is tangent to every immersed piece of `S`: for every map `f : ℝ^k → M` that is
differentiable with injective differential at the points of a measurable set `U` with `f(U) ⊆ S`, at
`μHE[k]`-almost every point `x` the plane `T x` is the range of `df_u` for all `u ∈ U` over `x`.
For a rectifiable `S` this determines `T` almost everywhere on `S`. -/
def IsTangentPlaneField : Prop :=
  ∀ (f : EuclideanSpace ℝ (Fin k) → M) (U : Set (EuclideanSpace ℝ (Fin k))), MeasurableSet U →
    (∀ u ∈ U, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I f u ∧
      Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I f u)) → f '' U ⊆ S →
    ∀ᵐ x ∂μHE[k], ∀ u ∈ U, f u = x →
      T (f u) = (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I f u).range

/-- The defining property of a tangent plane field. -/
theorem isTangentPlaneField_iff : IsTangentPlaneField I k S T ↔
    ∀ (f : EuclideanSpace ℝ (Fin k) → M) (U : Set (EuclideanSpace ℝ (Fin k))), MeasurableSet U →
      (∀ u ∈ U, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I f u ∧
        Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I f u)) → f '' U ⊆ S →
      ∀ᵐ x ∂μHE[k], ∀ u ∈ U, f u = x →
        T (f u) = (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I f u).range :=
  Iff.rfl

namespace IsTangentPlaneField

/-- A tangent plane field of a set is one of each of its subsets. -/
theorem mono (hT : IsTangentPlaneField I k S T) (h : S₁ ⊆ S) : IsTangentPlaneField I k S₁ T :=
  fun f U hU hf hfU ↦ hT f U hU hf (hfU.trans h)

/-- A field equal almost everywhere on `S` to a tangent plane field of `S` is one. -/
theorem congr (hT : IsTangentPlaneField I k S T) (h : ∀ᵐ x ∂μHE[k], x ∈ S → T x = T₁ x) :
    IsTangentPlaneField I k S T₁ := by
  intro f U hU hf hfU
  filter_upwards [hT f U hU hf hfU, h] with x hx hxT u hu hux
  subst hux
  rw [← hx u hu rfl, hxT (hfU (mem_image_of_mem f hu))]

end IsTangentPlaneField

/-- A field that is tangent to the part of `S` in each set of a countable measurable cover of `M` is
tangent to `S`. -/
theorem isTangentPlaneField_of_iUnion_eq_univ {ι : Type*} [Countable ι] {C : ι → Set M}
    (hC : ∀ i, MeasurableSet (C i)) (hCu : ⋃ i, C i = univ)
    (h : ∀ i, IsTangentPlaneField I k (S ∩ C i) T) : IsTangentPlaneField I k S T := by
  intro f U hU hf hfU
  have hfc : ContinuousOn f U := fun u hu ↦ (hf u hu).1.continuousAt.continuousWithinAt
  filter_upwards [ae_all_iff.2 fun i ↦ h i f (f ⁻¹' C i ∩ U)
    (ContinuousOn.measurableSet_preimage_inter hfc hU (hC i)) (fun u hu ↦ hf u hu.2) (by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hfU (mem_image_of_mem f hu.2), hu.1⟩)] with x hx u hu hux
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hCu ▸ mem_univ (f u))
  exact hx i u ⟨hi, hu⟩ hux

end Definition

/-! ### Immersed manifolds -/

section Immersion

variable [MeasurableSpace M] [BorelSpace M] {T : ∀ x : M, Submodule ℝ (TangentSpace I x)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {f : N → M} {A : Set N}

/-- **Tangent planes of an immersed manifold.** Let `N` be a second countable manifold of dimension
`k`, and let `f : N → M` be differentiable with injective differential at the points of a measurable
set `A` with `f(A) ⊆ S`. Then at almost every `x`, the plane of a tangent plane field of `S` is the
range of `df_y` for every `y ∈ A` over `x`. In particular two sheets of `f` through `x` have the
same tangent plane there, for almost every `x`. -/
theorem IsTangentPlaneField.ae_eq_range_mfderiv (hT : IsTangentPlaneField I (finrank ℝ F) S T)
    (hA : MeasurableSet A) (hf : ∀ y ∈ A, MDifferentiableAt J I f y)
    (hi : ∀ y ∈ A, Injective (mfderiv J I f y)) (hS : f '' A ⊆ S) :
    ∀ᵐ x ∂μHE[finrank ℝ F], ∀ y ∈ A, f y = x → T (f y) = (mfderiv J I f y).range := by
  obtain ⟨t, e, ht, he, he', hcov⟩ := exists_countable_euclidean_charts J 1 N
  have := ht.to_subtype
  have hd (i) : (e i).MDifferentiable J 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ F))) :=
    ⟨(he i).mdifferentiableOn one_ne_zero, (he' i).mdifferentiableOn one_ne_zero⟩
  have hder (i u) (hu : u ∈ (e i).symm ⁻¹' A ∩ (e i).target) :=
    (hf _ hu.1).hasMFDerivAt.comp u ((hd i).mdifferentiableAt_symm hu.2).hasMFDerivAt
  have hae (i) := hT (f ∘ (e i).symm) ((e i).symm ⁻¹' A ∩ (e i).target)
    (ContinuousOn.measurableSet_preimage_inter (e i).continuousOn_symm
      (e i).open_target.measurableSet hA)
    (fun u hu ↦ ⟨(hder i u hu).mdifferentiableAt, by
      rw [(hder i u hu).mfderiv]
      exact (hi _ hu.1).comp ((hd i).symm.mfderiv_injective hu.2)⟩) (by
    rintro _ ⟨u, hu, rfl⟩
    exact hS (mem_image_of_mem f hu.1))
  filter_upwards [ae_all_iff.2 hae] with x hx y hy hyx
  obtain ⟨i, hyi⟩ := mem_iUnion.1 (hcov ▸ mem_univ y)
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ (e i).target, (e i).symm u = y :=
    ⟨e i y, (e i).map_source hyi, (e i).left_inv hyi⟩
  have h := hx i u ⟨hy, hu⟩ hyx
  rw [(hder i u ⟨hy, hu⟩).mfderiv] at h
  refine h.trans ?_
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 ((hd i).symm.mfderiv_surjective hu))

end Immersion

/-! ### Change of charts -/

section Transport

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {T : ∀ x : M, Submodule ℝ (TangentSpace I x)} {T' : ∀ y : N, Submodule ℝ (TangentSpace J y)}

/-- If `T'` is the image of `T` under the differential of `e`, then `T` is the image of `T'` under
the differential of `e.symm`. -/
private theorem eq_map_mfderiv_symm {e : OpenPartialHomeomorph M N} (he : e.MDifferentiable I J)
    {x : M} (hx : x ∈ e.source) (h : T' (e x) = (T x).map (mfderiv I J e x).toLinearMap) :
    T (e.symm (e x)) = (T' (e x)).map (mfderiv J I e.symm (e x)).toLinearMap := by
  have key : ∀ x', x' = x → ∀ A : TangentSpace I x →L[ℝ] TangentSpace I x',
      A = (ContinuousLinearMap.id ℝ E : E →L[ℝ] E) → T x' = (T x).map A.toLinearMap := by
    -- All tangent spaces of `M` are `E`.
    rintro _ rfl A hA
    refine (Submodule.map_id (T _)).symm.trans ?_
    exact congrArg (fun B : E →L[ℝ] E ↦ Submodule.map (B : E →ₗ[ℝ] E) (T _)) hA.symm
  rw [h, ← Submodule.map_comp]
  exact key _ (e.left_inv hx) ((mfderiv J I e.symm (e x)).comp (mfderiv I J e x))
    (he.symm_comp_deriv hx)

/-- Transport along an equality of points of `N`. All tangent spaces of `N` are `F`, so that two
maps to different tangent spaces can be equal. -/
private theorem eq_range_of_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {y y' : N}
    (h : y' = y) {A : P →L[ℝ] TangentSpace J y'} {B : P →L[ℝ] TangentSpace J y}
    (hAB : (A : P →L[ℝ] F) = B) (hT : T' y' = A.range) : T' y = B.range := by
  subst h
  exact hT.trans (congrArg (fun C : P →L[ℝ] F ↦ C.range) hAB)

end Transport

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

section Chart

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [EMetricSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  {T : ∀ x : M, Submodule ℝ (TangentSpace I x)} {T' : ∀ y : N, Submodule ℝ (TangentSpace J y)}
  {e : OpenPartialHomeomorph M N}

/-- One direction of `TauCeti.Manifold.isTangentPlaneField_image_iff`. -/
private theorem IsTangentPlaneField.image (hT : IsTangentPlaneField I k S T)
    (he : ContMDiffOn I J 1 e e.source) (he' : ContMDiffOn J I 1 e.symm e.target)
    (hS : S ⊆ e.source) (h : ∀ x ∈ S, T' (e x) = (T x).map (mfderiv I J e x).toLinearMap) :
    IsTangentPlaneField J k (e '' S) T' := by
  have hd : e.MDifferentiable I J :=
    ⟨he.mdifferentiableOn one_ne_zero, he'.mdifferentiableOn one_ne_zero⟩
  intro f U hU hf hfU
  have hfS (u) (hu : u ∈ U) : f u ∈ e.target ∧ e.symm (f u) ∈ S := by
    obtain ⟨x, hx, hxu⟩ := hfU (mem_image_of_mem f hu)
    rw [← hxu, e.left_inv (hS hx)]
    exact ⟨e.map_source (hS hx), hx⟩
  -- The piece `e.symm ∘ f` of `S`.
  have hg (u) (hu : u ∈ U) : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (e.symm ∘ f) u
      ((mfderiv J I e.symm (f u)).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) J f u)) :=
    (hd.mdifferentiableAt_symm (hfS u hu).1).hasMFDerivAt.comp u (hf u hu).1.hasMFDerivAt
  have hgi (u) (hu : u ∈ U) :
      Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (e.symm ∘ f) u) := by
    rw [(hg u hu).mfderiv]
    exact (hd.symm.mfderiv_injective (hfS u hu).1).comp (hf u hu).2
  have hae := hT (e.symm ∘ f) U hU (fun u hu ↦ ⟨(hg u hu).mdifferentiableAt, hgi u hu⟩) (by
    rintro _ ⟨u, hu, rfl⟩
    exact (hfS u hu).2)
  have hN := (he.locallyLipschitzOn_of_isOpen e.open_source).hasLusinN_euclideanHausdorffMeasure k
  filter_upwards [hN.ae_comp_of_leftInvOn e.mapsTo_symm e.rightInvOn (hae.mono fun x hx _ ↦ hx)]
    with y hy u hu huy
  subst huy
  have hu' := hfS u hu
  have h₁ : T (e.symm (f u)) = _ := hy hu'.1 u hu rfl
  rw [(hg u hu).mfderiv] at h₁
  have h₂ := h _ hu'.2
  rw [h₁, ← LinearMap.range_comp, ← ContinuousLinearMap.toLinearMap_comp] at h₂
  refine eq_range_of_eq (e.right_inv hu'.1) ?_ h₂
  exact congrArg (fun C : F →L[ℝ] F ↦
    C.comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) J f u : EuclideanSpace ℝ (Fin k) →L[ℝ] F))
    (hd.comp_symm_deriv hu'.1)

/-- **Tangent plane fields are invariant under a change of charts.** Let `e` be a `C¹`
diffeomorphism between open subsets of two Riemannian manifolds, `S` a subset of its source, and
`T'` a field that is the image of `T` under the differential of `e` at the points of `S`. Then `T'`
is a tangent plane field of `e(S)` exactly when `T` is one of `S`. -/
theorem isTangentPlaneField_image_iff (he : ContMDiffOn I J 1 e e.source)
    (he' : ContMDiffOn J I 1 e.symm e.target) (hS : S ⊆ e.source)
    (h : ∀ x ∈ S, T' (e x) = (T x).map (mfderiv I J e x).toLinearMap) :
    IsTangentPlaneField J k (e '' S) T' ↔ IsTangentPlaneField I k S T := by
  refine ⟨fun hT' ↦ ?_, fun hT ↦ hT.image he he' hS h⟩
  have h' := hT'.image (e := e.symm) (T' := T) he' he
    (hS.trans (fun x hx ↦ e.map_source hx) |> image_subset_iff.2) (by
      rintro _ ⟨x, hx, rfl⟩
      exact eq_map_mfderiv_symm ⟨he.mdifferentiableOn one_ne_zero,
        he'.mdifferentiableOn one_ne_zero⟩ (hS hx) (h x hx))
  rwa [e.leftInvOn.image_image' hS] at h'

end Chart

/-! ### Comparison with the Euclidean notion -/

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
variable (V) in
private theorem isContinuousRiemannianBundle_vectorSpace :
    IsContinuousRiemannianBundle V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, V)) (n := 1)

/-- **Comparison with approximate tangent planes.** On a rectifiable subset of a Euclidean space,
the tangent plane fields defined by immersed pieces are those defined by approximate tangent
planes. -/
theorem isTangentPlaneField_iff_euclidean {S : Set V} {T : V → Submodule ℝ V}
    (hS : CountablyRectifiable k S) :
    IsTangentPlaneField 𝓘(ℝ, V) k S T ↔ TauCeti.IsTangentPlaneField k S T := by
  -- The tangent spaces of a vector space are the space itself.
  have hd (f : EuclideanSpace ℝ (Fin k) → V) (u : EuclideanSpace ℝ (Fin k)) :
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, V) f u : EuclideanSpace ℝ (Fin k) →L[ℝ] V) =
        fderiv ℝ f u := mfderiv_eq_fderiv
  constructor
  · intro hT
    refine TauCeti.isTangentPlaneField_iff.2 fun A hA hAm hAfin ↦ ?_
    have : IsFiniteMeasure (μHE[k].restrict A) := isFiniteMeasure_restrict.2 hAfin
    have hT₀ := isTangentPlaneField_approximateTangentPlane (hS.mono hA) hAm
    obtain ⟨U, f, hU, hf, hsub, hcov⟩ := (hS.mono hA).exists_immersed_cover hAm
    refine TauCeti.isTangentPlaneField_iff.1 (hT₀.congr ?_) A subset_rfl hAm hAfin
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcov, ae_all_iff.2 fun n ↦
      hT₀.ae_eq_range_fderiv (hU n) (fun u hu ↦ (hf n u hu).1.hasFDerivAt.hasFDerivWithinAt)
        (fun u hu ↦ (hf n u hu).2) (hsub n), ae_all_iff.2 fun n ↦
      hT (f n) (U n) (hU n) (fun u hu ↦ ⟨(hf n u hu).1.mdifferentiableAt,
        (congrArg (fun A : EuclideanSpace ℝ (Fin k) →L[ℝ] V ↦ Injective A) (hd _ _)).mpr
          (hf n u hu).2⟩) ((hsub n).trans hA)] with x hx h₀ h hxA
    obtain ⟨n, u, hu, rfl⟩ : ∃ n, x ∈ f n '' U n :=
      mem_iUnion.1 (by_contra fun h ↦ hx ⟨hxA, h⟩)
    rw [h₀ n u hu rfl]
    exact ((h n u hu rfl).trans
      (congrArg (fun A : EuclideanSpace ℝ (Fin k) →L[ℝ] V ↦ A.range) (hd _ _))).symm
  · intro hT f U hU hf hfU
    refine (hT.ae_eq_range_fderiv hU (f' := fderiv ℝ f)
      (fun u hu ↦ (hf u hu).1.differentiableAt.hasFDerivAt.hasFDerivWithinAt)
      (fun u hu ↦ (congrArg (fun A : EuclideanSpace ℝ (Fin k) →L[ℝ] V ↦ Injective A)
        (hd _ _)).mp (hf u hu).2) hfU).mono fun x hx u hu hux ↦ ?_
    subst hux
    exact (hx u hu rfl).trans
      (congrArg (fun A : EuclideanSpace ℝ (Fin k) →L[ℝ] V ↦ A.range) (hd _ _)).symm

variable [MeasurableSpace M] [BorelSpace M]

/-- **Tangent planes in a chart.** Let `S` be a rectifiable subset of the domain of a `C¹` chart `e`
of `M` with values in a Euclidean space, and let `T'` be the image of `T` under the differential of
`e` at the points of `S`. Then `T` is a tangent plane field of `S` exactly when `T'` is one of
`e(S)`, defined by approximate tangent planes. In particular the latter property does not depend on
the chart. -/
theorem isTangentPlaneField_iff_chart {T : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {T' : V → Submodule ℝ V} {e : OpenPartialHomeomorph M V}
    (he : ContMDiffOn I 𝓘(ℝ, V) 1 e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, V) I 1 e.symm e.target) (hS : CountablyRectifiable k S)
    (hSe : S ⊆ e.source)
    (h : ∀ x ∈ S, T' (e x) = (T x).map (mfderiv I 𝓘(ℝ, V) e x).toLinearMap) :
    IsTangentPlaneField I k S T ↔ TauCeti.IsTangentPlaneField k (e '' S) T' :=
  have := isContinuousRiemannianBundle_vectorSpace V
  (isTangentPlaneField_image_iff (J := 𝓘(ℝ, V)) he he' hSe h).symm.trans
    (isTangentPlaneField_iff_euclidean
      (hS.image_of_locallyLipschitzOn ((he.locallyLipschitzOn_of_isOpen e.open_source).mono hSe)))

end Euclidean

/-! ### Immersed pieces of a rectifiable set -/

section Rectifiable

variable [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T T₁ T₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)}

variable (I) in
/-- **Immersed pieces of a rectifiable set.** A countably `k`-rectifiable null-measurable subset `S`
of `M` is the union of a `μHE[k]`-null set and of the images of countably many measurable sets
`U i ⊆ ℝ^k` under maps `f i` that are differentiable at every point of `U i`, with injective
differential. -/
theorem exists_immersed_cover (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k]) :
    ∃ (t : Set ℕ) (U : t → Set (EuclideanSpace ℝ (Fin k)))
      (f : t → EuclideanSpace ℝ (Fin k) → M), (∀ i, MeasurableSet (U i)) ∧
      (∀ i, ∀ u ∈ U i, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f i) u ∧
        Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (f i) u)) ∧
      (∀ i, f i '' U i ⊆ S) ∧ μHE[k] (S \ ⋃ i, f i '' U i) = 0 := by
  have := isContinuousRiemannianBundle_vectorSpace (EuclideanSpace ℝ (Fin (finrank ℝ E)))
  obtain ⟨t, e, ht, he, he', hcov⟩ := exists_countable_euclidean_charts I 1 M
  have := ht.to_subtype
  have hd (i) : (e i).MDifferentiable I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    ⟨(he i).mdifferentiableOn one_ne_zero, (he' i).mdifferentiableOn one_ne_zero⟩
  have hl (i) := (he i).locallyLipschitzOn_of_isOpen (e i).open_source
  have hl' (i) := (he' i).locallyLipschitzOn_of_isOpen (e i).open_target
  have hsub (i) : S ∩ (e i).source ⊆ (e i).source := inter_subset_right
  -- Take pieces of the images of `S` in the charts, and move them back to `M`.
  choose U f hU hf hfU hnull using fun i ↦
    ((hS.mono inter_subset_left).image_of_locallyLipschitzOn
      ((hl i).mono (hsub i))).exists_immersed_cover ((e i).nullMeasurableSet_image
        ((hl i).hasLusinN_euclideanHausdorffMeasure k)
        (hSm.inter (e i).open_source.measurableSet.nullMeasurableSet) (hsub i))
  have hUt (i n u) (hu : u ∈ U i n) : f i n u ∈ (e i).target ∧ (e i).symm (f i n u) ∈ S := by
    obtain ⟨x, hx, hxu⟩ := hfU i n (mem_image_of_mem _ hu)
    rw [← hxu, (e i).left_inv hx.2]
    exact ⟨(e i).map_source hx.2, hx.1⟩
  have hder (i n u) (hu : u ∈ U i n) := ((hd i).mdifferentiableAt_symm
    (hUt i n u hu).1).hasMFDerivAt.comp u (hf i n u hu).1.mdifferentiableAt.hasMFDerivAt
  obtain ⟨g, hg⟩ := exists_injective_nat (t × ℕ)
  let φ : range g ≃ t × ℕ := (Equiv.ofInjective g hg).symm
  refine ⟨range g, fun j ↦ U (φ j).1 (φ j).2, fun j ↦ (e (φ j).1).symm ∘ f (φ j).1 (φ j).2,
    fun j ↦ hU _ _, fun j u hu ↦ ⟨(hder _ _ u hu).mdifferentiableAt, ?_⟩, ?_, ?_⟩
  · rw [(hder _ _ u hu).mfderiv]
    refine ((hd _).symm.mfderiv_injective (hUt _ _ u hu).1).comp ?_
    exact (congrArg (fun A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦
      Injective A) mfderiv_eq_fderiv).mpr (hf _ _ u hu).2
  · rintro j _ ⟨u, hu, rfl⟩
    exact (hUt _ _ u hu).2
  · refine measure_mono_null (t := ⋃ i, (e i).symm '' (e i '' (S ∩ (e i).source) \
      ⋃ n, f i n '' U i n)) ?_ (measure_iUnion_null fun i ↦ hasLusinN_def.1
        ((hl' i).hasLusinN_euclideanHausdorffMeasure k) _ ?_ (hnull i))
    · rintro x ⟨hxS, hx⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ x)
      refine mem_iUnion.2 ⟨i, e i x, ⟨mem_image_of_mem _ ⟨hxS, hi⟩, fun h ↦ hx ?_⟩,
        (e i).left_inv hi⟩
      obtain ⟨n, u, hu, hux⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨φ.symm (i, n), u, by simpa using hu, ?_⟩
      simp only [Equiv.apply_symm_apply, Function.comp_apply, hux, (e i).left_inv hi]
    · rintro _ ⟨⟨x, hx, rfl⟩, -⟩
      exact (e i).map_source hx.2

/-- **Images of immersed pieces.** Let `f : ℝ^k → M` be differentiable at the points of a measurable
set `U`. Then `f(U)` is countably `k`-rectifiable, and it is measurable when the differential of `f`
is injective at the points of `U`. -/
private theorem image_facts {f : EuclideanSpace ℝ (Fin k) → M} {U : Set (EuclideanSpace ℝ (Fin k))}
    (hU : MeasurableSet U) (hf : ∀ u ∈ U, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I f u) :
    CountablyRectifiable k (f '' U) ∧
      ((∀ u ∈ U, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I f u)) →
        MeasurableSet (f '' U)) := by
  have := isContinuousRiemannianBundle_vectorSpace (EuclideanSpace ℝ (Fin (finrank ℝ E)))
  obtain ⟨t, e, ht, he, he', hcov⟩ := exists_countable_euclidean_charts I 1 M
  have := ht.to_subtype
  have hd (i) : (e i).MDifferentiable I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    ⟨(he i).mdifferentiableOn one_ne_zero, (he' i).mdifferentiableOn one_ne_zero⟩
  have hfc : ContinuousOn f U := fun u hu ↦ (hf u hu).continuousAt.continuousWithinAt
  let U' (i : t) := f ⁻¹' (e i).source ∩ U
  have hU' (i) : MeasurableSet (U' i) :=
    ContinuousOn.measurableSet_preimage_inter hfc hU (e i).open_source.measurableSet
  have hUu : f '' U = ⋃ i, f '' U' i := by
    rw [← image_iUnion, ← iUnion_inter, ← preimage_iUnion, hcov, preimage_univ, univ_inter]
  have hg (i) (u) (hu : u ∈ U' i) :
      HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E)))
        (e i ∘ f) u ((mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) (e i) (f u)).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I f u)) :=
    ((hd i).mdifferentiableAt hu.1).hasMFDerivAt.comp u (hf u hu.2).hasMFDerivAt
  have hgd (i) (u) (hu : u ∈ U' i) :
      HasFDerivWithinAt (e i ∘ f) (fderiv ℝ (e i ∘ f) u) (U' i) u :=
    (hg i u hu).mdifferentiableAt.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  -- Each part of the image is a preimage under the chart, and an image under its inverse.
  have himg (i) : f '' U' i = (e i).symm '' ((e i ∘ f) '' U' i) := by
    rw [image_image]
    exact image_congr fun u hu ↦ ((e i).left_inv hu.1).symm
  have hsub (i) : (e i ∘ f) '' U' i ⊆ (e i).target := by
    rintro _ ⟨u, hu, rfl⟩
    exact (e i).map_source hu.1
  rw [hUu]
  refine ⟨.iUnion fun i ↦ ?_, fun hi ↦ .iUnion fun i ↦ ?_⟩
  · rw [himg]
    exact (CountablyRectifiable.of_hasFDerivWithinAt (hgd i)).image_of_locallyLipschitzOn
      (((he' i).locallyLipschitzOn_of_isOpen (e i).open_target).mono (hsub i))
  · have hm : MeasurableSet ((e i ∘ f) '' U' i) :=
      measurableSet_image_of_injective_fderiv (hU' i) (hgd i) fun u hu ↦ by
        have h : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
            𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) (e i ∘ f) u) := by
          rw [(hg i u hu).mfderiv]
          exact ((hd i).mfderiv_injective hu.1).comp (hi u hu.2)
        exact (congrArg (fun A : EuclideanSpace ℝ (Fin k) →L[ℝ]
          EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦ Injective A) mfderiv_eq_fderiv).mp h
    rw [himg, (e i).symm_image_eq_source_inter_preimage (hsub i), inter_comm]
    exact ContinuousOn.measurableSet_preimage_inter (e i).continuousOn
      (e i).open_source.measurableSet hm

section Image

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {f : N → M} {A : Set N}

/-- `image_facts` for a source manifold `N` of dimension `k`. -/
private theorem image_facts_manifold (hk : finrank ℝ F = k) (hA : MeasurableSet A)
    (hf : ∀ y ∈ A, MDifferentiableAt J I f y) :
    CountablyRectifiable k (f '' A) ∧
      ((∀ y ∈ A, Injective (mfderiv J I f y)) → MeasurableSet (f '' A)) := by
  subst hk
  obtain ⟨t, e, ht, he, he', hcov⟩ := exists_countable_euclidean_charts J 1 N
  have := ht.to_subtype
  have hd (i) : (e i).MDifferentiable J 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ F))) :=
    ⟨(he i).mdifferentiableOn one_ne_zero, (he' i).mdifferentiableOn one_ne_zero⟩
  -- Parametrize the part of `A` in the domain of each chart by a subset of `ℝ^k`.
  let U (i : t) := (e i).symm ⁻¹' A ∩ (e i).target
  have hU (i) : MeasurableSet (U i) := ContinuousOn.measurableSet_preimage_inter
    (e i).symm.continuousOn (e i).open_target.measurableSet hA
  have hUA : f '' A = ⋃ i, (f ∘ (e i).symm) '' U i := by
    refine Subset.antisymm ?_ (iUnion_subset fun i ↦ ?_)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ▸ mem_univ y)
      refine mem_iUnion.2 ⟨i, e i y, ⟨?_, (e i).map_source hi⟩, ?_⟩
      · rwa [mem_preimage, (e i).left_inv hi]
      · rw [Function.comp_apply, (e i).left_inv hi]
    · rintro _ ⟨u, hu, rfl⟩
      exact mem_image_of_mem f hu.1
  have hg (i) (u) (hu : u ∈ U i) := (hf _ hu.1).hasMFDerivAt.comp u
    ((hd i).mdifferentiableAt_symm hu.2).hasMFDerivAt
  have h (i) := image_facts (hU i) fun u hu ↦ (hg i u hu).mdifferentiableAt
  rw [hUA]
  refine ⟨.iUnion fun i ↦ (h i).1, fun hi ↦ .iUnion fun i ↦ (h i).2 fun u hu ↦ ?_⟩
  rw [(hg i u hu).mfderiv]
  exact (hi _ hu.1).comp ((hd i).symm.mfderiv_injective hu.2)

/-- Let `N` be a second countable manifold of dimension `k`. The image of a measurable subset of `N`
under a map to `M` that is differentiable at its points is countably `k`-rectifiable. -/
theorem countablyRectifiable_image_of_mdifferentiableAt (hk : finrank ℝ F = k)
    (hA : MeasurableSet A) (hf : ∀ y ∈ A, MDifferentiableAt J I f y) :
    CountablyRectifiable k (f '' A) :=
  (image_facts_manifold hk hA hf).1

/-- The image of a measurable subset of a second countable manifold under a map to `M` that is
differentiable with injective differential at its points is measurable. -/
theorem measurableSet_image_of_injective_mfderiv (hA : MeasurableSet A)
    (hf : ∀ y ∈ A, MDifferentiableAt J I f y) (hi : ∀ y ∈ A, Injective (mfderiv J I f y)) :
    MeasurableSet (f '' A) :=
  (image_facts_manifold rfl hA hf).2 hi

end Image

namespace IsTangentPlaneField

/-- **Almost everywhere uniqueness of tangent planes.** Tangent plane fields of two sets agree at
almost every point of their intersection, as soon as one of the sets is rectifiable. -/
theorem ae_eq_of_mem_inter (hT₁ : IsTangentPlaneField I k S₁ T₁)
    (hT₂ : IsTangentPlaneField I k S₂ T₂) (hS₁ : CountablyRectifiable k S₁)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hS₂m : NullMeasurableSet S₂ μHE[k]) :
    ∀ᵐ x ∂μHE[k], x ∈ S₁ → x ∈ S₂ → T₁ x = T₂ x := by
  obtain ⟨t, U, f, hU, hf, hfU, hnull⟩ :=
    exists_immersed_cover I (hS₁.mono inter_subset_left) (hS₁m.inter hS₂m)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull, ae_all_iff.2 fun i ↦
    hT₁ (f i) (U i) (hU i) (hf i) ((hfU i).trans inter_subset_left), ae_all_iff.2 fun i ↦
    hT₂ (f i) (U i) (hU i) (hf i) ((hfU i).trans inter_subset_right)] with x hx h₁ h₂ hx₁ hx₂
  obtain ⟨i, u, hu, rfl⟩ : ∃ i, x ∈ f i '' U i :=
    mem_iUnion.1 (by_contra fun h ↦ hx ⟨⟨hx₁, hx₂⟩, h⟩)
  exact (h₁ i u hu rfl).trans (h₂ i u hu rfl).symm

/-- Two tangent plane fields of a rectifiable set agree almost everywhere on it. -/
theorem ae_eq (hT₁ : IsTangentPlaneField I k S T₁) (hT₂ : IsTangentPlaneField I k S T₂)
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k]) :
    ∀ᵐ x ∂μHE[k], x ∈ S → T₁ x = T₂ x :=
  (hT₁.ae_eq_of_mem_inter hT₂ hS hSm hSm).mono fun _ h hx ↦ h hx hx

/-- Almost everywhere on `S`, a tangent plane field takes `k`-dimensional values. -/
theorem ae_finrank_eq (hT : IsTangentPlaneField I k S T) (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) : ∀ᵐ x ∂μHE[k], x ∈ S → finrank ℝ (T x) = k := by
  obtain ⟨t, U, f, hU, hf, hfU, hnull⟩ := exists_immersed_cover I hS hSm
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull, ae_all_iff.2 fun i ↦
    hT (f i) (U i) (hU i) (hf i) (hfU i)] with x hx h hxS
  obtain ⟨i, u, hu, rfl⟩ : ∃ i, x ∈ f i '' U i := mem_iUnion.1 (by_contra fun h ↦ hx ⟨hxS, h⟩)
  rw [h i u hu rfl, LinearMap.finrank_range_of_inj (hf i u hu).2]
  -- The tangent spaces of `ℝ^k` are `ℝ^k`.
  exact finrank_euclideanSpace_fin

end IsTangentPlaneField

end Rectifiable

end Manifold

end TauCeti
