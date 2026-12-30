/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane.Field
import TauCeti.Geometry.Manifold.ExtChartAt.Euclidean.Cover
import TauCeti.Geometry.Manifold.Measure.Image
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.MeasureTheory.Rectifiable.ImmersedCover
import TauCeti.Geometry.MeasureTheory.Rectifiable.Manifold
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Function.LusinN.Hausdorff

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

If `M` is second countable, a rectifiable null-measurable set is covered by countably many of its
immersed pieces, up to a null set (`TauCeti.Manifold.exists_immersed_cover`). Therefore tangent
plane fields of two null-measurable sets, one of them rectifiable, agree almost everywhere on the
intersection of the sets (`TauCeti.Manifold.IsTangentPlaneField.ae_eq_of_mem_inter`). The notion
depends on `S` only up to null sets (`TauCeti.Manifold.IsTangentPlaneField.mono_ae`) and, for
null-measurable sets, can be checked on the sets of a countable union
(`TauCeti.Manifold.isTangentPlaneField_iUnion_iff`).

## References

* H. Federer, *Geometric Measure Theory*, 3.2.
* L. Simon, *Lectures on Geometric Measure Theory*, §11 and §15.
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
For a countably `k`-rectifiable null-measurable `S` in a finite-dimensional second countable
Riemannian manifold without boundary this determines `T` almost everywhere on `S`
(`TauCeti.Manifold.IsTangentPlaneField.ae_eq`). -/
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

/-- A tangent plane field of a set is one of every set contained in it up to a null set. -/
theorem mono_ae (hT : IsTangentPlaneField I k S T) (h : S₁ ≤ᵐ[μHE[k]] S) :
    IsTangentPlaneField I k S₁ T := by
  intro f U hU hf hfU
  have hfc : ContinuousOn f U := fun u hu ↦ (hf u hu).1.continuousAt.continuousWithinAt
  -- Remove from `U` the preimage of a measurable null set containing `S₁ \ S`.
  let Z := toMeasurable μHE[k] (S₁ \ S)
  have hZ : μHE[k] Z = 0 := (measure_toMeasurable _).trans (ae_subset.1 h)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ, hT f (f ⁻¹' Zᶜ ∩ U)
    (hfc.measurableSet_preimage_inter hU (measurableSet_toMeasurable _ _).compl)
    (fun u hu ↦ hf u hu.2) (by
      rintro _ ⟨u, hu, rfl⟩
      exact by_contra fun hS ↦
        hu.1 (subset_toMeasurable _ _ ⟨hfU (mem_image_of_mem f hu.2), hS⟩))] with x hxZ hx u hu hux
  exact hx u ⟨fun h ↦ hxZ (hux ▸ h), hu⟩ hux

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

/-- **Tangent plane fields of a countable union.** A field is tangent to the union of countably many
null-measurable sets exactly when it is tangent to each of them. -/
theorem isTangentPlaneField_iUnion_iff {ι : Type*} [Countable ι] {S : ι → Set M}
    (hS : ∀ i, NullMeasurableSet (S i) μHE[k]) :
    IsTangentPlaneField I k (⋃ i, S i) T ↔ ∀ i, IsTangentPlaneField I k (S i) T := by
  refine ⟨fun h i ↦ h.mono (subset_iUnion S i), fun h f U hU hf hfU ↦ ?_⟩
  have hfc : ContinuousOn f U := fun u hu ↦ (hf u hu).1.continuousAt.continuousWithinAt
  -- Up to null sets the `S i` are measurable, and cut `U` into pieces of the `S i`.
  choose A hAS hA hAe using fun i ↦ (hS i).exists_measurable_subset_ae_eq
  filter_upwards [ae_all_iff.2 fun i ↦ (hAe i).mem_iff, ae_all_iff.2 fun i ↦ h i f (f ⁻¹' A i ∩ U)
    (hfc.measurableSet_preimage_inter hU (hA i)) (fun u hu ↦ hf u hu.2) (by
      rintro _ ⟨u, hu, rfl⟩
      exact hAS i hu.1)] with x hxA hx u hu hux
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hfU (mem_image_of_mem f hu))
  exact hx i u ⟨by rw [mem_preimage, hux, hxA i, ← hux]; exact hi, hu⟩ hux

end Definition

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
      Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (e.symm ∘ f) u) :=
    injective_mfderiv_comp (hd.symm.mfderiv_injective (hfS u hu).1) (hf u hu).2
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

/-- **Comparison with approximate tangent planes.** On a rectifiable subset of a Euclidean space,
the tangent plane fields defined by immersed pieces are those defined by approximate tangent
planes. -/
theorem isTangentPlaneField_iff_euclidean {S : Set V} {T : V → Submodule ℝ V}
    (hS : CountablyRectifiable k S) :
    IsTangentPlaneField 𝓘(ℝ, V) k S T ↔ TauCeti.IsTangentPlaneField k S T := by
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
        injective_mfderiv_iff_injective_fderiv.2 (hf n u hu).2⟩) ((hsub n).trans hA)]
      with x hx h₀ h hxA
    obtain ⟨n, u, hu, rfl⟩ : ∃ n, x ∈ f n '' U n :=
      mem_iUnion.1 (by_contra fun h ↦ hx ⟨hxA, h⟩)
    rw [h₀ n u hu rfl]
    exact ((h n u hu rfl).trans (range_mfderiv_eq_range_fderiv _ _)).symm
  · intro hT f U hU hf hfU
    refine (hT.ae_eq_range_fderiv hU (f' := fderiv ℝ f)
      (fun u hu ↦ (hf u hu).1.differentiableAt.hasFDerivAt.hasFDerivWithinAt)
      (fun u hu ↦ injective_mfderiv_iff_injective_fderiv.1 (hf u hu).2) hfU).mono
        fun x hx u hu hux ↦ ?_
    subst hux
    exact (hx u hu rfl).trans (range_mfderiv_eq_range_fderiv _ _).symm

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
  (isTangentPlaneField_image_iff (J := 𝓘(ℝ, V)) he he' hSe h).symm.trans
    (isTangentPlaneField_iff_euclidean
      (hS.image_of_locallyLipschitzOn ((he.locallyLipschitzOn_of_isOpen e.open_source).mono hSe)))

end Euclidean

/-! ### Uniqueness -/

section Rectifiable

variable [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T T₁ T₂ : ∀ x : M, Submodule ℝ (TangentSpace I x)}

namespace IsTangentPlaneField

/-- **Almost everywhere uniqueness of tangent planes.** Tangent plane fields of two null-measurable
sets agree at almost every point of the intersection of the sets, as soon as one of the sets is
rectifiable. -/
theorem ae_eq_of_mem_inter (hT₁ : IsTangentPlaneField I k S₁ T₁)
    (hT₂ : IsTangentPlaneField I k S₂ T₂) (hS₁ : CountablyRectifiable k S₁)
    (hS₁m : NullMeasurableSet S₁ μHE[k]) (hS₂m : NullMeasurableSet S₂ μHE[k]) :
    ∀ᵐ x ∂μHE[k], x ∈ S₁ → x ∈ S₂ → T₁ x = T₂ x := by
  obtain ⟨ι, _, U, f, hU, hf, hfU, hnull⟩ :=
    exists_immersed_cover I (hS₁.mono inter_subset_left) (hS₁m.inter hS₂m)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull, ae_all_iff.2 fun i ↦
    hT₁ (f i) (U i) (hU i) (hf i) ((hfU i).trans inter_subset_left), ae_all_iff.2 fun i ↦
    hT₂ (f i) (U i) (hU i) (hf i) ((hfU i).trans inter_subset_right)] with x hx h₁ h₂ hx₁ hx₂
  obtain ⟨i, u, hu, rfl⟩ : ∃ i, x ∈ f i '' U i :=
    mem_iUnion.1 (by_contra fun h ↦ hx ⟨⟨hx₁, hx₂⟩, h⟩)
  exact (h₁ i u hu rfl).trans (h₂ i u hu rfl).symm

/-- Two tangent plane fields of a rectifiable null-measurable set agree almost everywhere on it. -/
theorem ae_eq (hT₁ : IsTangentPlaneField I k S T₁) (hT₂ : IsTangentPlaneField I k S T₂)
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k]) :
    ∀ᵐ x ∂μHE[k], x ∈ S → T₁ x = T₂ x :=
  (hT₁.ae_eq_of_mem_inter hT₂ hS hSm hSm).mono fun _ h hx ↦ h hx hx

/-- Almost everywhere on a rectifiable null-measurable set `S`, a tangent plane field of `S` takes
`k`-dimensional values. -/
theorem ae_finrank_eq (hT : IsTangentPlaneField I k S T) (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) : ∀ᵐ x ∂μHE[k], x ∈ S → finrank ℝ (T x) = k := by
  obtain ⟨ι, _, U, f, hU, hf, hfU, hnull⟩ := exists_immersed_cover I hS hSm
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull, ae_all_iff.2 fun i ↦
    hT (f i) (U i) (hU i) (hf i) (hfU i)] with x hx h hxS
  obtain ⟨i, u, hu, rfl⟩ : ∃ i, x ∈ f i '' U i := mem_iUnion.1 (by_contra fun h ↦ hx ⟨hxS, h⟩)
  rw [h i u hu rfl, LinearMap.finrank_range_of_inj (hf i u hu).2]
  -- The tangent spaces of `ℝ^k` are `ℝ^k`.
  exact finrank_euclideanSpace_fin

end IsTangentPlaneField

/-! ### Immersed manifolds -/

section Immersion

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {f : N → M} {A : Set N}
  {f' : ∀ y, TangentSpace J y →L[ℝ] TangentSpace I (f y)}

/-- **Tangent planes of an immersed manifold.** Let `N` be a second countable manifold without
boundary, of dimension `k`, and let `f : N → M` have an injective differential `f' y` within `A` at
every point `y` of a measurable set `A` with `f(A) ⊆ S`. Then at almost every `x`, the plane of a
tangent plane field of `S` is the range of `f' y` for every `y ∈ A` over `x`. In particular two
sheets of `f` through `x` have the same tangent plane there, for almost every `x`. -/
theorem IsTangentPlaneField.ae_eq_range_mfderiv (hT : IsTangentPlaneField I (finrank ℝ F) S T)
    (hA : MeasurableSet A) (hf : ∀ y ∈ A, HasMFDerivWithinAt J I f A y (f' y))
    (hi : ∀ y ∈ A, Injective (f' y)) (hS : f '' A ⊆ S) :
    ∀ᵐ x ∂μHE[finrank ℝ F], ∀ y ∈ A, f y = x → T (f y) = (f' y).range := by
  obtain ⟨s, a, hs, ha, ha', hacov⟩ := exists_countable_euclidean_charts J 1 N
  obtain ⟨t, e, ht, he, he', hecov⟩ := exists_countable_euclidean_charts I 1 M
  have := hs.to_subtype
  have := ht.to_subtype
  have hda (i) : (a i).MDifferentiable J 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ F))) :=
    ⟨(ha i).mdifferentiableOn one_ne_zero, (ha' i).mdifferentiableOn one_ne_zero⟩
  have hde (j) : (e j).MDifferentiable I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    ⟨(he j).mdifferentiableOn one_ne_zero, (he' j).mdifferentiableOn one_ne_zero⟩
  have hfc : ContinuousOn f A := fun y hy ↦ (hf y hy).continuousWithinAt
  -- The image of `T` under the differential of the chart `e j`.
  let T' (j) (z : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
      Submodule ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    (T ((e j).symm z)).map (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E)))
      (e j) ((e j).symm z)).toLinearMap
  have hTe (j x) (hx : x ∈ (e j).source) : T' j (e j x) = (T x).map (mfderiv I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) (e j) x).toLinearMap :=
    congrArg (β := Submodule ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))))
      (fun x' : M ↦ (T x').map (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E)))
        (e j) x').toLinearMap) ((e j).left_inv hx)
  -- In the charts `a i` and `e j` the statement is the one for Euclidean spaces.
  have hae (i j) := ((isTangentPlaneField_iff_chart (he j) (he' j)
    ((countablyRectifiable_image_of_hasMFDerivWithinAt rfl hf).mono
      (inter_subset_left (t := (e j).source))) inter_subset_right
      fun x hx ↦ hTe j x hx.2).1 (hT.mono (inter_subset_left.trans hS))).ae_eq_range_fderiv
    ((a i).continuousOn_symm.measurableSet_preimage_inter (a i).open_target.measurableSet
      (hfc.measurableSet_preimage_inter hA (e j).open_source.measurableSet))
    (fun u hu ↦ hasFDerivWithinAt_comp_charts (hda i) (hde j) hu (hf _ hu.1.2))
    (fun u hu ↦ ((hde j).mfderiv_injective hu.1.1).comp
      ((hi _ hu.1.2).comp ((hda i).symm.mfderiv_injective hu.2))) (by
    rintro _ ⟨u, hu, rfl⟩
    exact mem_image_of_mem _ ⟨mem_image_of_mem f hu.1.2, hu.1.1⟩)
  have hae' (i j) := (((he' j).locallyLipschitzOn_of_isOpen
    (e j).open_target).hasLusinN_euclideanHausdorffMeasure (finrank ℝ F)).ae_comp_of_leftInvOn
      (e j).mapsTo (e j).leftInvOn ((hae i j).mono fun z hz _ ↦ hz)
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hae' i)] with x hx y hy hyx
  subst hyx
  obtain ⟨i, hyi⟩ := mem_iUnion.1 (hacov ▸ mem_univ y)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hecov ▸ mem_univ (f y))
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ (a i).target, (a i).symm u = y :=
    ⟨a i y, (a i).map_source hyi, (a i).left_inv hyi⟩
  have h := hx i j hj u ⟨⟨hj, hy⟩, hu⟩ rfl
  rw [hTe j _ hj] at h
  refine Submodule.map_injective_of_injective ((hde j).mfderiv_injective hj) (h.trans ?_)
  refine (LinearMap.range_comp _ _).trans (congrArg (Submodule.map _) ?_)
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 ((hda i).symm.mfderiv_surjective hu))

end Immersion

end Rectifiable

end Manifold

end TauCeti
