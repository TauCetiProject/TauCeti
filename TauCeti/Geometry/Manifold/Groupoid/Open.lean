/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Basic
public import TauCeti.Geometry.Manifold.Instances.Comap.Basic
import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph
import TauCeti.Topology.CategoryTheory.Functor.Groupoid

/-!
# Open subgroupoids of Lie groupoids

A functor identifying the objects and total arrows with open subspaces of a Lie groupoid
induces a Lie groupoid structure on its domain. The subgroupoid need not be full. In particular,
this applies to the unit components of the source fibres, where some arrows between the same
objects can be missing.

The topological structure comes from `CategoryTheory.Functor.isTopologicalGroupoid_of_isInducing`.
We use the charts of `IsLocalHomeomorph.chartedSpaceComap` on both spaces, so both inclusion
maps are local diffeomorphisms. The source submersion has the same model complement as in the
ambient groupoid. Hausdorffness is inherited separately on each source fibre.
-/

public section

open Topology TauCeti
open scoped ContDiff Manifold

namespace CategoryTheory.Functor

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  {C D : Type*} [Category C] [IsGroupoid C] [Category D] [IsGroupoid D]
  [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
  [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]
  [TopologicalSpace (Quiver.Total D)] [ChartedSpace H' (Quiver.Total D)]
  [IsManifold J ∞ (Quiver.Total D)] [IsLieGroupoid I J D]

open IsLieGroupoid

private theorem isSubmersion_source_of_isLocalDiffeomorph
    [ChartedSpace H C] [IsManifold I ∞ C] [ChartedSpace H' (Quiver.Total C)]
    [IsManifold J ∞ (Quiver.Total C)] [IsTopologicalGroupoid C] (F : C ⥤ D)
    (hobj : IsLocalDiffeomorph I I ∞ F.obj)
    (harr : IsLocalDiffeomorph J J ∞ F.toPrefunctor.mapTotal) :
    Manifold.IsSubmersion J I ∞ (Quiver.Total.left : Quiver.Total C → C) := by
  have h : Manifold.IsSubmersion J I ∞
      (F.obj ∘ (Quiver.Total.left : Quiver.Total C → C)) :=
    harr.isSubmersion_comp (isSubmersion_source (I := I) (J := J) (C := D))
  -- Use the local inverse on objects to recover the source with a fixed complement.
  refine ((Manifold.isSubmersionOfComplement_iff (F := h.complement)).mpr
    fun a ↦ ?_).isSubmersion
  refine ((hobj a.left).localInverse_isLocalDiffeomorphAt.comp_isSubmersionAtOfComplement
    (f := F.obj ∘ (Quiver.Total.left : Quiver.Total C → C)) (x := a)
    (h.isSubmersionOfComplement_complement.isSubmersionAt a)).congr_of_eventuallyEq ?_
  exact (hobj a.left).localInverse_eventuallyEq_left.comp_tendsto
    IsTopologicalGroupoid.continuous_source.continuousAt

/-- A functor embedding both objects and arrows as open subspaces pulls back the ambient Lie
groupoid structure along these embeddings. -/
theorem isLieGroupoid_of_isOpenEmbedding (F : C ⥤ D) (h₀ : IsOpenEmbedding F.obj)
    (h₁ : IsOpenEmbedding F.toPrefunctor.mapTotal) :
    letI := h₀.isLocalHomeomorph.chartedSpaceComap (H := H)
    letI := h₁.isLocalHomeomorph.chartedSpaceComap (H := H')
    letI := h₀.isLocalHomeomorph.isManifold_chartedSpaceComap (I := I) (n := ∞)
    letI := h₁.isLocalHomeomorph.isManifold_chartedSpaceComap (I := J) (n := ∞)
    IsLieGroupoid I J C := by
  let := h₀.isLocalHomeomorph.chartedSpaceComap (H := H)
  let := h₁.isLocalHomeomorph.chartedSpaceComap (H := H')
  let := h₀.isLocalHomeomorph.isManifold_chartedSpaceComap (I := I) (n := ∞)
  let := h₁.isLocalHomeomorph.isManifold_chartedSpaceComap (I := J) (n := ∞)
  have := isTopologicalGroupoid I J D
  have := F.isTopologicalGroupoid_of_isInducing h₀.isInducing h₁.isInducing
  have := t2Space_objects (I := I) (J := J) (C := D)
  have := secondCountableTopology_arrows (I := I) (J := J) (C := D)
  have hobj := h₀.isLocalHomeomorph.isLocalDiffeomorph_chartedSpaceComap (I := I) (n := ∞)
  have harr := h₁.isLocalHomeomorph.isLocalDiffeomorph_chartedSpaceComap (I := J) (n := ∞)
  have hs := F.isSubmersion_source_of_isLocalDiffeomorph I J hobj harr
  have hi : ContMDiff J J ∞ fun a : Quiver.Total C ↦
      (⟨a.right, a.left, CategoryTheory.inv a.hom⟩ : Quiver.Total C) := by
    refine (harr.comp_contMDiff_iff IsTopologicalGroupoid.continuous_inverse).mp ?_
    refine ((contMDiff_inverse (I := I) (J := J) (C := D)).comp harr.contMDiff).congr ?_
    rintro ⟨x, y, f⟩
    rw [Function.comp_apply, Function.comp_apply, Prefunctor.mapTotal_mk, Prefunctor.mapTotal_mk]
    simp
  refine ⟨h₀.isEmbedding.t2Space, h₁.isEmbedding.secondCountableTopology, hs, ?_, hi,
    contMDiff_composablePairs_comp_of_contMDiff hs hi ?_, ?_⟩
  · refine (harr.comp_contMDiff_iff IsTopologicalGroupoid.continuous_unit).mp ?_
    exact ((contMDiff_unit (I := I) (J := J) (C := D)).comp hobj.contMDiff).congr fun x ↦ by simp
  · intro _ a b ha hb h
    have hc := (harr.contMDiff.comp ha).totalComp I J D le_rfl (harr.contMDiff.comp hb)
      (fun p ↦ congrArg F.obj (h p))
    have he (u v : Quiver.Total C) (e : u.right = v.left) :
        (F.toPrefunctor.mapTotal u).comp (F.toPrefunctor.mapTotal v) (congrArg F.obj e) =
          F.toPrefunctor.mapTotal (u.comp v e) := by
      rcases u with ⟨x, y, f⟩
      rcases v with ⟨z, w, g⟩
      cases e
      simp
    have hd := hc.congr (f₁ := F.toPrefunctor.mapTotal ∘ fun p ↦ (a p).comp (b p) (h p))
      fun p ↦ (he (a p) (b p) (h p)).symm
    exact (harr.comp_contMDiff_iff (h₁.isInducing.continuous_iff.mpr hd.continuous)).mp hd
  · intro x
    have := t2Space_sourceFiber (I := I) (J := J) (C := D) (F.obj x)
    exact T2Space.of_injective_continuous
      (f := fun a : {a : Quiver.Total C // a.left = x} ↦
        (⟨F.toPrefunctor.mapTotal a.val, congrArg F.obj a.property⟩ :
          {b : Quiver.Total D // b.left = F.obj x}))
      (fun _ _ e ↦ Subtype.ext (h₁.injective (congrArg Subtype.val e)))
      ((h₁.continuous.comp continuous_subtypeVal).subtype_mk _)

end CategoryTheory.Functor
