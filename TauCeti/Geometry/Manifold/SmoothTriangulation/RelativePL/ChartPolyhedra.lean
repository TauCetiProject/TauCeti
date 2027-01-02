/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.Polyhedra
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.PL.Coords

/-!
# PL comparison on closed chart cores
-/

section

public section

noncomputable section

open Set Function AbstractSimplicialComplex TauCeti.SetLike

namespace TauCeti

attribute [local instance] Classical.decEq

variable {ι M E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : AbstractSimplicialComplex ι}

/-- The simplices on which the chart perturbation is linear contain a finite subcomplex
covering the whole preimage of the chart core. One linear map, given by the chart values
at the vertices, represents the rectified parametrization on this subcomplex. -/
theorem exists_linear_chart_subcomplex {F : Realization K → M} (chart : M → E)
    (T : Set M) (A : Set E)
    (h : ∀ ρ : Face K, (∃ z, F (faceInclusion K ρ z) ∈ T ∩ chart ⁻¹' A) →
      ∀ z : StandardSimplex ρ.val, F (faceInclusion K ρ z) ∈ T ∧
        chart (F (faceInclusion K ρ z)) = ∑ a : ρ.val, z.val a • chart (F (vertex K a))) :
    let C := K.imageComplex _ (injective_linearExtension_single K)
    letI := Fintype.ofFinite ι
    ∃ (D : Geometry.SimplicialComplex ℝ (ι → ℝ)) (l : (ι → ℝ) →L[ℝ] E),
      D ≤ C ∧ D.faces.Finite ∧
      (∀ x : Realization K, (x.val : ι → ℝ) ∈ D.space →
        F x ∈ T ∧ l x.val = chart (F x)) ∧
      ∀ x : Realization K, F x ∈ T ∩ chart ⁻¹' A → (x.val : ι → ℝ) ∈ D.space := by
  classical
  let _ := Fintype.ofFinite ι
  let C := K.imageComplex _ (injective_linearExtension_single K)
  let p (v : ι) := chart (F (vertex K v))
  let l := ((Finsupp.linearCombination ℝ p).comp
    (Finsupp.linearEquivFunOnFinite ℝ ℝ ι).symm.toLinearMap).toContinuousLinearMap
  have hl (x : Realization K) : l x.val = K.secantMap (chart ∘ F) x := by
    change Finsupp.linearCombination ℝ p (Finsupp.equivFunOnFinite.symm x.val) = _
    simp only [Finsupp.equivFunOnFinite_symm_coe, Finsupp.linearCombination_apply,
      secantMap_apply, p,
      comp_apply]
  let c (x : Realization K) : ι → ℝ := x.val
  let Q := c '' {x | F x ∈ T ∧ l x.val = chart (F x)}
  let D := C.restrictConvexHull Q
  have hDC : D ≤ C := Geometry.SimplicialComplex.restrictConvexHull_le
  have hCf : C.faces.Finite := finite_faces_imageComplex_iff.2 (toFinite _)
  refine ⟨D, l, hDC, hCf.subset hDC, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := (Geometry.SimplicialComplex.space_restrictConvexHull_subset hx).2
    exact (injective_realization_coe K hyx) ▸ hy
  · intro x hx
    let ρ := carrier K x
    obtain ⟨u, hu⟩ := mem_range_faceInclusion_carrier K x
    have hρ := h ρ ⟨u, hu.symm ▸ hx⟩
    let s := ρ.val.image (fun v => Pi.single v (1 : ℝ))
    have hs : s ∈ C.faces :=
      mem_imageComplex_faces.2 ⟨ρ.val, ρ.property, Finset.coe_image.symm⟩
    have hsub : convexHull ℝ (s : Set (ι → ℝ)) ⊆ Q := by
      intro y hy
      simp only [s, Finset.coe_image] at hy
      obtain ⟨z, hz, rfl⟩ := exists_support_subset_coe_eq_of_mem_convexHull ρ.property hy
      have hz' : z ∈ range (faceInclusion K ρ) := (mem_range_faceInclusion_iff K ρ z).2 hz
      obtain ⟨w, rfl⟩ := hz'
      refine ⟨faceInclusion K ρ w, ⟨(hρ w).1, ?_⟩, rfl⟩
      rw [hl, secantMap_faceInclusion, (hρ w).2]
      rfl
    refine Geometry.SimplicialComplex.mem_space_iff.2 ⟨s,
      Geometry.SimplicialComplex.mem_restrictConvexHull_faces.mpr ⟨hs, hsub⟩, ?_⟩
    simpa only [s, Finset.coe_image, ρ, carrier_val] using coe_mem_convexHull_support x

end TauCeti

end

end

end

section

public section

noncomputable section

open Set Function _root_.AbstractSimplicialComplex TauCeti.SetLike

namespace TauCeti

attribute [local instance] Classical.decEq

variable {ι κ E M : Type*} [Finite ι] [Finite κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}

open Geometry.SimplicialComplex
  (exists_isSubdivision_space_restrictConvexHull_preimage_and_isPLOn_comp)

/-- On a closed convex polyhedron inside the chart target, rectilinearity on the closed
simplices meeting it implies a PL comparison. Its source is an actual finite polyhedron
in the original source coordinates for this step. -/
theorem exists_chartCore_isPLOnCoords {F : Realization K ≃ₜ M} {G : Realization L ≃ₜ M}
    (e : PartialEquiv M E) {A : Set E} (hA : IsConvexPolyhedron A) (hAt : A ⊆ e.target)
    (hF : ∀ ρ : Face K, (∃ z, F (faceInclusion K ρ z) ∈ e.source ∩ e ⁻¹' A) →
      ∀ z : StandardSimplex ρ.val, F (faceInclusion K ρ z) ∈ e.source ∧
        e (F (faceInclusion K ρ z)) = ∑ a : ρ.val, z.val a • e (F (vertex K a)))
    (hG : ∀ ρ : Face L, (∃ z, G (faceInclusion L ρ z) ∈ e.source ∩ e ⁻¹' A) →
      ∀ z : StandardSimplex ρ.val, G (faceInclusion L ρ z) ∈ e.source ∧
        e (G (faceInclusion L ρ z)) = ∑ a : ρ.val, z.val a • e (G (vertex L a))) :
    let S := F ⁻¹' (e.source ∩ e ⁻¹' A)
    ∃ Q : Geometry.SimplicialComplex ℝ (ι → ℝ), Q.faces.Finite ∧
      Q.space = (fun x : Realization K => (x.val : ι → ℝ)) '' S ∧
      AbstractSimplicialComplex.IsPLOnCoords (F.trans G.symm) S := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  obtain ⟨D, l, hD, hDf, hl, hcover⟩ := exists_linear_chart_subcomplex e e.source A hF
  obtain ⟨D', l', hD', hD'f, hl', hcover'⟩ := exists_linear_chart_subcomplex e e.source A hG
  let inv (w : E) := ((G.symm (e.symm w)).val : κ → ℝ)
  have hleft : LeftInvOn inv l' D'.space := by
    intro z hz
    have hzL := Geometry.SimplicialComplex.space_mono hD' hz
    rw [L.space_imageComplex_single] at hzL
    obtain ⟨x, rfl⟩ := hzL
    have hx := hl' x hz
    simp only [inv, hx.2, e.left_inv hx.1, Homeomorph.symm_apply_apply]
  have hrange : A ⊆ l' '' D'.space := by
    intro w hw
    have hgt := hAt hw
    have hx : G (G.symm (e.symm w)) ∈ e.source ∩ e ⁻¹' A := by
      simp only [Homeomorph.apply_symm_apply, mem_inter_iff, mem_preimage, e.right_inv hgt]
      exact ⟨e.map_target hgt, hw⟩
    have hd := hcover' _ hx
    refine ⟨(G.symm (e.symm w)).val, hd, ?_⟩
    rw [(hl' _ hd).2, Homeomorph.apply_symm_apply, e.right_inv hgt]
  obtain ⟨J, _, hJf, hJ, hcomp⟩ :=
    exists_isSubdivision_space_restrictConvexHull_preimage_and_isPLOn_comp
      (f := l) (g := l')
      hDf hD'f (isPLOn_continuousAffineMap l.toContinuousAffineMap _)
      (isPLOn_continuousAffineMap l'.toContinuousAffineMap _) hA hrange hleft
  let Q := J.restrictConvexHull (l ⁻¹' A)
  have hQ : Q.space =
    (fun x : Realization K => (x.val : ι → ℝ)) '' (F ⁻¹' (e.source ∩ e ⁻¹' A)) := by
    rw [show Q.space = _ from hJ]
    ext z
    constructor
    · intro ⟨hz, hzA⟩
      have hzK := Geometry.SimplicialComplex.space_mono hD hz
      rw [K.space_imageComplex_single] at hzK
      obtain ⟨x, rfl⟩ := hzK
      refine ⟨x, ⟨(hl x hz).1, ?_⟩, rfl⟩
      change e (F x) ∈ A
      rw [← (hl x hz).2]
      exact hzA
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hcover x hx, ?_⟩
      change l x.val ∈ A
      rw [(hl x (hcover x hx)).2]
      exact hx.2
  refine ⟨Q, hJf.subset Geometry.SimplicialComplex.restrictConvexHull_le, hQ, ?_⟩
  refine AbstractSimplicialComplex.isPLOnCoords_iff.mpr ⟨inv ∘ l, hQ ▸ hcomp, fun x hx => ?_⟩
  simp only [comp_apply, inv, (hl x (hcover x hx)).2, e.left_inv hx.1, Homeomorph.trans_apply]

end TauCeti

end

end

end

section

public section

open Set Function AbstractSimplicialComplex TauCeti.SetLike
open PreAbstractSimplicialComplex (SimplicialMap)

namespace TauCeti

attribute [local instance] Classical.decEq

variable {α ι κ E M : Type*} [Finite α] [Finite ι] [Finite κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  {B : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ}

/-- The synchronized homeomorphisms compare by a PL map on the union of the retained
matching and the newly rectified closed chart core. The union is a genuine finite polyhedron
in the current source coordinates. -/
theorem exists_matched_union_chart_core [DecidableEq ι] [DecidableEq κ] {i : α ↪ ι} {j : α ↪ κ}
    (hi : B.toPreAbstractSimplicialComplex.map i ≤ K.toPreAbstractSimplicialComplex)
    (hj : B.toPreAbstractSimplicialComplex.map j ≤ L.toPreAbstractSimplicialComplex)
    {F : Realization K ≃ₜ M} {G : Realization L ≃ₜ M}
    (hmatch : ∀ z, F ((SimplicialMap.ofMapLE i hi).realizationMap z) =
      G ((SimplicialMap.ofMapLE j hj).realizationMap z))
    (e : PartialEquiv M E) {A : Set E} (hA : IsConvexPolyhedron A) (hAt : A ⊆ e.target)
    (hF : ∀ ρ : Face K, (∃ z, F (faceInclusion K ρ z) ∈ e.source ∩ e ⁻¹' A) →
      ∀ z : StandardSimplex ρ.val, F (faceInclusion K ρ z) ∈ e.source ∧
        e (F (faceInclusion K ρ z)) = ∑ a : ρ.val, z.val a • e (F (vertex K a)))
    (hG : ∀ ρ : Face L, (∃ z, G (faceInclusion L ρ z) ∈ e.source ∩ e ⁻¹' A) →
      ∀ z : StandardSimplex ρ.val, G (faceInclusion L ρ z) ∈ e.source ∧
        e (G (faceInclusion L ρ z)) = ∑ a : ρ.val, z.val a • e (G (vertex L a))) :
    let S := range (SimplicialMap.ofMapLE i hi).realizationMap ∪ F ⁻¹' (e.source ∩ e ⁻¹' A)
    ∃ D : Geometry.SimplicialComplex ℝ (ι → ℝ), D.faces.Finite ∧
      D.space = (fun x : Realization K => (x.val : ι → ℝ)) '' S ∧
      TauCeti.AbstractSimplicialComplex.IsPLOnCoords (F.trans G.symm) S := by
  have hp z : (F.trans G.symm) ((SimplicialMap.ofMapLE i hi).realizationMap z) =
      (SimplicialMap.ofMapLE j hj).realizationMap z := by
    rw [Homeomorph.trans_apply, hmatch, Homeomorph.symm_apply_apply]
  obtain ⟨P, hPf, hP, hPpl⟩ :=
    TauCeti.AbstractSimplicialComplex.exists_isPLOnCoords_range_ofMapLE hi hj hp
  obtain ⟨Q, hQf, hQ, hQpl⟩ := exists_chartCore_isPLOnCoords e hA hAt hF hG
  exact hPpl.exists_union_finite_polyhedra hQpl hPf hQf hP hQ

end TauCeti

end

end
