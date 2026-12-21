/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.Analysis.Convex.SimplicialComplex.Relative

/-!
# Geometric refinements of finite abstract complexes

A finite subdivision of the coordinate complex of an abstract simplicial complex `K` has
realization canonically homeomorphic to `|K|`. The homeomorphism identifies the ambient points
of the subdivision with the barycentric coordinate vectors of `K`. This allows subdivisions
chosen geometrically, for example to agree with a prescribed subdivision on a subcomplex, to
be used as triangulations of the original polyhedron.

Reference: Rourke–Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2.
-/

public section

noncomputable section

open Set AbstractSimplicialComplex TauCeti.SetLike

namespace Geometry.SimplicialComplex.IsSubdivision

attribute [local instance] Classical.decEq

variable {ι : Type*} {K : AbstractSimplicialComplex ι}
  {J : Geometry.SimplicialComplex ℝ (ι → ℝ)}

/-- A finite subdivision of the coordinate complex forces the original vertex type to be
finite, since each original coordinate vertex remains a vertex of the subdivision. -/
theorem finite_vertex_type_of_coordinate_subdivision
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) : Finite ι := by
  have hfin : J.vertices.Finite := by
    rw [vertices_eq]
    exact hJ.biUnion fun s _ => s.finite_toSet
  have hrange : (range fun v : ι => Pi.single v (1 : ℝ)).Finite := by
    rw [← vertices_imageComplex (hp := injective_linearExtension_single K)]
    exact hfin.subset h.vertices_subset
  apply (Set.finite_range_iff ?_).mp hrange
  intro i j hij
  by_contra hne
  have hv := congrFun hij i
  simp [hne] at hv

/-- A finite geometric subdivision of the coordinate complex of `K` realizes to the same
polyhedron as `K`, by the map preserving ambient barycentric coordinates. -/
def coordinateRealizationHomeomorph
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) : Realization J.vertexScheme ≃ₜ Realization K := by
  letI := h.finite_vertex_type_of_coordinate_subdivision hJ
  have : Finite J.faces := hJ.to_subtype
  have hspace : J.space = range fun x : Realization K => (x.val : ι → ℝ) := by
    rw [h.space_eq, space_imageComplex]
    exact congrArg range (funext linearExtension_single_apply)
  exact ((J.realizationHomeomorph (locallyFinite_of_finite _)).trans
    (Homeomorph.setCongr hspace)).trans (K.realizationHomeomorphRange (toFinite _)).symm

/-- The geometric refinement homeomorphism preserves the ambient coordinate vector. -/
@[simp]
theorem coe_coordinateRealizationHomeomorph_apply
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) (x : Realization J.vertexScheme) :
    ((h.coordinateRealizationHomeomorph hJ x).val : ι → ℝ) = J.realizationToAmbient x := by
  simp [coordinateRealizationHomeomorph, Homeomorph.trans_apply,
    Homeomorph.setCongr, coe_realizationHomeomorph_apply]

/-- The inverse geometric refinement homeomorphism preserves the ambient coordinate vector. -/
@[simp]
theorem realizationToAmbient_coordinateRealizationHomeomorph_symm_apply
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) (y : Realization K) :
    J.realizationToAmbient ((h.coordinateRealizationHomeomorph hJ).symm y) =
      (y.val : ι → ℝ) := by
  rw [← coe_coordinateRealizationHomeomorph_apply h hJ, Homeomorph.apply_symm_apply]

/-- Every closed simplex of a geometric refinement is carried into a closed face of the
original complex. -/
theorem exists_face_support_subset_coordinateRealizationHomeomorph
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) (ρ : Face J.vertexScheme) :
    ∃ σ : Face K, ∀ x : StandardSimplex ρ.val,
      (h.coordinateRealizationHomeomorph hJ (faceInclusion J.vertexScheme ρ x)).val.support ⊆
        σ.val := by
  let := h.finite_vertex_type_of_coordinate_subdivision hJ
  obtain ⟨t, ht, hρt⟩ := h.exists_convexHull_subset (mem_vertexScheme_iff.mp ρ.property)
  obtain ⟨σ, hσ, hσt⟩ := mem_imageComplex_faces.mp ht
  rw [← hσt] at hρt
  refine ⟨⟨σ, hσ⟩, fun x => ?_⟩
  have hx := Finsupp.mem_convexHull_single_equivFunOnFinite
    (hρt (J.realizationToAmbient_faceInclusion_mem_convexHull ρ x))
  rw [← coe_coordinateRealizationHomeomorph_apply h hJ,
    Finsupp.equivFunOnFinite_symm_coe] at hx
  exact (mem_standardSimplex_iff.mp hx).2.2

/-- On a closed simplex `ρ` of a geometric refinement, the refinement homeomorphism is the
inclusion of a closed simplex `σ` of `K` read through a map `φ` of barycentric coordinates, and it
carries segments in `ρ` to the segments in `σ` between the images of their endpoints. -/
theorem exists_coordinateRealizationHomeomorph_comp_lineMap_eq
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) (ρ : Face J.vertexScheme) :
    ∃ (σ : Face K) (φ : StandardSimplex ρ.val → StandardSimplex σ.val),
      (∀ z, faceInclusion K σ (φ z) =
        h.coordinateRealizationHomeomorph hJ (faceInclusion J.vertexScheme ρ z)) ∧
      ∀ b x, h.coordinateRealizationHomeomorph hJ ∘ faceInclusion J.vertexScheme ρ ∘
        StandardSimplex.lineMap b x = faceInclusion K σ ∘ StandardSimplex.lineMap (φ b) (φ x) := by
  obtain ⟨σ, hs⟩ := h.exists_face_support_subset_coordinateRealizationHomeomorph hJ ρ
  set e := h.coordinateRealizationHomeomorph hJ
  let φ : StandardSimplex ρ.val → StandardSimplex σ.val := fun z =>
    ⟨(e (faceInclusion J.vertexScheme ρ z)).val,
      Realization.mem_convexHull_of_support_subset K _ (hs z)⟩
  have hφ (z : StandardSimplex ρ.val) :
      (φ z : ι →₀ ℝ) = (e (faceInclusion J.vertexScheme ρ z)).val := (rfl)
  -- In ambient coordinates `e` is the linear map `realizationToAmbient`.
  have hcoord (z : StandardSimplex ρ.val) :
      ⇑(e (faceInclusion J.vertexScheme ρ z)).val =
        Finsupp.linearCombination ℝ (Subtype.val : J.vertices → ι → ℝ) (z : J.vertices →₀ ℝ) := by
    rw [coe_coordinateRealizationHomeomorph_apply, realizationToAmbient_apply, faceInclusion_val]
  refine ⟨σ, φ, fun z => faceInclusion_mk_val K σ _ _, fun b x => funext fun t => Subtype.ext ?_⟩
  refine DFunLike.coe_injective ?_
  simp only [Function.comp_apply, faceInclusion_val, StandardSimplex.coe_lineMap, hφ, hcoord,
    AffineMap.lineMap_apply_module, map_add, map_smul, FunLike.coe_add, FunLike.coe_smul]

/-- The geometric refinement homeomorphism preserves inclusions of carriers: if the carrier of
`y` lies in the carrier of `x`, so does the carrier of its image. -/
theorem support_coordinateRealizationHomeomorph_subset
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) {x y : Realization J.vertexScheme}
    (hxy : y.val.support ⊆ x.val.support) :
    (h.coordinateRealizationHomeomorph hJ y).val.support ⊆
      (h.coordinateRealizationHomeomorph hJ x).val.support := by
  set e := h.coordinateRealizationHomeomorph hJ
  -- In barycentric coordinates `e` is the linear extension of its values at the vertices.
  have hlin (z : Realization J.vertexScheme) :
      (e z).val = J.vertexScheme.linearExtension (fun v => ((e (vertex _ v)).val : ι →₀ ℝ)) z := by
    refine DFunLike.coe_injective ?_
    rw [linearExtension_apply, coe_coordinateRealizationHomeomorph_apply,
      realizationToAmbient_apply, ← Finsupp.lcoeFun_apply (R := ℝ),
      Finsupp.apply_linearCombination]
    congr 2
    funext v
    simp [e]
  intro i hi
  rw [hlin, linearExtension_apply, Finsupp.linearCombination_apply] at hi
  obtain ⟨v, hv, hvi⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hi)
  rw [hlin]
  exact support_subset_support_linearExtension (fun v => e (vertex _ v)) (hxy hv)
    (Finsupp.support_smul hvi)

end Geometry.SimplicialComplex.IsSubdivision
