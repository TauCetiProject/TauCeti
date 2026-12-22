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
import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision.Map

/-!
# Geometric refinements of finite abstract complexes

A finite subdivision of the coordinate complex of an abstract simplicial complex `K` has
realization canonically homeomorphic to `|K|`. The homeomorphism identifies the ambient points
of the subdivision with the barycentric coordinate vectors of `K`. This allows subdivisions
chosen geometrically, for example to agree with a prescribed subdivision on a subcomplex, to
be used as triangulations of the original polyhedron.

A finite subdivision of the coordinate complex of a complex `L` relabelled into `K` extends to a
finite subdivision of the coordinate complex of `K` whose part over `|L|` is a copy of it, with
compatible refinement homeomorphisms
(`Geometry.SimplicialComplex.IsSubdivision.exists_comp_realizationMap_ofMapLE_eq`). The copy is
the image under extension by zero along the vertex map, and the extension is the relative
subdivision theorem `Geometry.SimplicialComplex.IsSubdivision.exists_finite_extension`.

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

/-! ### Extending a refinement of a relabelled subcomplex -/

namespace Geometry.SimplicialComplex.IsSubdivision

attribute [local instance] Classical.decEq

open Function
open _root_.PreAbstractSimplicialComplex (SimplicialMap)
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap (mem_range_realizationMap_ofMapLE_iff)

variable {ι α : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex α}
  {f : α ↪ ι}

/-- Extension by zero along `f` sends the coordinate vertex of `a` to that of `f a`. -/
private theorem extendByZero_single (a : α) :
    Function.ExtendByZero.linearMap ℝ ℝ f (Pi.single a 1) = Pi.single (f a) 1 := by
  funext i
  rw [Function.ExtendByZero.linearMap_apply]
  by_cases hi : ∃ b, f b = i
  · obtain ⟨b, rfl⟩ := hi
    simp only [f.injective.extend_apply, Pi.single_apply, f.injective.eq_iff]
  · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, Pi.single_eq_of_ne]
    rintro rfl
    exact hi ⟨a, rfl⟩

/-- Read in barycentric coordinates, relabelling along an injective vertex map `f` is extension
by zero along `f`. -/
private theorem coe_realizationMap_ofMapLE
    (hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex)
    (y : Realization L) :
    (((SimplicialMap.ofMapLE f hL).realizationMap y).val : ι → ℝ) =
      Function.ExtendByZero.linearMap ℝ ℝ f (y.val : α → ℝ) := by
  rw [← linearExtension_single_apply (K := K), linearExtension_realizationMap,
    ← linearExtension_single_apply (K := L) y, linearExtension_apply, linearExtension_apply,
    Finsupp.apply_linearCombination]
  refine congrArg (fun p => Finsupp.linearCombination ℝ p y.val) (funext fun a => ?_)
  rw [Function.comp_apply, Function.comp_apply, SimplicialMap.coe_ofMapLE, extendByZero_single]

/-- The coordinate complex of `L` and its subdivision `JL`, carried by extension by zero along
`f` into the coordinate space of `K`, extend to a finite subdivision `J` of the coordinate complex
of `K`: the images of the faces of `JL` are faces of `J`, and they are the faces of `J` whose
vertices lie in the image of `|JL|`. -/
private theorem exists_isSubdivision_and_image_mem_faces [Finite ι]
    (hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex)
    {JL : Geometry.SimplicialComplex ℝ (α → ℝ)}
    (h : JL.IsSubdivision (L.imageComplex _ (injective_linearExtension_single L)))
    (hJL : JL.faces.Finite) :
    ∃ J : Geometry.SimplicialComplex ℝ (ι → ℝ),
      J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)) ∧ J.faces.Finite ∧
      (∀ t ∈ JL.faces, t.image (Function.ExtendByZero.linearMap ℝ ℝ f) ∈ J.faces) ∧
      ∀ s ∈ J.faces, (s : Set (ι → ℝ)) ⊆ Function.ExtendByZero.linearMap ℝ ℝ f '' JL.space →
        ∃ t ∈ JL.faces, Function.ExtendByZero.linearMap ℝ ℝ f '' (t : Set (α → ℝ)) = s := by
  set T := Function.ExtendByZero.linearMap ℝ ℝ f
  have hT : Injective T := Function.extend_injective f.injective (0 : ι → ℝ)
  set q : α → ι → ℝ := fun a => Pi.single (f a) 1
  have hTq : T ∘ (fun a : α => Pi.single a (1 : ℝ)) = q := funext extendByZero_single
  -- Over `|L|`, the vertex data `q` read off the coordinates of `K` is `T` of those of `L`.
  have hq : Injective (L.linearExtension q) := fun y y' hyy' => by
    rw [← hTq, linearExtension_apply, linearExtension_apply, ← Finsupp.apply_linearCombination,
      ← Finsupp.apply_linearCombination, ← linearExtension_apply, ← linearExtension_apply,
      linearExtension_single_apply, linearExtension_single_apply] at hyy'
    exact Subtype.ext (DFunLike.coe_injective (hT hyy'))
  set Lc := L.imageComplex _ (injective_linearExtension_single L)
  set Kc := K.imageComplex _ (injective_linearExtension_single K)
  have hTL : InjOn T Lc.space := injOn_space_imageComplex hq hTq
  have haffL : ∀ s ∈ Lc.faces, ∃ a : (α → ℝ) →ᵃ[ℝ] (ι → ℝ), EqOn T a (convexHull ℝ (s : Set _)) :=
    fun _ _ => ⟨T.toAffineMap, fun _ _ => rfl⟩
  -- The image `A` of the coordinate complex of `L` under `T` is a subcomplex of that of `K`.
  set A := Lc.map T hTL haffL
  have hAK : A ≤ Kc := by
    intro t ht
    rw [show A = L.imageComplex q hq from map_imageComplex hq hTq, mem_imageComplex_faces] at ht
    obtain ⟨σ, hσ, hσt⟩ := ht
    refine mem_imageComplex_faces.mpr ⟨σ.image f, hL ⟨σ, hσ, rfl⟩, ?_⟩
    rw [Finset.coe_image, image_image]
    exact hσt
  -- Transport `JL` along `T` and extend it to a subdivision of the coordinate complex of `K`.
  set JT := JL.map T (hTL.mono h.space_eq.le)
    (simplexwise_affine_of_convexHull_subset h.exists_convexHull_subset haffL)
  have hJT : JT.IsSubdivision A := h.map
  have hKf : Kc.faces.Finite := finite_faces_imageComplex_iff.2 (toFinite _)
  have hJTf : JT.faces.Finite := finite_faces_map_iff.2 hJL
  -- `exists_finite_extension` is stated for normed spaces, so it needs `Fintype ι`; keep that
  -- instance out of the rest of the proof, whose decidable equality on `ι → ℝ` is classical.
  obtain ⟨J, hJ, hJA, hJf⟩ : ∃ J : Geometry.SimplicialComplex ℝ (ι → ℝ), J.IsSubdivision Kc ∧
      J.restrict A.space = JT ∧ J.faces.Finite := by
    have := Fintype.ofFinite ι
    exact hJT.exists_finite_extension hAK hKf hJTf
  have hspace : T '' JL.space = A.space := by rw [← hJT.space_eq, space_map]
  refine ⟨J, hJ, hJf, fun t ht => ?_, fun s hs hsA => ?_⟩
  · have hJT : t.image T ∈ JT.faces := image_mem_map_faces ht
    rw [← hJA] at hJT
    exact (mem_restrict_faces.mp hJT).1
  · have hsJT : s ∈ JT.faces := by
      rw [← hJA]
      exact mem_restrict_faces.mpr ⟨hs, hspace ▸ hsA⟩
    exact mem_map_faces.mp hsJT

variable (hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex)
  {JL : Geometry.SimplicialComplex ℝ (α → ℝ)} {J : Geometry.SimplicialComplex ℝ (ι → ℝ)}
  (hJL : JL.IsSubdivision (L.imageComplex _ (injective_linearExtension_single L)))
  (hJLf : JL.faces.Finite)
  (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
  (hJf : J.faces.Finite) {g : JL.vertices ↪ J.vertices}
  (hg : JL.vertexScheme.toPreAbstractSimplicialComplex.map g ≤
    J.vertexScheme.toPreAbstractSimplicialComplex)
  (hgT : ∀ v, (g v : ι → ℝ) = Function.ExtendByZero.linearMap ℝ ℝ f v)

include hgT in
/-- When the vertex map `g` is extension by zero along `f`, the refinement homeomorphisms commute
with the relabellings `g` and `f`, since in coordinates all four maps are linear. -/
private theorem coordinateRealizationHomeomorph_comp_realizationMap_eq :
    hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g hg).realizationMap =
      (SimplicialMap.ofMapLE f hL).realizationMap ∘ hJL.coordinateRealizationHomeomorph hJLf := by
  funext x
  refine Subtype.ext (DFunLike.coe_injective ?_)
  rw [Function.comp_apply, Function.comp_apply, coe_coordinateRealizationHomeomorph_apply,
    coe_realizationMap_ofMapLE, coe_coordinateRealizationHomeomorph_apply,
    realizationToAmbient_apply, realizationToAmbient_apply, SimplicialMap.realizationMap_val,
    Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
  exact congrArg (Finsupp.linearCombination ℝ · x.val) (funext fun v => by
    rw [Function.comp_apply, Function.comp_apply, SimplicialMap.coe_ofMapLE, hgT])

include hJL hgT in
/-- A vertex of `J` which the refinement homeomorphism sends over `|L|` is the image under
`g` of a vertex of `JL`, when the faces of `J` over `T(|JL|)` are images of faces of `JL`. -/
private theorem mem_range_of_mem_range_realizationMap
    (hface : ∀ s ∈ J.faces,
      (s : Set (ι → ℝ)) ⊆ Function.ExtendByZero.linearMap ℝ ℝ f '' JL.space →
        ∃ t ∈ JL.faces, Function.ExtendByZero.linearMap ℝ ℝ f '' (t : Set (α → ℝ)) = s)
    {v : J.vertices} (hv : hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
      range (SimplicialMap.ofMapLE f hL).realizationMap) :
    v ∈ range g := by
  obtain ⟨y, hy⟩ := hv
  have hc : (((SimplicialMap.ofMapLE f hL).realizationMap y).val : ι → ℝ) =
      ((hJ.coordinateRealizationHomeomorph hJf (vertex _ v)).val : ι → ℝ) := by rw [hy]
  rw [coe_realizationMap_ofMapLE, coe_coordinateRealizationHomeomorph_apply,
    realizationToAmbient_vertex] at hc
  have hvJL : (y.val : α → ℝ) ∈ JL.space := by
    rw [hJL.space_eq, space_imageComplex]
    exact ⟨y, linearExtension_single_apply y⟩
  obtain ⟨t, ht, htv⟩ := hface {(v : ι → ℝ)} (mem_vertices.mp v.property) (by
    rw [Finset.coe_singleton, singleton_subset_iff, ← hc]
    exact mem_image_of_mem _ hvJL)
  obtain ⟨w, hw⟩ := JL.nonempty_of_mem_faces ht
  have hwv : Function.ExtendByZero.linearMap ℝ ℝ f w = v := by
    have := mem_image_of_mem (Function.ExtendByZero.linearMap ℝ ℝ f) (Finset.mem_coe.mpr hw)
    rwa [htv, Finset.coe_singleton, mem_singleton_iff] at this
  exact ⟨⟨w, mem_vertices_of_mem_faces ht hw⟩, Subtype.ext ((hgT _).trans hwv)⟩

include hgT in
/-- A face of `J` all of whose vertices are images under `g` is the image of a face of `JL`, when
the faces of `J` over `T(|JL|)` are images of faces of `JL`. -/
private theorem mem_map_of_subset_range
    (hface : ∀ s ∈ J.faces,
      (s : Set (ι → ℝ)) ⊆ Function.ExtendByZero.linearMap ℝ ℝ f '' JL.space →
        ∃ t ∈ JL.faces, Function.ExtendByZero.linearMap ℝ ℝ f '' (t : Set (α → ℝ)) = s)
    {ρ : Finset J.vertices} (hρ : ρ ∈ J.vertexScheme) (hρg : (ρ : Set J.vertices) ⊆ range g) :
    ρ ∈ JL.vertexScheme.toPreAbstractSimplicialComplex.map g := by
  obtain ⟨s, hs, hsρ⟩ := hface _ (mem_vertexScheme_iff.mp hρ) (by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨u, rfl⟩ := hρg hv
    exact ⟨u, mem_space_iff.mpr ⟨{(u : α → ℝ)}, mem_vertices.mp u.property, by simp⟩,
      (hgT u).symm⟩)
  obtain ⟨σ, hσ, rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.mp hs
  refine ⟨σ, hσ, Finset.map_injective (Embedding.subtype (· ∈ J.vertices))
    (Finset.coe_injective ?_)⟩
  rw [← hsρ]
  ext x
  simp only [Finset.coe_map, Finset.coe_image, Embedding.coe_subtype, mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, ⟨u, hu, rfl⟩, (hgT u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨g u, ⟨u, hu, rfl⟩, hgT u⟩

omit hgT

/-- **Extending a refinement of a relabelled subcomplex.** Let `L` be relabelled into a complex
`K` on a finite vertex type along an injective vertex map `f`, so that `|L|` is a subpolyhedron of
`|K|` through the relabelling map `j`. Every finite subdivision `JL` of the coordinate complex of
`L` extends to a finite subdivision `J` of the coordinate complex of `K`, in the following sense.
There is an injective map `g` from the vertices of `JL` to those of `J`, relabelling `JL` into `J`,
such that

* the refinement homeomorphisms are compatible: `e_J ∘ g = j ∘ e_JL` on realizations;
* the vertices of `J` in the image of `g` are those that `e_J` sends into the image of `j`;
* every face of `J` whose vertices are in the image of `g` is the image of a face of `JL`.

So `J` refines `K` as prescribed over `|L|`, and the part of `J` over `|L|` is a copy of `JL`. This
is the relative subdivision theorem in the form used to carry a subdivision chosen on the part of
an embedded complex lying in one coordinate chart back to the whole complex. -/
theorem exists_comp_realizationMap_ofMapLE_eq [Finite ι] :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite) (g : JL.vertices ↪ J.vertices)
      (hg : JL.vertexScheme.toPreAbstractSimplicialComplex.map g ≤
        J.vertexScheme.toPreAbstractSimplicialComplex),
      hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g hg).realizationMap =
          (SimplicialMap.ofMapLE f hL).realizationMap ∘ hJL.coordinateRealizationHomeomorph hJLf ∧
      (∀ v, v ∈ range g ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
          range (SimplicialMap.ofMapLE f hL).realizationMap) ∧
      ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g →
        ρ ∈ JL.vertexScheme.toPreAbstractSimplicialComplex.map g := by
  set T := Function.ExtendByZero.linearMap ℝ ℝ f
  obtain ⟨J, hJ, hJf, himage, hface⟩ := exists_isSubdivision_and_image_mem_faces hL hJL hJLf
  have hTv (v : JL.vertices) : T v ∈ J.vertices := by
    have := himage _ (mem_vertices.mp v.property)
    rwa [Finset.image_singleton] at this
  let g : JL.vertices ↪ J.vertices := ⟨fun v => ⟨T v, hTv v⟩, fun v w hvw =>
    Subtype.ext (Function.extend_injective f.injective (0 : ι → ℝ) (congrArg Subtype.val hvw))⟩
  have hgT (v : JL.vertices) : (g v : ι → ℝ) = T v := rfl
  have hg : JL.vertexScheme.toPreAbstractSimplicialComplex.map g ≤
      J.vertexScheme.toPreAbstractSimplicialComplex := by
    rintro _ ⟨ρ, hρ, rfl⟩
    refine mem_vertexScheme_iff.mpr ?_
    convert himage _ (mem_vertexScheme_iff.mp hρ) using 1
    ext x
    simp only [Finset.mem_map, Finset.mem_image, Embedding.coe_subtype]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨g v, ⟨v, hv, rfl⟩, rfl⟩
  have hsq := coordinateRealizationHomeomorph_comp_realizationMap_eq hL hJL hJLf hJ hJf hg hgT
  refine ⟨J, hJ, hJf, g, hg, hsq, fun v => ⟨?_, mem_range_of_mem_range_realizationMap hL hJL hJ hJf
    hgT hface⟩, fun ρ hρ hρg => mem_map_of_subset_range hgT hface hρ hρg⟩
  rintro ⟨w, rfl⟩
  refine ⟨hJL.coordinateRealizationHomeomorph hJLf (vertex _ w), ?_⟩
  have := congrFun hsq (vertex _ w)
  rw [Function.comp_apply, Function.comp_apply, SimplicialMap.realizationMap_vertex,
    SimplicialMap.coe_ofMapLE] at this
  exact this.symm

end Geometry.SimplicialComplex.IsSubdivision
