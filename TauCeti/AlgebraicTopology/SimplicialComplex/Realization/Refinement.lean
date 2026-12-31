/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex.VertexScheme
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Coordinates
import TauCeti.Analysis.Convex.SimplicialComplex.Relative
import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision.Map
import TauCeti.LinearAlgebra.ExtendByZero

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

Two relabelled subcomplexes `L` and `L'` with disjoint vertex images can be refined together:
finite subdivisions of their coordinate complexes extend to one finite subdivision of the
coordinate complex of `K` with a copy of each over the corresponding subpolyhedron
(`Geometry.SimplicialComplex.IsSubdivision.exists_comp_realizationMap_ofMapLE_eq_of_disjoint`).
This uses the relative subdivision theorem for disjoint subcomplexes,
`Geometry.SimplicialComplex.exists_finite_extension_of_pairwise_disjoint`. With the trivial
subdivision of `L'` it refines `K` over `|L|` without changing `L'`: the part of `J` over `|L'|` is
then a copy of `L'` itself, relabelled along an embedding of its vertices
(`IsSubdivision.exists_comp_realizationMap_ofMapLE_eq_and_comp_eq_of_disjoint`).
The proof reads a copy of a geometric complex spanned by vertex data of a complex `L₀` as a copy
of `L₀` itself (`IsSubdivision.exists_comp_realizationMap_ofMapLE_eq_of_imageComplex`).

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
  have hrange : (range fun v : ι => Pi.single v (1 : ℝ)).Finite := by
    rw [← vertices_imageComplex (hp := injective_linearExtension_single K)]
    exact (finite_vertices hJ).subset h.vertices_subset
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

/-- In barycentric coordinates, the geometric refinement homeomorphism is the linear extension
of its values at the vertices: it is linear on every closed simplex of the refinement. -/
theorem val_coordinateRealizationHomeomorph_eq_linearExtension
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) (z : Realization J.vertexScheme) :
    (h.coordinateRealizationHomeomorph hJ z).val = J.vertexScheme.linearExtension
      (fun v => (h.coordinateRealizationHomeomorph hJ (vertex _ v)).val) z := by
  refine DFunLike.coe_injective ?_
  rw [linearExtension_apply, coe_coordinateRealizationHomeomorph_apply,
    realizationToAmbient_apply, ← Finsupp.lcoeFun_apply (R := ℝ),
    Finsupp.apply_linearCombination]
  congr 2
  funext v
  simp

/-- The geometric refinement homeomorphism preserves inclusions of carriers: if the carrier of
`y` lies in the carrier of `x`, so does the carrier of its image. -/
theorem support_coordinateRealizationHomeomorph_subset
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) {x y : Realization J.vertexScheme}
    (hxy : y.val.support ⊆ x.val.support) :
    (h.coordinateRealizationHomeomorph hJ y).val.support ⊆
      (h.coordinateRealizationHomeomorph hJ x).val.support := by
  set e := h.coordinateRealizationHomeomorph hJ
  have hlin := val_coordinateRealizationHomeomorph_eq_linearExtension h hJ
  intro i hi
  rw [hlin, linearExtension_apply, Finsupp.linearCombination_apply] at hi
  obtain ⟨v, hv, hvi⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hi)
  rw [hlin]
  exact support_subset_support_linearExtension (fun v => e (vertex _ v)) (hxy hv)
    (Finsupp.support_smul hvi)

/-- **Closed simplices of a refinement over a subcomplex.** Let `S` be a simplicial complex on the
vertices of `K` (a family of finite sets closed under nonempty subsets) which contains every face
of `K` whose closed simplex contains a point with a property `P`, and let `x` be a point of a closed
simplex `ρ` of a finite geometric refinement `J` of `K`, with refinement homeomorphism `e`, such
that `e x` has property `P`. Then the support of `e y` lies in `S` for every point `y` of the
closed simplex `ρ`. -/
theorem support_mem_of_support_subset
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) {S : PreAbstractSimplicialComplex ι} {P : Realization K → Prop}
    (hP : ∀ σ : Face K, (∃ z, P (faceInclusion K σ z)) → σ.val ∈ S)
    {ρ : Finset J.vertices} (hρ : ρ ∈ J.vertexScheme) {x : Realization J.vertexScheme}
    (hxρ : x.val.support ⊆ ρ) (hxP : P (h.coordinateRealizationHomeomorph hJ x))
    {y : Realization J.vertexScheme} (hyρ : y.val.support ⊆ ρ) :
    (h.coordinateRealizationHomeomorph hJ y).val.support ∈ S := by
  set e := h.coordinateRealizationHomeomorph hJ
  obtain ⟨σ, hσ⟩ := h.exists_face_support_subset_coordinateRealizationHomeomorph hJ ⟨ρ, hρ⟩
  -- The closed simplex of `ρ` is carried into the closed simplex of `σ`, which contains `e x`.
  have hin (z : Realization J.vertexScheme) (hz : z.val.support ⊆ ρ) :
      (e z).val.support ⊆ σ := by
    simpa only [faceInclusion_mk_val] using
      hσ ⟨z.val, Realization.mem_convexHull_of_support_subset _ z hz⟩
  have hσS : σ.val ∈ S := hP σ
    ⟨⟨(e x).val, Realization.mem_convexHull_of_support_subset K _ (hin x hxρ)⟩, by
      rwa [faceInclusion_mk_val]⟩
  exact (S.isRelLowerSet_faces hσS).2 (hin y hyρ) (support_nonempty K _)

open _root_.PreAbstractSimplicialComplex (SimplicialMap) in
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap (mem_range_realizationMap_ofMapLE_iff) in
/-- **Faces of a refinement over a relabelled subcomplex.** Let `L` be relabelled into `K` along
a vertex map with realization map `j`, and let a complex `C` be relabelled into a finite
geometric refinement `J` of `K`, with refinement homeomorphism `e`, along `g`, so that the vertices
of `J` in the image of `g` are those which `e` sends into the image of `j`, and every face of `J`
with vertices in the image of `g` is the image of a face of `C`. Suppose that every closed simplex
of `K` containing a point with a property `P` is the image of a face of `L`. Then every closed
simplex of `J` whose image under `e` contains a point with property `P` is the image of a face of
`C`. -/
theorem mem_map_of_forall_face
    (h : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
    (hJ : J.faces.Finite) {α : Type*} {L : AbstractSimplicialComplex α} {f : α → ι}
    {hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex}
    {γ : Type*} {C : AbstractSimplicialComplex γ} {g : γ → J.vertices}
    (hrange : ∀ v, v ∈ range g ↔ h.coordinateRealizationHomeomorph hJ (vertex _ v) ∈
      range (SimplicialMap.ofMapLE f hL).realizationMap)
    (hface : ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g →
      ρ ∈ C.toPreAbstractSimplicialComplex.map g)
    {P : Realization K → Prop}
    (hP : ∀ σ : Face K, (∃ z, P (faceInclusion K σ z)) →
      σ.val ∈ L.toPreAbstractSimplicialComplex.map f)
    (ρ : Face J.vertexScheme)
    (hρ : ∃ z, P (h.coordinateRealizationHomeomorph hJ (faceInclusion _ ρ z))) :
    ρ.val ∈ C.toPreAbstractSimplicialComplex.map g := by
  obtain ⟨z, hz⟩ := hρ
  -- The closed simplex of `ρ` lies in a closed simplex of `K` containing a point with property
  -- `P`, so its vertices lie over `|L|`.
  refine hface ρ.val ρ.property fun v hv => ?_
  rw [hrange, mem_range_realizationMap_ofMapLE_iff]
  exact h.support_mem_of_support_subset hJ hP ρ.property
    ((mem_range_faceInclusion_iff _ ρ _).mp ⟨z, rfl⟩) hz
    (by rwa [support_vertex, Finset.singleton_subset_iff])

end Geometry.SimplicialComplex.IsSubdivision

/-! ### Extending a refinement of a relabelled subcomplex -/

namespace Geometry.SimplicialComplex.IsSubdivision

attribute [local instance] Classical.decEq

open Function
open _root_.PreAbstractSimplicialComplex (SimplicialMap)
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap (mem_range_realizationMap_ofMapLE_iff
  realizationMap_ofMapLE_coe_eq_extendByZero)

variable {ι α : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex α}
  {f : α ↪ ι}

/-- Over `|L|`, the coordinate vertices of `K` at the images of the vertices of `L` read the
barycentric coordinates of `L` extended by zero along `f`. -/
private theorem linearExtension_single_comp_eq
    (hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex)
    (y : Realization L) :
    L.linearExtension (fun a => Pi.single (f a) (1 : ℝ)) y =
      Function.ExtendByZero.linearMap ℝ ℝ f (y.val : α → ℝ) := by
  rw [← realizationMap_ofMapLE_coe_eq_extendByZero hL, ← linearExtension_single_apply (K := K),
    linearExtension_realizationMap, SimplicialMap.coe_ofMapLE]
  rfl

/-- The coordinate complex of `L` and its subdivision `JL`, carried by extension by zero `T` along
`f` into the coordinate space of `K`, are a subcomplex `A` of the coordinate complex of `K`, with
`|A| = T(|JL|)`, and a finite subdivision `JT` of `A`. Every complex `J` restricting to `JT` over
`|A|` contains the images of the faces of `JL`, and these are the faces of `J` whose vertices lie
in `T(|JL|)`. -/
private theorem exists_le_and_isSubdivision
    (hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex)
    {JL : Geometry.SimplicialComplex ℝ (α → ℝ)}
    (h : JL.IsSubdivision (L.imageComplex _ (injective_linearExtension_single L)))
    (hJL : JL.faces.Finite) :
    ∃ A JT : Geometry.SimplicialComplex ℝ (ι → ℝ),
      A ≤ K.imageComplex _ (injective_linearExtension_single K) ∧ JT.IsSubdivision A ∧
      JT.faces.Finite ∧ Function.ExtendByZero.linearMap ℝ ℝ f '' JL.space = A.space ∧
      ∀ J : Geometry.SimplicialComplex ℝ (ι → ℝ), J.restrict A.space = JT →
        (∀ t ∈ JL.faces, t.image (Function.ExtendByZero.linearMap ℝ ℝ f) ∈ J.faces) ∧
        ∀ s ∈ J.faces, (s : Set (ι → ℝ)) ⊆ Function.ExtendByZero.linearMap ℝ ℝ f '' JL.space →
          ∃ t ∈ JL.faces, Function.ExtendByZero.linearMap ℝ ℝ f '' (t : Set (α → ℝ)) = s := by
  set T := Function.ExtendByZero.linearMap ℝ ℝ f
  have hT : Injective T := Function.ExtendByZero.linearMap_injective ℝ f.injective
  set q : α → ι → ℝ := fun a => Pi.single (f a) 1
  have hTq : T ∘ (fun a : α => Pi.single a (1 : ℝ)) = q :=
    funext fun a => Function.ExtendByZero.linearMap_single ℝ f.injective a 1
  -- Over `|L|`, the vertex data `q` read off the coordinates of `K` is `T` of those of `L`.
  have hq : Injective (L.linearExtension q) := fun y y' hyy' => by
    rw [linearExtension_single_comp_eq hL, linearExtension_single_comp_eq hL] at hyy'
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
  have hspace : T '' JL.space = A.space := by rw [← hJT.space_eq, space_map]
  refine ⟨A, JT, hAK, hJT, finite_faces_map_iff.2 hJL, hspace, fun J hJA =>
    ⟨fun t ht => ?_, fun s hs hsA => ?_⟩⟩
  · have hJT : t.image T ∈ JT.faces := image_mem_map_faces ht
    rw [← hJA] at hJT
    exact (mem_restrict_faces.mp hJT).1
  · have hsJT : s ∈ JT.faces := by
      rw [← hJA]
      exact mem_restrict_faces.mpr ⟨hs, hspace ▸ hsA⟩
    exact mem_map_faces.mp hsJT

/-- Points of `|JL|` and of `|JL'|`, extended by zero along vertex maps with disjoint ranges, are
distinct: each has a nonzero coordinate, which the other extension by zero sends to zero. -/
private theorem disjoint_image_space {β : Type*} {L' : AbstractSimplicialComplex β} {f' : β ↪ ι}
    (hff' : Disjoint (range f) (range f')) {JL : Geometry.SimplicialComplex ℝ (α → ℝ)}
    {JL' : Geometry.SimplicialComplex ℝ (β → ℝ)}
    (h : JL.IsSubdivision (L.imageComplex _ (injective_linearExtension_single L)))
    (h' : JL'.IsSubdivision (L'.imageComplex _ (injective_linearExtension_single L'))) :
    Disjoint (Function.ExtendByZero.linearMap ℝ ℝ f '' JL.space)
      (Function.ExtendByZero.linearMap ℝ ℝ f' '' JL'.space) := by
  rw [h.space_eq, h'.space_eq, space_imageComplex, space_imageComplex, Set.disjoint_left]
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩ ⟨_, ⟨y', rfl⟩, hyy'⟩
  obtain ⟨a, ha⟩ := support_nonempty L y
  have hya := congrFun hyy' (f a)
  rw [linearExtension_single_apply, linearExtension_single_apply,
    Function.ExtendByZero.linearMap_apply_of_injective ℝ f.injective,
    Function.ExtendByZero.linearMap_apply_of_notMem_range ℝ _
      (hff'.notMem_of_mem_left (mem_range_self a))] at hya
  exact Finsupp.mem_support_iff.mp ha hya.symm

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
    realizationMap_ofMapLE_coe_eq_extendByZero, coe_coordinateRealizationHomeomorph_apply,
    realizationToAmbient_apply, realizationToAmbient_apply, SimplicialMap.realizationMap_val,
    Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
  exact congrArg (Finsupp.linearCombination ℝ · x.val) (funext fun v => by
    rw [Function.comp_apply, Function.comp_apply, SimplicialMap.coe_ofMapLE, hgT])

include hgT in
/-- Relabelling a set of vertices of `JL` along `g` and reading it in `ι → ℝ` is extending its
points by zero along `f`. -/
private theorem map_image_subtype_eq_image (ρ : Finset JL.vertices) :
    (ρ.image g).map (Embedding.subtype (· ∈ J.vertices)) =
      (ρ.map (Embedding.subtype (· ∈ JL.vertices))).image
        (Function.ExtendByZero.linearMap ℝ ℝ f) := by
  rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun v _ => hgT v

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
  rw [realizationMap_ofMapLE_coe_eq_extendByZero, coe_coordinateRealizationHomeomorph_apply,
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
  rw [← hsρ, ← Finset.coe_image, ← map_image_subtype_eq_image hgT]

omit hgT

/-- A subdivision `J` of the coordinate complex of `K` containing the images under extension by
zero `T` of the faces of `JL`, these being the faces of `J` with vertices in `T(|JL|)`, carries a
copy of `JL`: extension by zero relabels `JL` into `J`, compatibly with the refinement
homeomorphisms and the relabelling along `f`, onto the vertices of `J` over `|L|` and onto the faces
of `J` with vertices among them. -/
private theorem exists_embedding_of_image_mem_faces
    (himage : ∀ t ∈ JL.faces, t.image (Function.ExtendByZero.linearMap ℝ ℝ f) ∈ J.faces)
    (hface : ∀ s ∈ J.faces,
      (s : Set (ι → ℝ)) ⊆ Function.ExtendByZero.linearMap ℝ ℝ f '' JL.space →
        ∃ t ∈ JL.faces, Function.ExtendByZero.linearMap ℝ ℝ f '' (t : Set (α → ℝ)) = s) :
    ∃ (g : JL.vertices ↪ J.vertices)
      (hg : JL.vertexScheme.toPreAbstractSimplicialComplex.map g ≤
        J.vertexScheme.toPreAbstractSimplicialComplex),
      hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g hg).realizationMap =
          (SimplicialMap.ofMapLE f hL).realizationMap ∘ hJL.coordinateRealizationHomeomorph hJLf ∧
      (∀ v, v ∈ range g ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
          range (SimplicialMap.ofMapLE f hL).realizationMap) ∧
      ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g →
        ρ ∈ JL.vertexScheme.toPreAbstractSimplicialComplex.map g := by
  set T := Function.ExtendByZero.linearMap ℝ ℝ f
  have hTv (v : JL.vertices) : T v ∈ J.vertices := by
    have := himage _ (mem_vertices.mp v.property)
    rwa [Finset.image_singleton] at this
  let g : JL.vertices ↪ J.vertices := ⟨fun v => ⟨T v, hTv v⟩, fun v w hvw =>
    Subtype.ext (Function.ExtendByZero.linearMap_injective ℝ f.injective
      (congrArg Subtype.val hvw))⟩
  have hgT (v : JL.vertices) : (g v : ι → ℝ) = T v := rfl
  have hg : JL.vertexScheme.toPreAbstractSimplicialComplex.map g ≤
      J.vertexScheme.toPreAbstractSimplicialComplex := by
    rintro _ ⟨ρ, hρ, rfl⟩
    refine mem_vertexScheme_iff.mpr ?_
    dsimp only
    rw [map_image_subtype_eq_image hgT]
    exact himage _ (mem_vertexScheme_iff.mp hρ)
  have hsq := coordinateRealizationHomeomorph_comp_realizationMap_eq hL hJL hJLf hJ hJf hg hgT
  refine ⟨g, hg, hsq, fun v => ⟨?_, mem_range_of_mem_range_realizationMap hL hJL hJ hJf
    hgT hface⟩, fun ρ hρ hρg => mem_map_of_subset_range hgT hface hρ hρg⟩
  rintro ⟨w, rfl⟩
  refine ⟨hJL.coordinateRealizationHomeomorph hJLf (vertex _ w), ?_⟩
  have := congrFun hsq (vertex _ w)
  rw [Function.comp_apply, Function.comp_apply, SimplicialMap.realizationMap_vertex,
    SimplicialMap.coe_ofMapLE] at this
  exact this.symm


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
  obtain ⟨A, JT, hAK, hJT, hJTf, -, hJ'⟩ := exists_le_and_isSubdivision hL hJL hJLf
  -- `exists_finite_extension` is stated for normed spaces, so it needs `Fintype ι`; keep that
  -- instance out of the rest of the proof, whose decidable equality on `ι → ℝ` is classical.
  obtain ⟨J, hJ, hJA, hJf⟩ : ∃ J : Geometry.SimplicialComplex ℝ (ι → ℝ),
      J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)) ∧
        J.restrict A.space = JT ∧ J.faces.Finite := by
    have := Fintype.ofFinite ι
    exact hJT.exists_finite_extension hAK (finite_faces_imageComplex_iff.2 (toFinite _)) hJTf
  obtain ⟨himage, hface⟩ := hJ' J hJA
  exact ⟨J, hJ, hJf, exists_embedding_of_image_mem_faces hL hJL hJLf hJ hJf himage hface⟩

/-- **Extending refinements of two disjoint relabelled subcomplexes.** Let `L` and `L'` be
relabelled into a complex `K` on a finite vertex type along injective vertex maps `f` and `f'` with
disjoint ranges, so that `|L|` and `|L'|` are disjoint subpolyhedra of `|K|`. Finite subdivisions
`JL` and `JL'` of their coordinate complexes extend together to one finite subdivision `J` of the
coordinate complex of `K`: the part of `J` over `|L|` is a copy of `JL` and the part over `|L'|` a
copy of `JL'`, each in the sense of
`Geometry.SimplicialComplex.IsSubdivision.exists_comp_realizationMap_ofMapLE_eq`.

Taking for `JL'` the coordinate complex of `L'` itself keeps `L'` unchanged while `L` is subdivided
as prescribed. This is the form of the relative subdivision theorem which changes an embedded
complex only near a coordinate chart. -/
theorem exists_comp_realizationMap_ofMapLE_eq_of_disjoint [Finite ι] {β : Type*}
    {L' : AbstractSimplicialComplex β} {f' : β ↪ ι}
    (hL' : L'.toPreAbstractSimplicialComplex.map f' ≤ K.toPreAbstractSimplicialComplex)
    (hff' : Disjoint (range f) (range f')) {JL' : Geometry.SimplicialComplex ℝ (β → ℝ)}
    (hJL' : JL'.IsSubdivision (L'.imageComplex _ (injective_linearExtension_single L')))
    (hJL'f : JL'.faces.Finite) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite),
      (∃ (g : JL.vertices ↪ J.vertices)
        (hg : JL.vertexScheme.toPreAbstractSimplicialComplex.map g ≤
          J.vertexScheme.toPreAbstractSimplicialComplex),
        hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g hg).realizationMap =
            (SimplicialMap.ofMapLE f hL).realizationMap ∘ hJL.coordinateRealizationHomeomorph hJLf ∧
        (∀ v, v ∈ range g ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
            range (SimplicialMap.ofMapLE f hL).realizationMap) ∧
        ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g →
          ρ ∈ JL.vertexScheme.toPreAbstractSimplicialComplex.map g) ∧
      ∃ (g' : JL'.vertices ↪ J.vertices)
        (hg' : JL'.vertexScheme.toPreAbstractSimplicialComplex.map g' ≤
          J.vertexScheme.toPreAbstractSimplicialComplex),
        hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g' hg').realizationMap =
            (SimplicialMap.ofMapLE f' hL').realizationMap ∘
              hJL'.coordinateRealizationHomeomorph hJL'f ∧
        (∀ v, v ∈ range g' ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
            range (SimplicialMap.ofMapLE f' hL').realizationMap) ∧
        ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g' →
          ρ ∈ JL'.vertexScheme.toPreAbstractSimplicialComplex.map g' := by
  obtain ⟨A, JT, hAK, hJT, hJTf, hA, hJA⟩ := exists_le_and_isSubdivision hL hJL hJLf
  obtain ⟨A', JT', hA'K, hJT', hJT'f, hA', hJA'⟩ := exists_le_and_isSubdivision hL' hJL' hJL'f
  have hd : Disjoint A.space A'.space := hA ▸ hA' ▸ disjoint_image_space hff' hJL hJL'
  -- Extend both subdivisions at once, indexing the pair by `Bool`.
  obtain ⟨J, hJ, hJT₁, hJT₂, hJf⟩ : ∃ J : Geometry.SimplicialComplex ℝ (ι → ℝ),
      J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)) ∧
        J.restrict A.space = JT ∧ J.restrict A'.space = JT' ∧ J.faces.Finite := by
    have := Fintype.ofFinite ι
    obtain ⟨J, hJ, hJr, hJf⟩ := exists_finite_extension_of_pairwise_disjoint
      (L := fun b => cond b JT JT') (A := fun b => cond b A A')
      (fun b => by cases b <;> assumption) (fun b => by cases b <;> assumption)
      (fun b b' hbb' => by cases b <;> cases b' <;> first | exact (hbb' rfl).elim | exact hd |
        exact hd.symm)
      (finite_faces_imageComplex_iff.2 (toFinite _)) (fun b => by cases b <;> assumption)
    exact ⟨J, hJ, hJr true, hJr false, hJf⟩
  obtain ⟨himage, hface⟩ := hJA J hJT₁
  obtain ⟨himage', hface'⟩ := hJA' J hJT₂
  exact ⟨J, hJ, hJf, exists_embedding_of_image_mem_faces hL hJL hJLf hJ hJf himage hface,
    exists_embedding_of_image_mem_faces hL' hJL' hJL'f hJ hJf himage' hface'⟩

end Geometry.SimplicialComplex.IsSubdivision

/-! ### Copies of image complexes, and keeping a subcomplex unchanged -/

namespace Geometry.SimplicialComplex.IsSubdivision

attribute [local instance] Classical.decEq

open Function
open _root_.PreAbstractSimplicialComplex (SimplicialMap)

variable {ι α : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex α}
  {f : α ↪ ι}

/-- **A copy of an image complex is a copy of the original complex.** Let `JL` be a geometric
subdivision of the coordinate complex of `L` spanned by vertex data `p` of a complex `L₀`, with
refinement homeomorphism read on `|L₀|` equal to `π`. A copy of `JL` in a subdivision `J` of the
coordinate complex of `K`, along a vertex map `g₀`, is a copy of `L₀` along `g₀ ∘ (v ↦ p v)`, with
`π` in place of the refinement homeomorphism of `JL`. -/
theorem exists_comp_realizationMap_ofMapLE_eq_of_imageComplex {γ : Type*}
    {L₀ : AbstractSimplicialComplex γ} {p : γ → α → ℝ} {hp : Injective (L₀.linearExtension p)}
    (hJL : (L₀.imageComplex p hp).IsSubdivision
      (L.imageComplex _ (injective_linearExtension_single L)))
    (hJLf : (L₀.imageComplex p hp).faces.Finite)
    (hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex)
    {J : Geometry.SimplicialComplex ℝ (ι → ℝ)}
    {hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K))}
    {hJf : J.faces.Finite} {π : Realization L₀ → Realization L}
    (hπ : hJL.coordinateRealizationHomeomorph hJLf ∘
      (SimplicialMap.ofMapLE _ map_imageComplexVertexEmbedding_le).realizationMap = π)
    (h : ∃ (g₀ : (L₀.imageComplex p hp).vertices ↪ J.vertices)
      (hg₀ : (L₀.imageComplex p hp).vertexScheme.toPreAbstractSimplicialComplex.map g₀ ≤
        J.vertexScheme.toPreAbstractSimplicialComplex),
      hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g₀ hg₀).realizationMap =
          (SimplicialMap.ofMapLE f hL).realizationMap ∘ hJL.coordinateRealizationHomeomorph hJLf ∧
      (∀ v, v ∈ range g₀ ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
          range (SimplicialMap.ofMapLE f hL).realizationMap) ∧
      ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g₀ →
        ρ ∈ (L₀.imageComplex p hp).vertexScheme.toPreAbstractSimplicialComplex.map g₀) :
    ∃ (g : γ ↪ J.vertices)
      (hg : L₀.toPreAbstractSimplicialComplex.map g ≤
        J.vertexScheme.toPreAbstractSimplicialComplex),
      hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g hg).realizationMap =
          (SimplicialMap.ofMapLE f hL).realizationMap ∘ π ∧
      (∀ v, v ∈ range g ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
          range (SimplicialMap.ofMapLE f hL).realizationMap) ∧
      ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g →
        ρ ∈ L₀.toPreAbstractSimplicialComplex.map g := by
  obtain ⟨g₀, hg₀, hsq, hv, hface⟩ := h
  set q := imageComplexVertexEmbedding L₀ hp
  have hq : L₀.toPreAbstractSimplicialComplex.map q ≤ _ := map_imageComplexVertexEmbedding_le
  -- Relabelling along `q.trans g₀` is relabelling along `q` and then along `g₀`.
  set φ := (SimplicialMap.ofMapLE g₀ hg₀).comp (SimplicialMap.ofMapLE q hq)
  have hφ : ⇑φ = ⇑(q.trans g₀) := by
    rw [SimplicialMap.coe_comp, SimplicialMap.coe_ofMapLE, SimplicialMap.coe_ofMapLE,
      Embedding.coe_trans]
  have hg : L₀.toPreAbstractSimplicialComplex.map (q.trans g₀) ≤
      J.vertexScheme.toPreAbstractSimplicialComplex := by
    rw [← hφ]
    exact φ.map_le
  have hcomp : (SimplicialMap.ofMapLE (q.trans g₀) hg).realizationMap =
      (SimplicialMap.ofMapLE g₀ hg₀).realizationMap ∘
        (SimplicialMap.ofMapLE q hq).realizationMap := by
    rw [show SimplicialMap.ofMapLE (q.trans g₀) hg = φ from
      DFunLike.coe_injective (by rw [SimplicialMap.coe_ofMapLE, hφ]),
      SimplicialMap.realizationMap_comp, ContinuousMap.coe_comp]
  have hrange : range (q.trans g₀) = range g₀ := by
    rw [Embedding.coe_trans, imageComplexVertexEmbedding_surjective.range_comp]
  refine ⟨q.trans g₀, hg, ?_, fun v => ?_, fun ρ hρ hρg => ?_⟩
  · rw [hcomp, ← comp_assoc, hsq, comp_assoc, hπ]
  · rw [hrange, hv v]
  · obtain ⟨τ, hτ, rfl⟩ := hface ρ hρ (hrange ▸ hρg)
    obtain ⟨ρ', hρ', rfl⟩ := mem_vertexScheme_imageComplex_iff.mp hτ
    exact PreAbstractSimplicialComplex.mem_map_iff.mpr
      ⟨ρ', hρ', by rw [Embedding.coe_trans, ← Finset.image_image]⟩

/-- **Extending a refinement of a relabelled subcomplex, keeping a disjoint one unchanged.** Let
`L` and `L'` be relabelled into a complex `K` on a finite vertex type along injective vertex maps
`f` and `f'` with disjoint ranges, for instance two subcomplexes with no common vertex. Every finite
subdivision `JL` of the coordinate complex of `L` extends to a finite subdivision `J` of the
coordinate complex of `K` whose part over `|L|` is a copy of `JL`, in the sense of
`Geometry.SimplicialComplex.IsSubdivision.exists_comp_realizationMap_ofMapLE_eq`, and which does
not change `L'`: there is an injective map `g'` from the vertices of `L'` to those of `J`,
relabelling `L'` into `J`, such that

* the refinement homeomorphism `e_J` of `J` satisfies `e_J ∘ g' = j'`, the relabelling map of
  `L'`;
* the vertices of `J` in the image of `g'` are those that `e_J` sends into the image of `j'`;
* every face of `J` whose vertices are in the image of `g'` is the image of a face of `L'`. -/
theorem exists_comp_realizationMap_ofMapLE_eq_and_comp_eq_of_disjoint [Finite ι]
    {JL : Geometry.SimplicialComplex ℝ (α → ℝ)}
    (hJL : JL.IsSubdivision (L.imageComplex _ (injective_linearExtension_single L)))
    (hL : L.toPreAbstractSimplicialComplex.map f ≤ K.toPreAbstractSimplicialComplex)
    (hJLf : JL.faces.Finite) {β : Type*} {L' : AbstractSimplicialComplex β} {f' : β ↪ ι}
    (hL' : L'.toPreAbstractSimplicialComplex.map f' ≤ K.toPreAbstractSimplicialComplex)
    (hff' : Disjoint (range f) (range f')) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJf : J.faces.Finite),
      (∃ (g : JL.vertices ↪ J.vertices)
        (hg : JL.vertexScheme.toPreAbstractSimplicialComplex.map g ≤
          J.vertexScheme.toPreAbstractSimplicialComplex),
        hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g hg).realizationMap =
            (SimplicialMap.ofMapLE f hL).realizationMap ∘ hJL.coordinateRealizationHomeomorph hJLf ∧
        (∀ v, v ∈ range g ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
            range (SimplicialMap.ofMapLE f hL).realizationMap) ∧
        ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g →
          ρ ∈ JL.vertexScheme.toPreAbstractSimplicialComplex.map g) ∧
      ∃ (g' : β ↪ J.vertices)
        (hg' : L'.toPreAbstractSimplicialComplex.map g' ≤
          J.vertexScheme.toPreAbstractSimplicialComplex),
        hJ.coordinateRealizationHomeomorph hJf ∘ (SimplicialMap.ofMapLE g' hg').realizationMap =
            (SimplicialMap.ofMapLE f' hL').realizationMap ∧
        (∀ v, v ∈ range g' ↔ hJ.coordinateRealizationHomeomorph hJf (vertex _ v) ∈
            range (SimplicialMap.ofMapLE f' hL').realizationMap) ∧
        ∀ ρ ∈ J.vertexScheme, (ρ : Set J.vertices) ⊆ range g' →
          ρ ∈ L'.toPreAbstractSimplicialComplex.map g' := by
  have : Finite β := Finite.of_injective f' f'.injective
  have hJL'f : (L'.imageComplex _ (injective_linearExtension_single L')).faces.Finite :=
    finite_faces_imageComplex_iff.2 (toFinite _)
  have hJL' := Geometry.SimplicialComplex.IsSubdivision.refl
    (L'.imageComplex _ (injective_linearExtension_single L'))
  obtain ⟨J, hJ, hJf, h, h'⟩ :=
    hJL.exists_comp_realizationMap_ofMapLE_eq_of_disjoint hL hJLf hL' hff' hJL' hJL'f
  -- The refinement homeomorphism of the coordinate complex of `L'` onto itself, read on `|L'|`,
  -- is the identity.
  have hid : hJL'.coordinateRealizationHomeomorph hJL'f ∘
      (SimplicialMap.ofMapLE _ map_imageComplexVertexEmbedding_le).realizationMap = id := by
    funext x
    refine Subtype.ext (DFunLike.coe_injective ?_)
    rw [comp_apply, coe_coordinateRealizationHomeomorph_apply,
      realizationToAmbient_realizationMap_imageComplexVertexEmbedding,
      linearExtension_single_apply, id]
  obtain ⟨g', hg', hsq', hv', hface'⟩ :=
    hJL'.exists_comp_realizationMap_ofMapLE_eq_of_imageComplex hJL'f hL' hid h'
  exact ⟨J, hJ, hJf, h, g', hg', hsq'.trans (comp_id _), hv', hface'⟩

end Geometry.SimplicialComplex.IsSubdivision
