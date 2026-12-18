/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension
public import TauCeti.Analysis.Convex.SimplicialComplex.Map
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import TauCeti.Analysis.Convex.SimplicialComplex.Relative
import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision.Map
import TauCeti.Analysis.Convex.SimplicialComplex.Union

/-!
# The geometric complex spanned by an injective linear extension

Let `K` be an abstract simplicial complex and `p : ι → E` vertex data in a real vector space whose
linear extension `K.linearExtension p : |K| → E` is injective. Then the images `p '' σ` of the
faces `σ` of `K` are the faces of a geometric simplicial complex `K.imageComplex p hp` in `E`,
whose underlying space is the image of the linear extension
(`AbstractSimplicialComplex.space_imageComplex`). It is the image of the standard geometric
complex of `K` in `ι →₀ ℝ` under the linear map `Finsupp.linearCombination ℝ p`
(`AbstractSimplicialComplex.imageComplex_def`), and its underlying abstract complex is the
relabeling of `K` by `p` (`AbstractSimplicialComplex.toPreAbstractSimplicialComplex_imageComplex`).

This is how an injective map of a realization which is linear in barycentric coordinates on every
closed simplex, such as an injective secant map `K.secantMap f` with `p = f ∘ vertex K`, becomes a
rectilinear complex in its target. There it can be fitted together with other polyhedra. For
instance, when `K` has finitely many faces and `E` is a finite-dimensional real normed space,
`Geometry.SimplicialComplex.exists_space_eq_union` triangulates its union with the polyhedron of
another finite complex by subdivisions of both. Rewriting with
`AbstractSimplicialComplex.imageComplex_def`,
`Geometry.SimplicialComplex.IsSubdivision.existsUnique_isSubdivision_map_eq` shows that every
subdivision of the image complex chosen in `E` is the image of a unique subdivision of the
standard geometric complex of `K`, on every simplex of which `Finsupp.linearCombination ℝ p` is
still linear. For a finite vertex type this is read in the coordinate space `ι → ℝ`, where the
standard basis vectors span the *coordinate complex* of `K`: when `K` contains a subcomplex `L`
with injective linear extension of `p`, every finite subdivision of the image complex of `L` is
induced by a finite subdivision of the whole coordinate complex of `K`
(`AbstractSimplicialComplex.exists_isSubdivision_map_restrict_eq`). Fitting an embedded complex,
made rectilinear in a coordinate chart, together with other polyhedra there needs exactly this, as
in Munkres' construction of smooth triangulations.

The map need not be linear everywhere. If an injective map `g : |K| → F` on a finite vertex type
is linear in barycentric coordinates on every closed simplex whose image meets the polyhedron of a
finite geometric complex `P`, those simplices generate a subcomplex `L` on which `g` is the
injective linear extension of its vertex values. Its image complex and `P` then have subdivisions
which together form one finite complex `N`, with `|N| = g(|L|) ∪ |P|`, and `g(|K|)` meets `|N|`
only in `g(|L|)` (`AbstractSimplicialComplex.exists_space_eq_range_linearExtension_union`).

## Main definitions

* `AbstractSimplicialComplex.imageComplex K p hp`: the geometric complex in `E` whose faces are
  the images of the faces of `K` under `p`.

## Main results

* `AbstractSimplicialComplex.mem_imageComplex_faces`,
  `AbstractSimplicialComplex.faces_imageComplex`: its faces are the images of the faces of `K`.
* `AbstractSimplicialComplex.space_imageComplex`: its underlying space equals the range of the
  linear extension.
* `AbstractSimplicialComplex.vertices_imageComplex`: its vertices are the points `p v`.
* `AbstractSimplicialComplex.finite_faces_imageComplex_iff`: it is finite exactly when `K` is.
* `AbstractSimplicialComplex.linearExtension_single_apply`,
  `AbstractSimplicialComplex.injective_linearExtension_single`: the standard basis vectors read off
  the barycentric coordinates, and span the coordinate complex.
* `AbstractSimplicialComplex.exists_space_eq_range_coe`: the coordinate image of the realization
  of a complex on a finite vertex type is the polyhedron of a finite geometric complex.
* `AbstractSimplicialComplex.exists_isSubdivision_map_restrict_eq`: a finite subdivision of the
  image complex of a subcomplex is induced by a finite subdivision of the coordinate complex.
* `AbstractSimplicialComplex.exists_space_eq_range_linearExtension_union`: an injective map of a
  complex on a finite vertex type which is linear on the closed simplices meeting a finite
  polyhedron fits together with that polyhedron along a subcomplex on which it is linear.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2 (simplicial maps and triangulations of polyhedra).
* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Theorems 10.5–10.6.
-/

public section

noncomputable section

open Set Function TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] {K : AbstractSimplicialComplex ι}
  {p : ι → E}

variable (K p) in
/-- The geometric simplicial complex in `E` spanned by vertex data `p` whose linear extension over
`|K|` is injective: its faces are the images under `p` of the faces of `K`. It is the image of the
standard geometric complex of `K` under the linear map `Finsupp.linearCombination ℝ p`. -/
def imageComplex (hp : Injective (K.linearExtension p)) : Geometry.SimplicialComplex ℝ E :=
  K.standardGeometricComplex.map (Finsupp.linearCombination ℝ p)
    (injOn_linearCombination_space hp)
    fun _ _ => ⟨(Finsupp.linearCombination ℝ p).toAffineMap, fun _ _ => rfl⟩

variable {hp : Injective (K.linearExtension p)}

/-- The image complex is the image of the standard geometric complex of `K` under the linear map
`Finsupp.linearCombination ℝ p`. -/
theorem imageComplex_def :
    K.imageComplex p hp = K.standardGeometricComplex.map (Finsupp.linearCombination ℝ p)
      (injOn_linearCombination_space hp)
      (fun _ _ => ⟨(Finsupp.linearCombination ℝ p).toAffineMap, fun _ _ => rfl⟩) :=
  (rfl)

/-- The underlying abstract complex of the image complex is the relabeling of `K` by `p`. -/
theorem toPreAbstractSimplicialComplex_imageComplex [DecidableEq E] :
    (K.imageComplex p hp).toPreAbstractSimplicialComplex =
      K.toPreAbstractSimplicialComplex.map p := by
  classical
  rw [imageComplex_def, Geometry.SimplicialComplex.toPreAbstractSimplicialComplex_map,
    toPreAbstractSimplicialComplex_standardGeometricComplex, PreAbstractSimplicialComplex.map_map]
  -- The standard precomplex relabels vertices by coordinate vectors; compose this with `p`.
  simp only [Function.comp_def, Finsupp.linearCombination_single, one_smul]

/-- The faces of the image complex are the images under `p` of the faces of `K`. -/
@[simp]
theorem mem_imageComplex_faces {t : Finset E} :
    t ∈ (K.imageComplex p hp).faces ↔ ∃ σ ∈ K, p '' (σ : Set ι) = t := by
  classical
  rw [PreAbstractSimplicialComplex.mem_faces, toPreAbstractSimplicialComplex_imageComplex,
    PreAbstractSimplicialComplex.mem_map_iff]
  simp only [mem_toPreAbstractSimplicialComplex, ← Finset.coe_inj, Finset.coe_image]

/-- The face set of the image complex is the direct image under `p` of the face set of `K`. -/
theorem faces_imageComplex [DecidableEq E] :
    (K.imageComplex p hp).faces = (fun σ : Finset ι => σ.image p) '' K.faces := by
  rw [← PreAbstractSimplicialComplex.faces_map]
  exact congrArg PreAbstractSimplicialComplex.faces toPreAbstractSimplicialComplex_imageComplex

/-- The underlying space of the image complex equals the range of the linear extension of `p`. -/
@[simp]
theorem space_imageComplex : (K.imageComplex p hp).space = range (K.linearExtension p) := by
  ext y
  simp [imageComplex_def, linearExtension_apply]

/-- The vertices of the image complex are the points `p v`. -/
@[simp]
theorem vertices_imageComplex : (K.imageComplex p hp).vertices = range p := by
  classical
  ext y
  rw [Geometry.SimplicialComplex.mem_vertices, PreAbstractSimplicialComplex.mem_faces,
    toPreAbstractSimplicialComplex_imageComplex, PreAbstractSimplicialComplex.singleton_mem_map_iff]
  exact exists_congr fun x => and_iff_right (K.singleton_mem x)

/-- The image complex has finitely many faces exactly when `K` has. -/
@[simp]
theorem finite_faces_imageComplex_iff : (K.imageComplex p hp).faces.Finite ↔ K.faces.Finite := by
  classical
  rw [faces_imageComplex, ← PreAbstractSimplicialComplex.faces_map]
  exact PreAbstractSimplicialComplex.finite_faces_map_iff_of_injOn p
    (injective_of_injective_linearExtension hp).injOn

/-- The linear extension of the standard basis vectors `Pi.single v 1` reads off the barycentric
coordinates. -/
@[simp]
theorem linearExtension_single_apply [DecidableEq ι] (y : Realization K) :
    K.linearExtension (fun v : ι => Pi.single v (1 : ℝ)) y = (y.val : ι → ℝ) := by
  ext w
  simp [linearExtension_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.single_apply, eq_comm]

variable (K) in
/-- The linear extension of the standard basis vectors `Pi.single v 1` is injective, so they span
the *coordinate complex* `K.imageComplex (fun v => Pi.single v 1) _` in `ι → ℝ`, whose polyhedron
is the set of barycentric coordinate vectors of points of `|K|`. -/
theorem injective_linearExtension_single [DecidableEq ι] :
    Injective (K.linearExtension fun v : ι => Pi.single v (1 : ℝ)) := fun y y' h =>
  Subtype.ext (DFunLike.coe_injective (by rwa [linearExtension_single_apply,
    linearExtension_single_apply] at h))

/-- For a finite vertex type `ι`, the coordinate image of the realization of `K` is the polyhedron
of a finite geometric simplicial complex in the coordinate space `ι → ℝ`: the image complex of the
standard basis vectors `Pi.single v 1`. Piecewise-linear statements about maps read in barycentric
coordinates can therefore use the theory of geometric complexes. -/
theorem exists_space_eq_range_coe [Finite ι] (K : AbstractSimplicialComplex ι) :
    ∃ L : Geometry.SimplicialComplex ℝ (ι → ℝ), L.faces.Finite ∧
      L.space = range fun y : Realization K => (y.val : ι → ℝ) := by
  classical
  refine ⟨K.imageComplex _ (injective_linearExtension_single K),
    finite_faces_imageComplex_iff.2 (toFinite _), ?_⟩
  rw [space_imageComplex]
  exact congrArg range (funext linearExtension_single_apply)

/-- **Subdividing a complex compatibly with a triangulation of the image of a subcomplex.** Let
`L` be a subcomplex of a complex `K` on a finite vertex type, and `p : ι → E` vertex data whose
linear extension over `|L|` is injective. Every finite subdivision `J` of the image complex of `L`
is the image, under the linear map `Fintype.linearCombination ℝ p : (ι → ℝ) → E`, of the part
over `|L|` of a finite subdivision `M` of the coordinate complex of `K`: of the faces of `M` with
all vertices in the coordinate polyhedron of `L`.

So a triangulation of the polyhedron `p(|L|)` chosen in `E`, for instance to fit it together with
other polyhedra there, is induced by a finite subdivision of the coordinate complex of all of
`K`. -/
theorem exists_isSubdivision_map_restrict_eq [Fintype ι] [DecidableEq ι]
    {L : AbstractSimplicialComplex ι} (hLK : L ≤ K) (hp : Injective (L.linearExtension p))
    {J : Geometry.SimplicialComplex ℝ E}
    (hJ : J.IsSubdivision (L.imageComplex p hp)) (hJf : J.faces.Finite) :
    ∃ M : Geometry.SimplicialComplex ℝ (ι → ℝ),
      M.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)) ∧ M.faces.Finite ∧
      ∃ hΦ haff, (M.restrict (L.imageComplex _ (injective_linearExtension_single L)).space).map
        (Fintype.linearCombination ℝ p) hΦ haff = J := by
  set Φ := Fintype.linearCombination ℝ p
  set A := L.imageComplex _ (injective_linearExtension_single L)
  -- The linear map `Φ` carries the coordinate complex of `L` onto the image complex of `L`.
  have hΦ (y : Realization L) :
      Φ (L.linearExtension (fun v : ι => Pi.single v (1 : ℝ)) y) = L.linearExtension p y := by
    have hΦp : (Φ ∘ fun v : ι => Pi.single v (1 : ℝ)) = p := funext fun v => by simp [Φ]
    rw [linearExtension_apply, linearExtension_apply, Finsupp.apply_linearCombination, hΦp]
  have hΦA : InjOn Φ A.space := by
    rw [space_imageComplex]
    rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ h
    rw [hΦ, hΦ] at h
    rw [hp h]
  have hmap : A.map Φ hΦA (fun _ _ => ⟨Φ.toAffineMap, fun _ _ => rfl⟩) = L.imageComplex p hp := by
    ext t
    rw [Geometry.SimplicialComplex.mem_map_faces, mem_imageComplex_faces]
    constructor
    · rintro ⟨s, hs, hst⟩
      obtain ⟨σ, hσ, hσs⟩ := mem_imageComplex_faces.1 hs
      refine ⟨σ, hσ, ?_⟩
      rw [← hst, ← hσs, image_image]
      exact image_congr fun v _ => by simp [Φ]
    · rintro ⟨σ, hσ, hσt⟩
      classical
      refine ⟨σ.image fun v => Pi.single v 1, mem_imageComplex_faces.2 ⟨σ, hσ, by simp⟩, ?_⟩
      rw [← hσt, Finset.coe_image, image_image]
      exact image_congr fun v _ => by simp [Φ]
  -- Pull `J` back to a subdivision of the coordinate complex of `L`, and extend it to `K`.
  rw [← hmap] at hJ
  obtain ⟨A', ⟨hA'A, hA'J⟩, -⟩ := hJ.existsUnique_isSubdivision_map_eq
  rw [← hA'J, Geometry.SimplicialComplex.finite_faces_map_iff] at hJf
  have hAK : A ≤ K.imageComplex _ (injective_linearExtension_single K) := fun t ht => by
    obtain ⟨σ, hσ, hσt⟩ := mem_imageComplex_faces.1 ht
    exact mem_imageComplex_faces.2 ⟨σ, hLK hσ, hσt⟩
  obtain ⟨M, hMK, rfl, hMf⟩ := hA'A.exists_finite_extension hAK
    (finite_faces_imageComplex_iff.2 (toFinite _)) hJf
  exact ⟨M, hMK, hMf, _, _, hA'J⟩

/-- **Fitting a partly rectilinear embedded complex together with a polyhedron.** Let `K` be a
complex on a finite vertex type, `g : |K| → F` an injective map into a finite-dimensional real
normed space, and `P` a finite geometric complex in `F`, and suppose that `g` is linear in
barycentric coordinates on every closed simplex whose image meets `|P|`. Then there is a
subcomplex `L` of `K`, on whose realization `g` is the injective linear extension of its vertex
values, so that `g(|L|)` is the polyhedron of the image complex of `L`, and a finite geometric
complex `N` in `F` such that

* the faces of `N` are those of a subdivision of the image complex of `L` together with those of a
  subdivision of `P`, so `|N| = g(|L|) ∪ |P|`;
* `g(|K|)` meets `|N|` exactly in `g(|L|)`.

Thus `g(|K|) ∪ |P|` is the union of `g(|K|)` and the polyhedron `|N|`, which overlap in a
subcomplex of `N` on which `g` is linear. -/
theorem exists_space_eq_range_linearExtension_union {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Finite ι] {g : Realization K → F}
    (hg : Injective g) {P : Geometry.SimplicialComplex ℝ F} (hP : P.faces.Finite)
    (hlin : ∀ σ : Face K, (∃ x : StandardSimplex σ.val, g (faceInclusion K σ x) ∈ P.space) →
      ∀ x : StandardSimplex σ.val,
        g (faceInclusion K σ x) = ∑ a : σ.val, x.val a • g (vertex K a)) :
    ∃ (L : AbstractSimplicialComplex ι) (hL : L ≤ K)
      (hp : Injective (L.linearExtension (g ∘ vertex K))),
      g ∘ realizationMap hL = L.linearExtension (g ∘ vertex K) ∧
      ∃ J P' N : Geometry.SimplicialComplex ℝ F, J.IsSubdivision (L.imageComplex _ hp) ∧
        P'.IsSubdivision P ∧ N.faces = J.faces ∪ P'.faces ∧ N.faces.Finite ∧
        N.space = range (L.linearExtension (g ∘ vertex K)) ∪ P.space ∧
        range g ∩ N.space = range (L.linearExtension (g ∘ vertex K)) := by
  classical
  -- `L` is generated by the faces whose closed simplex meets `|P|`, and by the vertices.
  let T : Set (Finset ι) :=
    {σ | ∃ hσ : σ ∈ K, ∃ x : StandardSimplex σ, g (faceInclusion K ⟨σ, hσ⟩ x) ∈ P.space} ∪
      range ({·})
  let L := TauCeti.AbstractSimplicialComplex.ofGenerators T fun v =>
    ⟨{v}, Or.inr ⟨v, rfl⟩, Finset.mem_singleton_self v⟩
  have hL : L ≤ K := TauCeti.AbstractSimplicialComplex.ofGenerators_le_iff.2 <| by
    rintro t (⟨ht, -⟩ | ⟨v, rfl⟩) -
    exacts [ht, K.singleton_mem v]
  -- `g` is linear on the closed simplices of the generators, hence on the polyhedron of `L`.
  have hgL (y : Realization K) (hy : y.val.support ∈ L) :
      g y = K.linearExtension (g ∘ vertex K) y := by
    obtain ⟨-, t, ⟨htK, hmeet⟩ | ⟨v, rfl⟩, hyt⟩ :=
      TauCeti.AbstractSimplicialComplex.mem_ofGenerators.1 hy
    · exact eq_linearExtension_of_support_subset (hlin ⟨t, htK⟩ hmeet) hyt
    · obtain h | h := Finset.subset_singleton_iff.1 hyt
      · exact absurd h (support_nonempty K y).ne_empty
      · rw [Realization.eq_vertex_of_support_eq K y h, linearExtension_vertex, comp_apply]
  have hcomp := comp_realizationMap_eq_linearExtension hL hgL
  have hp : Injective (L.linearExtension (g ∘ vertex K)) :=
    hcomp ▸ hg.comp (realizationMap_injective hL)
  -- Every point which `g` sends into `|P|` is carried by a generator.
  have hover : range g ∩ P.space ⊆ range (L.linearExtension (g ∘ vertex K)) := by
    rintro _ ⟨⟨y, rfl⟩, hyP⟩
    obtain ⟨x, hx⟩ := (mem_range_faceInclusion_iff K ⟨_, support_mem K y⟩ y).2 subset_rfl
    obtain ⟨z, rfl⟩ := (mem_range_realizationMap hL y).2 <|
      TauCeti.AbstractSimplicialComplex.mem_ofGenerators_of_mem
        (Or.inl ⟨support_mem K y, x, by rwa [hx]⟩) (support_nonempty K y)
    exact ⟨z, (congrFun hcomp z).symm⟩
  obtain ⟨J, P', N, hJ, hP', hN, hNspace, -, hNfin⟩ :=
    Geometry.SimplicialComplex.exists_space_eq_union
      (finite_faces_imageComplex_iff.2 (toFinite L.faces) :
        (L.imageComplex _ hp).faces.Finite) hP
  rw [space_imageComplex] at hNspace
  refine ⟨L, hL, hp, hcomp, J, P', N, hJ, hP', hN, hNfin, hNspace, ?_⟩
  rw [hNspace, inter_union_distrib_left,
    inter_eq_right.2 (hcomp ▸ range_comp_subset_range _ _), union_eq_left]
  exact hover

end AbstractSimplicialComplex
