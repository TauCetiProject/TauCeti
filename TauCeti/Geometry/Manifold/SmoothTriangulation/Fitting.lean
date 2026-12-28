/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Rectification

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.SimplicialComplex.Union

/-!
# Fitting an embedded complex together with a polyhedron in a chart

Let `f : |K| → E` be an injective `Cⁿ` star immersion, `1 ≤ n`, of a complex `K` on a finite
vertex type into a finite-dimensional real normed space, and let `P` be a finite geometric complex
in `E`, for instance a simplex covering the part of a coordinate chart still to be triangulated.
In general `f(|K|) ∪ |P|` is not a polyhedron in any useful sense: `f(|K|)` is curved, and it
meets `|P|` in an arbitrary compact set.

For all sufficiently fine edgewise subdivisions `K'` of `K` this is repaired by a small
perturbation `g` of `f`, again an injective star immersion, which agrees with `f` wherever `f`
lands outside a prescribed open neighbourhood `U` of `|P|`. There is a subcomplex `L` of `K'` on
which `g` is linear in barycentric coordinates, and a finite geometric complex `N` in `E` whose
faces are those of a subdivision of the image of `L` and of a subdivision of `P`, such that
`|N| = g(|L|) ∪ |P|` and `g(|K'|) ∩ |N| = g(|L|)`. So `g(|K'|) ∪ |P|` is the union of the embedded
complex `g(|K'|)` with the polyhedron `|N|`, and the two overlap in a subcomplex of `N` along which
`g` is linear. The triangulation of `g(|L|)` by faces of `N` is in turn induced by a finite
subdivision of the coordinate complex of all of `K'`
(`AbstractSimplicialComplex.exists_isSubdivision_map_restrict_eq`).

The perturbation is the rectification
`TauCeti.IsStarImmersion.eventually_exists_isStarImmersion_and_injective_and_eq_sum`, which makes
`g` linear on every closed simplex whose image meets `|P|`; the polyhedral part is
`AbstractSimplicialComplex.exists_space_eq_range_linearExtension_union`. This is the step of
Whitehead's and Munkres' construction of a smooth triangulation in which an embedded complex is
fitted together, inside one coordinate chart, with a rectilinear complex triangulating more of the
manifold.

## Main results

* `AbstractSimplicialComplex.exists_space_eq_range_linearExtension_union`: an injective map of a
  complex on a finite vertex type which is linear on the closed simplices meeting a finite
  polyhedron fits together with that polyhedron along a subcomplex on which it is linear.
* `TauCeti.IsStarImmersion.eventually_exists_isStarImmersion_and_space_eq_union`: on every fine
  edgewise subdivision, an injective star immersion can be perturbed near a finite polyhedron so
  that its image fits together with that polyhedron along a common subcomplex.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Section 10 (fitting together embedded complexes in coordinate charts).
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
-/

public section

open Set Function Filter AbstractSimplicialComplex TauCeti.SetLike
open scoped ContDiff

namespace AbstractSimplicialComplex

variable {ι : Type*} {K : AbstractSimplicialComplex ι}

/-- **Fitting a partly rectilinear embedded complex together with a polyhedron.** Let `K` be a
complex on a finite vertex type, `g : |K| → F` an injective map into a finite-dimensional real
normed space, and `P` a finite geometric complex in `F`, and suppose that `g` is linear in
barycentric coordinates on every closed simplex whose image meets `|P|`. Then there is a
subcomplex `L` of `K`, containing every face whose closed simplex is sent to meet `|P|`, on whose
realization `g` is the injective linear extension of its vertex values, so that `g(|L|)` is the
polyhedron of the image complex of `L`, and a finite geometric complex `N` in `F` such that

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
      (∀ σ : Face K, (∃ x : StandardSimplex σ.val, g (faceInclusion K σ x) ∈ P.space) →
        σ.val ∈ L) ∧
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
  have hmeet (σ : Face K) (hσ : ∃ x : StandardSimplex σ.val, g (faceInclusion K σ x) ∈ P.space) :
      σ.val ∈ L := by
    obtain ⟨x, hx⟩ := hσ
    exact TauCeti.AbstractSimplicialComplex.mem_ofGenerators_of_mem (Or.inl ⟨σ.property, x, hx⟩)
      ((support_nonempty K _).mono ((mem_range_faceInclusion_iff K σ _).1 ⟨x, rfl⟩))
  refine ⟨L, hL, hp, hmeet, hcomp, J, P', N, hJ, hP', hN, hNfin, hNspace, ?_⟩
  rw [hNspace, inter_union_distrib_left,
    inter_eq_right.2 (hcomp ▸ range_comp_subset_range _ _), union_eq_left]
  exact hover

end AbstractSimplicialComplex

namespace TauCeti

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : AbstractSimplicialComplex ι} {n : WithTop ℕ∞} {f : Realization K → E}

namespace IsStarImmersion

/-- **Fitting an embedded complex together with a polyhedron.** Let `f` be an injective `Cⁿ` star
immersion, `1 ≤ n`, of a complex `K` on a finite vertex type into a finite-dimensional real normed
space, let `P` be a finite geometric complex with `|P|` contained in an open set `U`, and let
`ε > 0`. For all sufficiently large `k`, the `k`-th edgewise subdivision `K'` of `K` has an
injective star immersion `g` of class `min n ∞`, within `ε` of `f ∘ π` and equal to `f ∘ π` at
every point that `f ∘ π` sends outside `U`, where `π` is the canonical map onto `|K|`, together
with

* a subcomplex `L` of the subdivision, containing every face whose closed simplex `g` sends to
  meet `|P|`, on whose realization `g` is the injective linear extension of its vertex values,
  and
* a finite geometric complex `N` whose faces are those of a subdivision of the image complex of
  `L` and of a subdivision of `P`, with `|N| = g(|L|) ∪ |P|` and `g(|K'|) ∩ |N| = g(|L|)`. -/
theorem eventually_exists_isStarImmersion_and_space_eq_union
    [Finite ι] [LinearOrder ι] [FiniteDimensional ℝ E] (h : IsStarImmersion n f) (hn : 1 ≤ n)
    (hf : Injective f) {P : Geometry.SimplicialComplex ℝ E} (hP : P.faces.Finite) {U : Set E}
    (hU : IsOpen U) (hPU : P.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ g : Realization (K.edgewiseSubdivision k) → E,
      IsStarImmersion (min n ∞) g ∧ Injective g ∧
      (∀ x, ‖g x - f (edgewiseSubdivisionRealizationMap K k x)‖ < ε) ∧
      (∀ x, f (edgewiseSubdivisionRealizationMap K k x) ∉ U →
        g x = f (edgewiseSubdivisionRealizationMap K k x)) ∧
      ∃ (L : AbstractSimplicialComplex _) (hL : L ≤ K.edgewiseSubdivision k)
        (hp : Injective (L.linearExtension (g ∘ vertex _))),
        (∀ σ : Face (K.edgewiseSubdivision k),
          (∃ x : StandardSimplex σ.val, g (faceInclusion _ σ x) ∈ P.space) → σ.val ∈ L) ∧
        g ∘ realizationMap hL = L.linearExtension (g ∘ vertex _) ∧
        ∃ J P' N : Geometry.SimplicialComplex ℝ E, J.IsSubdivision (L.imageComplex _ hp) ∧
          P'.IsSubdivision P ∧ N.faces = J.faces ∪ P'.faces ∧ N.faces.Finite ∧
          N.space = range (L.linearExtension (g ∘ vertex _)) ∪ P.space ∧
          range g ∩ N.space = range (L.linearExtension (g ∘ vertex _)) := by
  filter_upwards [h.eventually_exists_isStarImmersion_and_injective_and_eq_sum hn hf
    (Geometry.SimplicialComplex.isCompact_space_of_finite hP) hU hPU hε]
    with k ⟨g, hsi, hinj, hclose, hout, hlin, _⟩
  exact ⟨g, hsi, hinj, hclose, hout, exists_space_eq_range_linearExtension_union hinj hP hlin⟩

end IsStarImmersion

end TauCeti
