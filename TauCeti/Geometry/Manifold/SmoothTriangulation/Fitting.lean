/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Rectification

import TauCeti.Analysis.Convex.SimplicialComplex.Basic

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

* `TauCeti.IsStarImmersion.eventually_exists_isStarImmersion_and_space_eq_union`: on every fine
  edgewise subdivision, an injective star immersion can be perturbed near a finite polyhedron so
  that its image fits together with that polyhedron along a common subcomplex.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Section 10 (fitting together embedded complexes in coordinate charts).
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
-/

public section

open Set Function Filter AbstractSimplicialComplex
open scoped ContDiff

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

* a subcomplex `L` of the subdivision on whose realization `g` is the injective linear extension
  of its vertex values, and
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
        g ∘ realizationMap hL = L.linearExtension (g ∘ vertex _) ∧
        ∃ J P' N : Geometry.SimplicialComplex ℝ E, J.IsSubdivision (L.imageComplex _ hp) ∧
          P'.IsSubdivision P ∧ N.faces = J.faces ∪ P'.faces ∧ N.faces.Finite ∧
          N.space = range (L.linearExtension (g ∘ vertex _)) ∪ P.space ∧
          range g ∩ N.space = range (L.linearExtension (g ∘ vertex _)) := by
  filter_upwards [h.eventually_exists_isStarImmersion_and_injective_and_eq_sum hn hf
    (Geometry.SimplicialComplex.isCompact_space_of_finite hP) hU hPU hε]
    with k ⟨g, hsi, hinj, hclose, hout, hlin⟩
  exact ⟨g, hsi, hinj, hclose, hout, exists_space_eq_range_linearExtension_union hinj hP hlin⟩

end IsStarImmersion

end TauCeti
