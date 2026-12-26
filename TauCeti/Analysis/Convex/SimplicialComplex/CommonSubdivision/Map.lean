/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.CommonSubdivision.Finite

/-!
# Compatible finite subdivisions under simplexwise affine injections

A finite geometric complex mapped injectively and simplexwise affinely onto the space of another
finite complex need not map its simplices to that complex's simplices. A common subdivision in the
target, pulled back along the injection, gives compatible finite refinements of both complexes.
The target complex can therefore be prescribed independently of the source triangulation.

The construction uses the existing finite common-subdivision theorem and the existing unique
pullback of subdivisions. It imposes no topology or dimension restriction on the real vector
spaces. A PL map on a finite polyhedron can supply its simplexwise affine source subdivision using
`TauCeti.IsPLOn.exists_isSubdivision_eqOn`.

## References

* M. W. Hirsch, B. Mazur, *Smoothings of Piecewise Linear Manifolds*, Princeton University Press
  (1974), Part I, Section 3, p. 8: simplexwise affine maps and compatible triangulations of proper
  PL maps. The prescribed-target refinement here is a consequence of the native subdivision API,
  rather than a verbatim statement from that source.
-/

public section

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {f : E → F}

/-- If `K` and `L` are finite, `f` is injective on `K.space` and affine on every simplex of `K`,
and `f '' K.space = L.space`, then `K` has a finite subdivision `K'` whose image under `f` is a
subdivision of `L`. -/
theorem exists_finite_isSubdivision_map_isSubdivision (hK : K.faces.Finite)
    (hL : L.faces.Finite) (hf : InjOn f K.space)
    (haff : ∀ s ∈ K.faces, ∃ a : E →ᵃ[ℝ] F, EqOn f a (convexHull ℝ (s : Set E)))
    (hspace : f '' K.space = L.space) :
    ∃ K' : SimplicialComplex ℝ E, ∃ hK' : K'.IsSubdivision K, K'.faces.Finite ∧
      (K'.map f (hf.mono hK'.space_eq.le)
        (simplexwise_affine_of_convexHull_subset hK'.exists_convexHull_subset haff)).IsSubdivision
          L := by
  obtain ⟨M, hMK, hML, hM⟩ := exists_finite_isSubdivision_isSubdivision
    ((finite_faces_map_iff (hf := hf) (haff := haff)).2 hK) hL
    ((space_map (hf := hf) (haff := haff)).trans hspace)
  obtain ⟨K', ⟨hK', hmap⟩, -⟩ := hMK.existsUnique_isSubdivision_map_eq
  have hfin : K'.faces.Finite := by
    apply (finite_faces_map_iff
      (hf := hf.mono hK'.space_eq.le)
      (haff := simplexwise_affine_of_convexHull_subset hK'.exists_convexHull_subset haff)).1
    rw [hmap]
    exact hM
  refine ⟨K', hK', hfin, ?_⟩
  rw [hmap]
  exact hML

end Geometry.SimplicialComplex
