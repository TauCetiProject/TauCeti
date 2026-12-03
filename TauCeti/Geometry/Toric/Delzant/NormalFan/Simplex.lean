/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.ProjectiveSpace.Basic
public import TauCeti.Geometry.Toric.Delzant.NormalFan.Basic
public import TauCeti.Geometry.Toric.Delzant.Simplex

/-!
# The normal fan of the standard simplex is the fan of projective space

On `ℝ^κ` with its integral lattice `ℤ^κ`, the standard simplex of size `a > 0`
(`TauCeti.Toric.simplexNormal κ`, `TauCeti.Toric.simplexSupport a`) is the moment polytope of
complex projective space `ℂPⁿ`, `n = #κ`. Its inward facet normals are the coordinate vectors
`e k` and the vector `-∑ k, e k`, which are exactly the ray generators of the fan of projective
space for the standard basis of `ℤ^κ`
(`TauCeti.Toric.projectiveSpaceGenerator_basisFun`). This file proves that the normal fan of the
simplex is that fan (`TauCeti.Toric.normalFan_simplex`): the symplectic toric manifold of the
simplex and the toric variety of the fan of projective space have the same fan.

The normal cone at a point `x` of the simplex is spanned by the normals of the facets through `x`,
so it is the cone of the fan of projective space indexed by the set of these facets
(`TauCeti.Toric.normalCone_simplex`). The sets of facets through the points of the simplex are
exactly the proper subsets of the facets (`TauCeti.Toric.exists_activeSet_simplex_eq_iff`).

* No point lies on all `#κ + 1` facets: on the coordinate facets `x (e k) = 0` every coordinate
  vanishes, while on the slanted facet the coordinates sum to `a > 0`.
* A proper subset `S` of the facets omits some facet `o`, and the vertex at which all facets but
  `o` meet, `0` for the slanted facet and `a e p*` for the coordinate facet of `p`, lies on all the
  facets in `S`. The face dictionary of a Delzant polytope
  (`TauCeti.Toric.IsDelzant.exists_activeSet_eq`) then gives a point lying on exactly the facets
  in `S`.

## Main results

* `TauCeti.Toric.projectiveSpaceGenerator_basisFun`: the ray generators of the fan of projective
  space are the normals of the simplex.
* `TauCeti.Toric.normalCone_simplex`: the normal cones of the simplex are cones of the fan of
  projective space.
* `TauCeti.Toric.exists_activeSet_simplex_eq_iff`: the sets of facets through the points of the
  simplex are the proper subsets of the facets.
* `TauCeti.Toric.normalFan_simplex`: the normal fan of the simplex is the fan of projective space.

## References

* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Sections 1.4 and 1.5.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011, Example 2.3.10 and Section 3.1.
-/

public section

noncomputable section

open Set

namespace TauCeti.Toric

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {a : ℝ}

/-- The ray generators of the fan of projective space for the standard basis of `ℤ^κ` are the
inward facet normals `e k` and `-∑ k, e k` of the standard simplex. -/
theorem projectiveSpaceGenerator_basisFun :
    projectiveSpaceGenerator (Pi.basisFun ℤ κ) = simplexNormal κ := by
  funext o
  cases o with
  | none => simp [Finset.univ_sum_single, Pi.one_def]
  | some k => simp

/-- The normal cone of the standard simplex at a point `x` is the cone of the fan of projective
space indexed by the facets through `x`. -/
theorem normalCone_simplex (x : StrongDual ℝ (κ → ℝ)) :
    normalCone ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a) x =
      projectiveSpaceCone (Pi.basisFun ℤ κ) ((Int.castAddHom ℝ).compLeft κ)
        (activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
          (simplexSupport a) x) := by
  rw [normalCone_def, projectiveSpaceCone_def, image_image, projectiveSpaceGenerator_basisFun]

/-- No point lies on all the facets of the standard simplex of positive size. -/
theorem activeSet_simplex_ne_univ (ha : a ≠ 0) (x : StrongDual ℝ (κ → ℝ)) :
    activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
      (simplexSupport a) x ≠ univ := by
  intro h
  have hsum := none_mem_activeSet_simplex_iff.1 (h ▸ mem_univ none)
  have hk (k : κ) : x (Pi.single k 1) = 0 := some_mem_activeSet_simplex_iff.1 (h ▸ mem_univ _)
  simp only [hk, Finset.sum_const_zero] at hsum
  exact ha hsum.symm

/-- **The faces of the simplex.** For `a > 0`, the sets of facets through the points of the
standard simplex of size `a` are exactly the proper subsets of the facets. -/
theorem exists_activeSet_simplex_eq_iff [Nonempty κ] (ha : 0 < a)
    (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft κ)) {S : Set (Option κ)} :
    (∃ x ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ) (simplexSupport a),
        activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
          (simplexSupport a) x = S) ↔
      S ≠ univ := by
  refine ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ activeSet_simplex_ne_univ ha.ne' x, fun hS ↦ ?_⟩
  obtain ⟨o, ho⟩ := (ne_univ_iff_exists_notMem S).1 hS
  -- The vertex at which all facets but `o` meet lies on all the facets in `S`.
  obtain ⟨v, hv, hvo⟩ : ∃ v ∈ (facetPolyhedron ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ)
      (simplexSupport a)).extremePoints ℝ, ∀ o' ≠ o,
        o' ∈ activeSet (facetPairing ((Int.castAddHom ℝ).compLeft κ) (simplexNormal κ))
          (simplexSupport a) v := by
    cases o with
    | none =>
      refine ⟨0, (mem_extremePoints_facetPolyhedron_simplex_iff ha).2 (Or.inl rfl), ?_⟩
      rintro (_ | k) hk
      · exact absurd rfl hk
      · simp
    | some p =>
      exact ⟨a • ContinuousLinearMap.proj p,
        (mem_extremePoints_facetPolyhedron_simplex_iff ha).2 (Or.inr ⟨p, rfl⟩),
        fun o' ho' ↦ (mem_activeSet_simplex_smul_proj_iff ha.ne').2 ho'⟩
  refine (isDelzant_simplex ha).exists_activeSet_eq hi ⟨v, ?_⟩
  rw [facetFace_def]
  exact ⟨extremePoints_subset hv, fun o' ho' ↦ hvo o' fun h ↦ ho (h ▸ ho')⟩

/-- **The normal fan of the simplex.** The normal fan of the standard simplex of size `a > 0` in
`ℝ^κ`, the moment polytope of complex projective space, is the fan of projective space for the
standard basis of `ℤ^κ`. -/
theorem normalFan_simplex [Nonempty κ] (ha : 0 < a)
    (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft κ)) :
    (isDelzant_simplex ha).normalFan hi = Fan.projectiveSpace (Pi.basisFun ℤ κ) hi := by
  ext σ
  rw [IsDelzant.mem_normalFan_cones_iff, Fan.mem_projectiveSpace_cones]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (exists_activeSet_simplex_eq_iff ha hi).1 ⟨x, hx, rfl⟩,
      (normalCone_simplex x).symm⟩
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (exists_activeSet_simplex_eq_iff ha hi).2 hS
    exact ⟨x, hx, normalCone_simplex x⟩

end TauCeti.Toric
