/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Analysis.Convex.Exposed.LowerFace
public import TauCeti.Analysis.Convex.Polyhedron.Basic
import TauCeti.Analysis.Convex.Exposed.PrimitiveNormal
import TauCeti.Analysis.Convex.Polyhedron.Face

/-!
# Primitive normals of the faces of codimension one of a polyhedron

A convex polyhedron in `K → ℝ` has finitely many faces, and a face of codimension one has at most
two primitive integer normals, opposite to each other. So only finitely many primitive integer
vectors `ν` have a lower face `TauCeti.lowerFace ν P` of codimension one in the ambient space. For a
full-dimensional `P` these are inner normals of facets; if `P` itself has codimension one, they are
primitive normals of the hyperplane spanned by `P`; and if `P` is nonempty of smaller dimension,
there are none.

## Main results

* `TauCeti.IsConvexPolyhedron.finite_setOf_finrank_vectorSpan_lowerFace_add_one_eq`: finitely many
  primitive integer vectors have a lower face of codimension one.
-/

public section

open Module Set

namespace TauCeti

variable {K : Type*} [Fintype K]

/-- **Finiteness of primitive normals.** Only finitely many primitive integer vectors have a lower
face of codimension one on a given convex polyhedron. -/
theorem IsConvexPolyhedron.finite_setOf_finrank_vectorSpan_lowerFace_add_one_eq {P : Set (K → ℝ)}
    (hP : IsConvexPolyhedron P) :
    {ν : K → ℤ | IsPrimitive ν ∧
      finrank ℝ (vectorSpan ℝ (lowerFace ν P)) + 1 = Fintype.card K}.Finite := by
  refine Finite.of_finite_fibers (lowerFace · P)
    (hP.finite_setOf_isExposed.subset (image_subset_iff.2 fun ν _ ↦ isExposed_lowerFace ν P)) ?_
  -- The vectors with a given lower face are normals of it, so there are at most two of them.
  rintro _ ⟨ν, ⟨hν, hdim⟩, rfl⟩
  have hconst (μ : K → ℤ) : ∃ c : ℝ, ∀ y ∈ lowerFace μ P, ∑ i, (μ i : ℝ) * y i = c := by
    rcases (lowerFace μ P).eq_empty_or_nonempty with h | ⟨q, hq⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨_, fun y hy ↦ le_antisymm ((mem_lowerFace.1 hy).2 q (lowerFace_subset hq))
        ((mem_lowerFace.1 hq).2 y (lowerFace_subset hy))⟩
  obtain ⟨c, hc⟩ := hconst ν
  refine (toFinite {ν, -ν}).subset ?_
  rintro μ ⟨⟨hμ, -⟩, hμν : lowerFace μ P = lowerFace ν P⟩
  obtain ⟨d, hd⟩ := hconst μ
  exact hν.eq_or_eq_neg_of_forall_sum_mul_eq hμ hdim hc (hμν ▸ hd)

end TauCeti
