/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

/-!
# The closure of an open simplex of a realization

In the realization of a simplicial complex, the closed simplex on a face `σ` is the closure of its
open simplex, the set of points whose barycentric support is `σ`: the segment from the barycenter of
`σ` to a point of the closed simplex lies in the open simplex except possibly for its endpoint. So a
condition closed in the closed simplex, such as the sign of a continuous nonvanishing Jacobian, can
be checked on the open simplex.

## Main results

* `AbstractSimplicialComplex.closure_setOf_support_eq`: the closure of the open simplex of a face
  is the closed simplex.
-/

public section

open Set TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- The closure in the realization of the open simplex of a face `σ`, the points with barycentric
support `σ`, is the closed simplex on `σ`. -/
theorem closure_setOf_support_eq (K : AbstractSimplicialComplex ι) (σ : Face K) :
    closure {x : Realization K | x.val.support = σ.val} = range (faceInclusion K σ) := by
  refine Subset.antisymm (closure_minimal (fun x hx ↦
    (mem_range_faceInclusion_iff K σ x).2 (Eq.subset hx))
    (isClosedEmbedding_faceInclusion K σ).isClosed_range) ?_
  rintro _ ⟨y, rfl⟩
  -- Approach `y` along the segment from the barycenter `b` of `σ`.
  let b : StandardSimplex σ.val := ⟨faceBarycenter K σ, faceBarycenter_mem K σ⟩
  have h1 : (1 : unitInterval) ∈ closure (Iio 1) := by
    rw [closure_Iio' ⟨0, zero_lt_one⟩]
    exact self_mem_Iic
  have h := map_mem_closure ((continuous_faceInclusion K σ).comp
    (StandardSimplex.continuous_lineMap b y)) h1
    (t := {x : Realization K | x.val.support = σ.val}) fun t ht ↦ ?_
  · simpa using h
  · have ht' : (0 : ℝ) < 1 - t := sub_pos.2 (Subtype.coe_lt_coe.2 ht)
    refine Finset.Subset.antisymm ((mem_range_faceInclusion_iff K σ _).1 ⟨_, rfl⟩) fun v hv ↦ ?_
    rw [Finsupp.mem_support_iff, Function.comp_apply, faceInclusion_val,
      StandardSimplex.lineMap_apply]
    have hb : 0 < b.val v := by
      have : (0 : ℝ) < σ.val.card := by exact_mod_cast Finset.card_pos.2 ⟨v, hv⟩
      simpa [b, hv] using this
    exact (add_pos_of_pos_of_nonneg (mul_pos ht' hb)
      (mul_nonneg t.property.1 (StandardSimplex.nonneg y v))).ne'

end AbstractSimplicialComplex
