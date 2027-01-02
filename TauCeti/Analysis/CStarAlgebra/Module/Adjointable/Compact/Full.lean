/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.Full

/-!
# A Hilbert module over its compact operators

For a complete Hilbert `A`-module `E`, the compact operators `K_A(E)` act on `E` by evaluation.
With the convention that the inner product is linear in the second variable, the corresponding
inner product is `⟪x, y⟫ = θ_{y,x}`. This module is full regardless of whether `E` is full over
`A`, since finite sums of rank-one operators are dense in `K_A(E)`. In particular this allows
one to apply results on full modules to construct frames over the original algebra.

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 3.
-/

public section

open TauCeti.AdjointableMap

namespace CStarModule

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

@[simp]
theorem compactOperatorIdeal_smul (k : compactOperatorIdeal A E) (x : E) :
    k • x = (k : TauCeti.AdjointableMap A E E) x :=
  TauCeti.AdjointableMap.smul_def (k : TauCeti.AdjointableMap A E E) x

variable [CompleteSpace E]

/-- The canonical Hilbert module over `K_A(E)`, with `⟪x, y⟫ = θ_{y,x}`. -/
noncomputable instance instCStarModuleCompactOperatorIdeal :
    CStarModule (compactOperatorIdeal A E) E where
  inner x y := rankOneIdeal A y x
  inner_add_right := Subtype.ext (by simp)
  inner_self_nonneg {x} := by
    rw [← Subtype.coe_le_coe, coe_rankOneIdeal]
    exact rankOne_self_nonneg x
  inner_self {x} := by
    simp only [Subtype.ext_iff, coe_rankOneIdeal]
    constructor
    · intro h
      exact eq_zero_of_rankOne_self_apply_eq_zero (A := A) (by simp [h])
    · intro h
      simp [h]
  inner_smul_right := Subtype.ext (by simp)
  inner_smul_right_complex := Subtype.ext (by simp)
  star_inner x y := star_rankOneIdeal y x
  norm_eq_sqrt_norm_inner_self x := by
    rw [← (compactOperatorIdeal A E).isometry_starAlgHom.norm_map_of_map_zero (map_zero _),
      TwoSidedIdeal.starAlgHom_apply, coe_rankOneIdeal, norm_rankOne_self,
      Real.sqrt_sq (norm_nonneg x)]

@[simp]
theorem inner_compactOperatorIdeal (x y : E) :
    inner (compactOperatorIdeal A E) x y = rankOneIdeal A y x :=
  -- This is the inner product field of `instCStarModuleCompactOperatorIdeal`.
  rfl

/-- Every complete Hilbert module is full over its module-compact operators. -/
theorem isFull_compactOperatorIdeal : IsFull (compactOperatorIdeal A E) E := by
  refine isFull_iff_dense.mpr fun T ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨n, x, y, h⟩ := mem_compactOperator_iff_forall_exists_sum.mp
    (mem_compactOperatorIdeal.mp T.property) ε hε
  refine ⟨∑ i, rankOneIdeal A (x i) (y i), sum_mem (fun i _ ↦ ?_), ?_⟩
  · rw [← inner_compactOperatorIdeal]
    exact inner_mem_innerSubmodule _ _
  · rw [Subtype.dist_eq, dist_eq_norm]
    simpa using h

end CStarModule
