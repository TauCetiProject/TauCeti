/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
import TauCeti.Analysis.CStarAlgebra.InfiniteSum
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact.Full
import TauCeti.Analysis.CStarAlgebra.Module.Full.StrictSum
import TauCeti.Analysis.CStarAlgebra.Multiplier.Strict.Sum

/-!
# Countable Parseval frames of countably generated Hilbert C⋆-modules

Every countably generated complete Hilbert `A`-module `E` has a countable family `ξ` such that
`∑ i, θ_{ξ i, ξ i} = 1` strongly and every finite partial sum has norm at most one.
This supplies the rank-one expansions used to construct connections in the Kasparov product.

We apply `CStarModule.IsFull.exists_seq_hasSum_inner_eq_one` to `E` over its compact operators
`K_A(E)`. Its inner squares are exactly the rank-one operators `θ_{x,x}`. The partition of a
strictly positive element and the double sum are handled by the strict-sum theorem, using
`TauCeti.CStarAlgebra.exists_seq_sum_mul_mul_eq`. Only `K_A(E)` needs to be σ-unital, which
follows from countable generation. The coefficient algebra `A` need not be σ-unital.

## References

* Michael Frank and David R. Larson, *Frames in Hilbert C⋆-modules and C⋆-algebras*, J. Operator
  Theory 48 (2002), 273–314.
-/

public section

open Filter Topology TauCeti TauCeti.AdjointableMap

namespace CStarModule

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- **Countable Parseval frames.** A countably generated complete Hilbert module admits a
countable family `ξ` with `∑ i, θ_{ξ i, ξ i} x = x` for each `x` and contractive finite sums. -/
theorem IsCountablyGenerated.exists_hasSum_rankOne_self (h : IsCountablyGenerated A E) :
    ∃ ξ : ℕ → E, (∀ s : Finset ℕ, ‖∑ i ∈ s, rankOne A (ξ i) (ξ i)‖ ≤ 1) ∧
      ∀ x, HasSum (fun i ↦ rankOne A (ξ i) (ξ i) x) x := by
  -- Share the ideal algebra instance across the strict sum and the action on vectors.
  let : NonUnitalCStarAlgebra (compactOperatorIdeal A E) := inferInstance
  obtain ⟨ξ, hmul⟩ := (isFull_compactOperatorIdeal (A := A) (E := E)).exists_seq_hasSum_inner_eq_one
    h.exists_isStrictlyPositive
  rw [DoubleCentralizerStrict.hasSum_coe_one_iff_of_isSelfAdjoint
    fun n ↦ .of_nonneg (inner_self_nonneg (A := compactOperatorIdeal A E) (x := ξ n))] at hmul
  let b := fun i ↦ inner (compactOperatorIdeal A E) (ξ i) (ξ i)
  have hpos (i) : 0 ≤ b i := inner_self_nonneg (A := compactOperatorIdeal A E) (x := ξ i)
  refine ⟨ξ, fun s ↦ ?_, fun x ↦ ?_⟩
  · have hnorm := CStarAlgebra.norm_sum_le_one_of_forall_hasSum_mul hpos hmul s
    -- The inclusion of the compact ideal preserves the norm.
    have hcoe : ‖((∑ i ∈ s, b i : compactOperatorIdeal A E) : AdjointableMap A E E)‖ ≤ 1 := hnorm
    simpa [b] using hcoe
  · have hlim := tendsto_smul (l := atTop.map (fun s : Finset ℕ ↦ ∑ i ∈ s, b i))
      (fun k ↦ by
        rw [tendsto_map'_iff]
        simp only [Function.comp_def, Finset.sum_mul]
        exact hmul k) x
    rw [tendsto_map'_iff] at hlim
    simp only [Function.comp_def, CStarModule.sum_smul] at hlim
    -- Unconditional summation is convergence along the finite subsets ordered by inclusion.
    simpa only [b, inner_compactOperatorIdeal, compactOperatorIdeal_smul,
      coe_rankOneIdeal] using! hlim

end CStarModule
