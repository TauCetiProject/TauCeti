/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Covering
import Mathlib.Algebra.Field.ZMod

/-!
# Regression examples: covering of blocks for `S₃`

* For `p = 2` and the normal subgroup `A₃` of `S₃`, the idempotent `e_N` of the principal block of
  `𝔽₂[A₃]` is `1 + ρ + ρ²`. So the block `1 + ρ + ρ²` of `𝔽₂[S₃]` covers the principal block of
  `𝔽₂[A₃]`, and the block `ρ + ρ²` does not.
* For the trivial subgroup, every block of `k[G]` covers the only block of `k[1]`: the orbit sum of
  a block need not be a single block of `G`.
-/

public section

open MonoidAlgebra
open TauCeti.GroupAlgebraBlockExamples

namespace TauCeti.BlockCoveringExamples

/-- The order of `A₃` is `3`, which is `1` in `𝔽₂`. -/
private theorem natCard_alternatingGroup_three :
    (Nat.card (alternatingGroup (Fin 3)) : ZMod 2) = 1 := by
  rw [Nat.card_eq_fintype_card, show Fintype.card (alternatingGroup (Fin 3)) = 3 by decide]
  rfl

/-- The average of `A₃` over `𝔽₂` is the block idempotent `1 + ρ + ρ²` of `𝔽₂[S₃]`. -/
theorem groupAlgebraSubgroupAverage_alternatingGroup :
    groupAlgebraSubgroupAverage (ZMod 2) (alternatingGroup (Fin 3)) = blockOneS₃ := by
  classical
  have hmem (g : S₃) : g ∈ alternatingGroup (Fin 3) ↔ g * g * g = 1 := by
    rw [Equiv.Perm.mem_alternatingGroup]
    revert g
    decide
  ext g
  rw [groupAlgebraSubgroupAverage_coeff, coeff_blockOneS₃, natCard_alternatingGroup_three,
    Ring.inverse_one]
  simp only [hmem]

/-- The block `1 + ρ + ρ²` of `𝔽₂[S₃]` covers the principal block of `𝔽₂[A₃]`. -/
theorem blockCovers_blockOneS₃ :
    BlockCovers blockOneS₃ (principalBlockIdempotent (ZMod 2) (alternatingGroup (Fin 3))) := by
  rw [blockCovers_principalBlockIdempotent_iff_mul_groupAlgebraSubgroupAverage
    (natCard_alternatingGroup_three ▸ one_ne_zero), groupAlgebraSubgroupAverage_alternatingGroup]
  exact isBlockIdempotent_blockOneS₃.isIdempotentElem_val.eq

/-- The block `ρ + ρ²` of `𝔽₂[S₃]` does not cover the principal block of `𝔽₂[A₃]`. -/
theorem not_blockCovers_blockTwoS₃ :
    ¬ BlockCovers blockTwoS₃ (principalBlockIdempotent (ZMod 2) (alternatingGroup (Fin 3))) := by
  rw [blockCovers_principalBlockIdempotent_iff_mul_groupAlgebraSubgroupAverage
    (natCard_alternatingGroup_three ▸ one_ne_zero), groupAlgebraSubgroupAverage_alternatingGroup,
    ← Subalgebra.coe_mul, mul_comm, blockOneS₃_mul_blockTwoS₃]
  exact fun h ↦ isBlockIdempotent_blockTwoS₃.ne_zero (Subtype.ext h.symm)

/-- Every block of `k[G]` covers the block of the trivial subgroup. -/
theorem blockCovers_bot {k G : Type*} [Field k] [Group G]
    (B : Subalgebra.center k (MonoidAlgebra k G)) :
    BlockCovers B (principalBlockIdempotent k (⊥ : Subgroup G)) := by
  rw [principalBlockIdempotent_eq_one_of_subsingleton]
  exact blockCovers_one B

end TauCeti.BlockCoveringExamples
