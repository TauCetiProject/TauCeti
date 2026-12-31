/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Domination.Basic

/-!
# Domination of blocks along quotients of `S₃` and `S₃ × C₂`

The relation `TauCeti.BlockDominates` along the sign `S₃ → C₂`, which is the quotient map by
`N = ⟨ρ⟩`, and along the projection `S₃ × C₂ → C₂`, the quotient map by `N = S₃ × 1`.

* `S₃ → C₂`, `p = 2`: the principal block `1 + ρ + ρ²` of `𝔽₂[S₃]` maps to `3 = 1` and dominates
  the only block `1` of `𝔽₂[C₂]`. The block `ρ + ρ²` maps to `2 = 0` and dominates no block.
* `S₃ → C₂`, `p = 3`: the only block `1` of `𝔽₃[S₃]` dominates the two blocks `e₊` and `e₋` of
  `𝔽₃[C₂]`. So a block can dominate several blocks, and its image need not be a block idempotent.
* `S₃ × C₂ → C₂`, `p = 2`, with a kernel of order `6`: the only block of `𝔽₂[C₂]` is dominated by
  the principal block of `𝔽₂[S₃ × C₂]` alone.
-/

public section

namespace TauCeti.Examples.BlockDomination

open _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples

/-- The sign of a permutation of three letters, with values in `C₂ = {1, t}`. -/
def signC₂ : S₃ →* C₂ where
  toFun g := if Equiv.Perm.sign g = 1 then 1 else t
  map_one' := by decide
  map_mul' := by decide +kernel

/-- The sign `S₃ → C₂` is surjective. -/
theorem signC₂_surjective : Function.Surjective signC₂ := by
  decide +kernel

/-- The sign of the `3`-cycle `ρ` is trivial. -/
theorem signC₂_ρ : signC₂ ρ = 1 := by
  decide +kernel

/-! ### `S₃ → C₂` at `p = 2` -/

/-- The block `1 + ρ + ρ²` of `𝔽₂[S₃]` maps to `3 = 1`. -/
theorem centerMapDomain_blockOneS₃ :
    centerMapDomain (ZMod 2) signC₂ signC₂_surjective blockOneS₃ = 1 := by
  have h2 : (1 + 1 : MonoidAlgebra (ZMod 2) C₂) = 0 := by
    rw [← map_one (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) C₂)), ← map_add,
      CharTwo.add_self_eq_zero, map_zero]
  refine Subtype.ext ?_
  rw [coe_centerMapDomain, coe_blockOneS₃, ← mapDomainRingHom_apply, map_add, map_add, map_one,
    mapDomainRingHom_apply, mapDomainRingHom_apply, of_apply, of_apply, mapDomain_single,
    mapDomain_single, map_pow, signC₂_ρ, one_pow, OneMemClass.coe_one, ← one_def, add_assoc,
    h2, add_zero]

/-- The block `ρ + ρ²` of `𝔽₂[S₃]` maps to `2 = 0`. -/
theorem centerMapDomain_blockTwoS₃ :
    centerMapDomain (ZMod 2) signC₂ signC₂_surjective blockTwoS₃ = 0 := by
  have h := congrArg (centerMapDomain (ZMod 2) signC₂ signC₂_surjective) blockOneS₃_add_blockTwoS₃
  rwa [map_add, map_one, centerMapDomain_blockOneS₃, add_eq_left] at h

/-- The principal block `1 + ρ + ρ²` of `𝔽₂[S₃]` dominates the only block `1` of `𝔽₂[C₂]`. -/
theorem blockDominates_blockOneS₃ : BlockDominates signC₂ blockOneS₃ 1 := by
  rw [blockDominates_iff_mul_centerMapDomain signC₂_surjective, centerMapDomain_blockOneS₃,
    one_mul]

/-- The block `ρ + ρ²` of `𝔽₂[S₃]` dominates no block of `𝔽₂[C₂]`. -/
theorem not_blockDominates_blockTwoS₃ {c : Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) C₂)}
    (hc : IsBlockIdempotent c) : ¬ BlockDominates signC₂ blockTwoS₃ c :=
  (centerMapDomain_eq_zero_iff signC₂_surjective isBlockIdempotent_blockTwoS₃.isIdempotentElem).1
    centerMapDomain_blockTwoS₃ c hc

/-! ### `S₃ → C₂` at `p = 3` -/

/-- **Domination is not a bijection.** The only block `1` of `𝔽₃[S₃]` dominates both blocks `e₊`
and `e₋` of `𝔽₃[C₂]`, and its image `1` is not a block idempotent. -/
theorem blockDominates_ePlus_and_eMinus :
    BlockDominates signC₂ 1 (toCenter ePlus) ∧ BlockDominates signC₂ 1 (toCenter eMinus) ∧
      ¬ IsBlockIdempotent (centerMapDomain (ZMod 3) signC₂ signC₂_surjective 1) := by
  refine ⟨blockDominates_one _ _, blockDominates_one _ _, ?_⟩
  rw [map_one]
  exact not_isBlockIdempotent_one_zmod_three_c₂

/-! ### `S₃ × C₂ → C₂` at `p = 2` -/

/-- **A kernel that is neither a `2`-group nor of odd order.** Along `S₃ × C₂ → C₂`, with kernel
`S₃ × 1` of order `6`, a block of `𝔽₂[S₃ × C₂]` dominates the only block `1` of `𝔽₂[C₂]` exactly
when it is the principal block. -/
theorem blockDominates_snd_one_iff
    {b : Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) (S₃ × C₂))}
    (hb : IsBlockIdempotent b) :
    BlockDominates (MonoidHom.snd S₃ C₂) b 1 ↔
      b = principalBlockIdempotent (ZMod 2) (S₃ × C₂) := by
  rw [← (isBlockIdempotent_iff_eq_one_zmod_two_c₂ _).1
    (isBlockIdempotent_principalBlockIdempotent (ZMod 2) C₂)]
  exact hb.blockDominates_principalBlockIdempotent_iff Prod.snd_surjective

end TauCeti.Examples.BlockDomination
