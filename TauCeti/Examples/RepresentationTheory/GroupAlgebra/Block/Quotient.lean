/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Domination
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Quotient

/-!
# Regression examples: blocks of `S₃` and of its quotient of order two

The map `TauCeti.Examples.BlockDomination.signC₂ : S₃ →* C₂` is the quotient of `S₃` by its normal
subgroup `C₃` of rotations.

* At `p = 3` the kernel is a `p`-group, and the single block of `𝔽₃[S₃]` maps to `1 = e₊ + e₋`, so
  it dominates both blocks of `𝔽₃[C₂]`: domination is not a bijection of blocks.
* At `p = 2` the kernel is a `p'`-group with `e_N = 1 + ρ + ρ²`. The block `1 + ρ + ρ²` of `𝔽₂[S₃]`
  lies below `e_N` and maps to the single block `1` of `𝔽₂[C₂]`
  (`TauCeti.Examples.BlockDomination.centerMapDomain_blockOneS₃`), while the block `ρ + ρ²` maps
  to `0` (`TauCeti.Examples.BlockDomination.centerMapDomain_blockTwoS₃`).
* For the trivial subgroup, the map on centres is the identity.
-/

public section

open MonoidAlgebra
open TauCeti.GroupAlgebraBlockExamples TauCeti.Examples.BlockDomination

namespace TauCeti.QuotientBlockExamples

/-! ### `p = 3` -/

/-- **The single block of `𝔽₃[S₃]` dominates both blocks of `𝔽₃[C₂]`.** -/
theorem centerMapDomain_signC₂_eq_ePlus_add_eMinus
    {b : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) S₃)} (hb : IsBlockIdempotent b) :
    centerMapDomain (ZMod 3) signC₂ signC₂_surjective b = toCenter ePlus + toCenter eMinus := by
  have h := completeOrthogonalIdempotents_ePlus_eMinus.complete
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [(isBlockIdempotent_iff_eq_one_zmod_three_s₃ b).1 hb, map_one, h]

/-- The image of the single block of `𝔽₃[S₃]` is not a block of `𝔽₃[C₂]`. -/
theorem not_isBlockIdempotent_centerMapDomain_signC₂
    {b : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) S₃)} (hb : IsBlockIdempotent b) :
    ¬ IsBlockIdempotent (centerMapDomain (ZMod 3) signC₂ signC₂_surjective b) := by
  rw [(isBlockIdempotent_iff_eq_one_zmod_three_s₃ b).1 hb]
  exact blockDominates_ePlus_and_eMinus.2.2

/-! ### The trivial subgroup -/

/-- The quotient by the trivial subgroup induces the identity on centres. -/
example {R G : Type*} [CommRing R] [Group G] :
    centerMapDomain R (MonoidHom.id G) Function.surjective_id =
      AlgHom.id R (Subalgebra.center R (MonoidAlgebra R G)) :=
  AlgHom.ext centerMapDomain_id

end TauCeti.QuotientBlockExamples
