/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Quotient
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Regression examples: blocks of `S₃` and of its quotient of order two

The map `TauCeti.QuotientBlockExamples.signC₂ : S₃ →* C₂` is the quotient of `S₃` by its normal
subgroup `C₃` of rotations.

* At `p = 3` the kernel is a `p`-group, and the single block of `𝔽₃[S₃]` maps to `1 = e₊ + e₋`, so
  it dominates both blocks of `𝔽₃[C₂]`: domination is not a bijection of blocks.
* At `p = 2` the kernel is a `p'`-group with `e_N = 1 + ρ + ρ²`. The block `1 + ρ + ρ²` of `𝔽₂[S₃]`
  lies below `e_N` and maps to the single block `1` of `𝔽₂[C₂]`, while the block `ρ + ρ²` maps
  to `0`.
* For the trivial subgroup, the map on centres is the identity.
-/

public section

open MonoidAlgebra
open TauCeti.GroupAlgebraBlockExamples

namespace TauCeti.QuotientBlockExamples

/-- The quotient map `S₃ →* C₂` by the rotations: a rotation goes to `1`, a transposition to `t`. -/
def signC₂ : S₃ →* C₂ where
  toFun g := if g * g * g = 1 then 1 else t
  map_one' := by decide
  map_mul' := by decide

theorem signC₂_apply (g : S₃) : signC₂ g = if g * g * g = 1 then 1 else t := (rfl)

theorem signC₂_surjective : Function.Surjective signC₂ := by
  simp only [Function.Surjective, signC₂_apply]
  decide

/-! ### `p = 3` -/

/-- **The single block of `𝔽₃[S₃]` dominates both blocks of `𝔽₃[C₂]`.** -/
theorem centerMapDomain_signC₂_eq_ePlus_add_eMinus
    {b : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) S₃)} (hb : IsBlockIdempotent b) :
    centerMapDomain (ZMod 3) signC₂ signC₂_surjective b = toCenter ePlus + toCenter eMinus := by
  have h := completeOrthogonalIdempotents_ePlus_eMinus.complete
  rw [Fin.sum_univ_two] at h
  rw [(isBlockIdempotent_iff_eq_one_zmod_three_s₃ b).1 hb, map_one, ← h]
  rfl

/-- The image of the single block of `𝔽₃[S₃]` is not a block of `𝔽₃[C₂]`. -/
theorem not_isBlockIdempotent_centerMapDomain_signC₂
    {b : Subalgebra.center (ZMod 3) (MonoidAlgebra (ZMod 3) S₃)} (hb : IsBlockIdempotent b) :
    ¬ IsBlockIdempotent (centerMapDomain (ZMod 3) signC₂ signC₂_surjective b) := by
  rw [(isBlockIdempotent_iff_eq_one_zmod_three_s₃ b).1 hb, map_one]
  exact not_isBlockIdempotent_one_zmod_three_c₂

/-! ### `p = 2` -/

/-- The block `1 + ρ + ρ²` of `𝔽₂[S₃]` maps to the single block `1` of `𝔽₂[C₂]`. -/
theorem centerMapDomain_signC₂_blockOneS₃ :
    centerMapDomain (ZMod 2) signC₂ signC₂_surjective blockOneS₃ = 1 := by
  have h1 : signC₂ ρ = 1 := by rw [signC₂_apply]; decide
  have h2 : signC₂ (ρ ^ 2) = 1 := by rw [map_pow, h1, one_pow]
  refine Subtype.ext ((coe_centerMapDomain ..).trans ?_)
  rw [coe_blockOneS₃, ← mapDomainRingHom_apply, map_add, map_add, map_one, mapDomainRingHom_apply,
    mapDomainRingHom_apply, of_apply, of_apply, mapDomain_single, mapDomain_single, h1, h2,
    ← one_def, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul, zero_add]
  exact (OneMemClass.coe_one _).symm

/-- The block `ρ + ρ²` of `𝔽₂[S₃]`, which does not lie below `e_N`, maps to `0` in `𝔽₂[C₂]`. -/
theorem centerMapDomain_signC₂_blockTwoS₃ :
    centerMapDomain (ZMod 2) signC₂ signC₂_surjective blockTwoS₃ = 0 := by
  rw [eq_sub_of_add_eq' blockOneS₃_add_blockTwoS₃, map_sub, map_one,
    centerMapDomain_signC₂_blockOneS₃, sub_self]

/-! ### The trivial subgroup -/

/-- The quotient by the trivial subgroup induces the identity on centres. -/
theorem centerMapDomain_id {R G : Type*} [CommRing R] [Group G] :
    centerMapDomain R (MonoidHom.id G) Function.surjective_id =
      AlgHom.id R (Subalgebra.center R (MonoidAlgebra R G)) :=
  AlgHom.ext fun _ ↦ Subtype.ext <| (coe_centerMapDomain ..).trans (MonoidAlgebra.mapDomain_id _)

end TauCeti.QuotientBlockExamples
