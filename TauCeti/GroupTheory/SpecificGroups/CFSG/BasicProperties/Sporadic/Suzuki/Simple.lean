/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Simple.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Suzuki.Recognition
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Suzuki.NormalGeneration
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Suzuki.Primitive

/-!
# Simplicity of the sporadic Suzuki group

The sporadic Suzuki group `Suz` is simple, both as the permutation model `TauCeti.Sporadic.Suz` on
`1782` points and as the group `SporadicName.Suz.Group` defined by the transcribed presentation
with seven generators and thirty-four relators.

The action of the model on the `1782 = 2 * 3⁴ * 11` points is faithful, and primitive by
`TauCeti.Sporadic.Suz.instIsPreprimitive`. The prime `11` divides the degree, and it divides the
order `448345497600 = 2¹³ * 3⁷ * 5² * 7 * 11 * 13` of the model exactly once
(`TauCeti.Sporadic.card_Suz`). A nontrivial normal subgroup of a primitive group acts
transitively, so its order is divisible by `11`, and then its index is not. It therefore contains
every element whose eleventh power is `1`
(`TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_prime_dvd_card`), in particular the element
`d⁻¹ * (c * f)` of the model, of order `11` (`TauCeti.Sporadic.Suz.orderOf_d_inv_mul_c_mul_f`). The
normal closure of that element is the whole model
(`TauCeti.Sporadic.Suz.normalClosure_d_inv_mul_c_mul_f_eq_top`), so the normal subgroup is the whole
model.

The presented group is isomorphic to the model by the recognition equivalence
`TauCeti.Sporadic.Suz.presentationEquiv`, and simplicity is carried across it.

The order of the model used above is not independent of the presentation: its upper bound is the
bound `TauCeti.SporadicName.natCard_group_Suz_le` for the presented group, carried across the
surjection onto the model. The argument is that of `TauCeti.Sporadic.isSimpleGroup_McL`, with the
same prime. The simplicity proof of the source of the six permutations of the model (see
`TauCeti.Sporadic.Suz`) is not used.

## Main results

* `TauCeti.Sporadic.isSimpleGroup_Suz`: the permutation model of `Suz` on `1782` points is simple.
* `TauCeti.SporadicName.isSimpleGroup_group_Suz`: the presented group of `Suz` is simple.

## References

* M. Suzuki, *A simple group of order 448,345,497,600*, in *Theory of Finite Groups* (Harvard
  Symposium), Benjamin, New York, 1969, 113–119.
* KitaKen1 (Kenta), *FiniteSimpleGroups*, `Suz` construction at commit
  `7f09e33a9ceef6b59ce03e34cd4f0558c763e325`,
  <https://github.com/KitaKen1/finite-simple-groups-lean>, for the six generators of the model.
* R. Lindenbergh, *Group Presentations Library*, version 1.0, record `GPLTable.Suz.1`,
  <https://doris.tudelft.nl/~rlindenbergh/GPL/gpl.g>, for the presentation.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, §1.6, for normal subgroups of primitive permutation groups.
-/

public section

namespace TauCeti.Sporadic

/-- **The permutation model of the sporadic Suzuki group on `1782` points is simple.** -/
instance isSimpleGroup_Suz : IsSimpleGroup Suz :=
  isSimpleGroup_of_normalClosure_eq_top_of_prime_dvd_card (X := Fin 1782) Nat.prime_eleven
    (by rw [Nat.card_fin]; norm_num) (by rw [card_Suz]; norm_num)
    ⟨Suz.d⁻¹ * (Suz.c * Suz.f), Suz.d_inv_mul_c_mul_f_mem⟩
    (orderOf_dvd_iff_pow_eq_one.mp
      (by rw [Subgroup.orderOf_mk, Suz.orderOf_d_inv_mul_c_mul_f]))
    Suz.normalClosure_d_inv_mul_c_mul_f_eq_top

end TauCeti.Sporadic

namespace TauCeti.SporadicName

/-- **The group defined by the transcribed presentation of `Suz` is simple.** -/
instance isSimpleGroup_group_Suz : IsSimpleGroup Suz.Group :=
  Sporadic.Suz.presentationEquiv.isSimpleGroup

end TauCeti.SporadicName
