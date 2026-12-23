/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Simple.Basic
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Rudvalis.Order
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Rudvalis.Perfect
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Rudvalis.Primitive

/-!
# Simplicity of the permutation model of the Rudvalis group

The permutation model `TauCeti.Sporadic.Ru` of the Rudvalis group on `4060` points is simple.

Its action on the `4060 = 2² · 5 · 7 · 29` points is faithful, and primitive by
`TauCeti.Sporadic.Ru.instIsPreprimitive`. The prime `29` divides the order
`145926144000 = 2¹⁴ · 3³ · 5³ · 7 · 13 · 29` of the model exactly once
(`TauCeti.Sporadic.card_Ru`). A nontrivial normal subgroup of a primitive group acts
transitively, so its order is divisible by `29`, and then its index is not. It therefore contains
every element whose `29`-th power is `1`
(`TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_prime_dvd_card`), in particular the element
`Ru.b * (Ru.a * Ru.b) ^ 2`, of order `29`
(`TauCeti.Sporadic.Ru.orderOf_b_mul_a_mul_b_pow_two`).

That element normally generates the model
(`TauCeti.Sporadic.Ru.normalClosure_b_mul_a_mul_b_pow_two_eq_top`), so the normal subgroup is the
whole model.

The argument is that of `TauCeti.Sporadic.isSimpleGroup_Co2`, with the prime `29` in place of
`23` and with a word in the two generators in place of a generator, neither generator of this
model having order `29`.

This proves simplicity of the permutation model, not recognition of the abstract presentation of
`Ru`, whose order is not bounded here.

## Main results

* `TauCeti.Sporadic.isSimpleGroup_Ru`: the permutation model of `Ru` on `4060` points is simple.

## References

* A. Rudvalis, *A rank 3 simple group of order `2¹⁴ · 3³ · 5³ · 7 · 13 · 29`. I*, J. Algebra
  **86** (1984), 181–218, for the group and its rank `3` action on `4060` points.
* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, the Rudvalis group `Ru`, for its order and the maximal subgroup `²F₄(2)` of index
  `4060`, <https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/Ru>.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, §1.6, for normal subgroups of primitive permutation groups.
-/

public section

namespace TauCeti.Sporadic

/-- The permutation model of the Rudvalis group `Ru` on `4060` points is simple. -/
instance isSimpleGroup_Ru : IsSimpleGroup Ru :=
  isSimpleGroup_of_normalClosure_eq_top_of_prime_dvd_card (X := Fin 4060) (p := 29)
    (by decide) (by rw [Nat.card_fin]; norm_num) (by rw [card_Ru]; norm_num)
    ⟨Ru.b * (Ru.a * Ru.b) ^ 2, Ru.b_mul_a_mul_b_pow_two_mem⟩
    (orderOf_dvd_iff_pow_eq_one.mp
      (by rw [Subgroup.orderOf_mk, Ru.orderOf_b_mul_a_mul_b_pow_two]))
    Ru.normalClosure_b_mul_a_mul_b_pow_two_eq_top

end TauCeti.Sporadic
