/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Transitive subgroups supplement point stabilizers

A subgroup `T` of `G` acting transitively on `Ω` supplements every point stabilizer,
`T ⊔ stabilizer G a = ⊤` (`Subgroup.sup_stabilizer_eq_top`): each `g` is the product of an element
`t` of `T` with `t • a = g • a` and the element `t⁻¹ * g`, which fixes `a`. This is the case of
`Subgroup.eq_top_of_stabilizer_le` for the subgroup `T ⊔ stabilizer G a`. Neither normality of
`T` nor faithfulness of the action is assumed.

## Main results

* `Subgroup.sup_stabilizer_eq_top`: a transitive subgroup supplements every point stabilizer.

## References

* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, §4.3.
-/

public section

open MulAction

namespace Subgroup

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- A subgroup `T` acting transitively supplements every point stabilizer: each `g` is the
product of an element `t` of `T` with `t • a = g • a` and the element `t⁻¹ * g`, which fixes
`a`. -/
theorem sup_stabilizer_eq_top (T : Subgroup G) [IsPretransitive T Ω] (a : Ω) :
    T ⊔ stabilizer G a = ⊤ :=
  eq_top_of_stabilizer_le le_sup_right fun g ↦
    let ⟨t, ht⟩ := exists_smul_eq T a (g • a)
    ⟨t, mem_sup_left t.property, ht⟩

end Subgroup
