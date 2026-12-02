/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
import TauCeti.GroupTheory.GroupAction.Transitive

/-!
# The action of the centralizer of a subgroup

Let a group `G` act on `Ω`, and let `K` be a subgroup of `G` with centralizer `C` in `G`. The
actions of `K` and of `C` on `Ω` commute, so Mathlib's lemmas on commuting actions apply to them:
for instance `MulAction.stabilizer_smul_eq_right` says that a translate `c • a` of a point by
`c ∈ C` has the same stabilizer in `K` as `a`.

Suppose that `G` acts faithfully and that `K` is transitive. Then `C` acts freely, because an
element of `C` fixing one point fixes every translate of that point by `K`, which is every point.
If moreover `K` is commutative, then `K` is a transitive subgroup of the freely acting group `C`,
so `C = K`.

## Main results

* `Subgroup.smulCommClass_centralizer_right`, `Subgroup.smulCommClass_centralizer_left`: the
  actions of a subgroup and of its centralizer commute.
* `Subgroup.isCancelSMul_centralizer_of_faithfulSMul_of_isPretransitive`: in a group acting
  faithfully, the centralizer of a transitive subgroup acts freely.
* `Subgroup.centralizer_eq_self_of_isPretransitive_of_isMulCommutative`: in a group acting
  faithfully, a transitive commutative subgroup is its own centralizer.

## References

* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, §4.2, Theorem 4.2A, p. 109.
-/

public section

namespace Subgroup

open MulAction

variable {G Ω : Type*} [Group G] [MulAction G Ω] (K : Subgroup G)

/-- The actions of a subgroup and of its centralizer commute. -/
instance smulCommClass_centralizer_right : SMulCommClass K (centralizer (K : Set G)) Ω where
  smul_comm k c a := by
    simp only [Subgroup.smul_def, ← mul_smul, mem_centralizer_iff.mp c.property k k.property]

/-- The actions of the centralizer of a subgroup and of the subgroup commute. -/
instance smulCommClass_centralizer_left : SMulCommClass (centralizer (K : Set G)) K Ω :=
  .symm K (centralizer (K : Set G)) Ω

/-- The centralizer of a transitive subgroup of a faithfully acting group acts freely. -/
instance isCancelSMul_centralizer_of_faithfulSMul_of_isPretransitive [FaithfulSMul G Ω]
    [IsPretransitive K Ω] : IsCancelSMul (centralizer (K : Set G)) Ω :=
  TauCeti.isCancelSMul_of_smulCommClass_of_isPretransitive K

variable (Ω) in
/-- In a group acting faithfully on `Ω`, a transitive commutative subgroup is its own
centralizer. -/
theorem centralizer_eq_self_of_isPretransitive_of_isMulCommutative [FaithfulSMul G Ω]
    [IsPretransitive K Ω] [IsMulCommutative K] : centralizer (K : Set G) = K :=
  (TauCeti.eq_of_le_of_isPretransitive_of_isCancelSMul_of_faithfulSMul (X := Ω)
    (le_centralizer_iff_isMulCommutative.mpr inferInstance)).symm

end Subgroup
