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
`c ∈ C` has the same stabilizer in `K` as `a`. So do the actions of `K` and of any subgroup of
`C`.

Suppose that `C` acts faithfully, as it does when `G` acts faithfully, and that `K` is transitive.
Then `C` acts freely, because an element of `C` fixing one point fixes every translate of that
point by `K`, which is every point. If moreover `K` is commutative, then `K` is a transitive
subgroup of the freely acting group `C`, so `C = K`.

## Main results

* `Subgroup.smulCommClass_centralizer_right`, `Subgroup.smulCommClass_centralizer_left`: the
  actions of a subgroup and of its centralizer commute.
* `Subgroup.smulCommClass_of_le_centralizer`: the actions of a subgroup and of a subgroup of its
  centralizer commute.
* `Subgroup.isCancelSMul_centralizer_of_faithfulSMul_of_isPretransitive`: the centralizer of a
  transitive subgroup acts freely, if it acts faithfully.
* `Subgroup.centralizer_eq_self_of_isPretransitive_of_isMulCommutative`: a transitive commutative
  subgroup is its own centralizer, if the centralizer acts faithfully.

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

/-- The actions of a subgroup `K` and of a subgroup contained in the centralizer of `K`
commute. -/
theorem smulCommClass_of_le_centralizer {L : Subgroup G} (h : L ≤ centralizer (K : Set G)) :
    SMulCommClass K L Ω where
  smul_comm k l a := by
    simp only [Subgroup.smul_def, ← mul_smul, mem_centralizer_iff.mp (h l.property) k k.property]

/-- The centralizer of a transitive subgroup acts freely, if it acts faithfully. When the whole
group acts faithfully, so does the centralizer. -/
instance isCancelSMul_centralizer_of_faithfulSMul_of_isPretransitive
    [FaithfulSMul (centralizer (K : Set G)) Ω] [IsPretransitive K Ω] :
    IsCancelSMul (centralizer (K : Set G)) Ω :=
  TauCeti.isCancelSMul_of_smulCommClass_of_isPretransitive K

variable (Ω) in
/-- A transitive commutative subgroup `K` of a group acting on `Ω` is its own centralizer, if the
centralizer acts faithfully on `Ω`. When the whole group acts faithfully, so does the
centralizer. -/
theorem centralizer_eq_self_of_isPretransitive_of_isMulCommutative
    [FaithfulSMul (centralizer (K : Set G)) Ω]
    [IsPretransitive K Ω] [IsMulCommutative K] : centralizer (K : Set G) = K :=
  (TauCeti.eq_of_le_of_isPretransitive_of_isCancelSMul_of_faithfulSMul (X := Ω)
    (le_centralizer_iff_isMulCommutative.mpr inferInstance)).symm

end Subgroup
