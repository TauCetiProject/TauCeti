/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# The quotient by a trace submodule as a quotient of additive groups

For submodules `K` and `M` of a module, the quotient `M ⧸ K.submoduleOf M` of modules has the
same underlying set as the quotient of additive groups of `M` by the trace of `K` in `M`.
`Submodule.quotientSubmoduleOfEquivAddSubgroupOf` is this identification, built from the identity
of `M` and the matching of the two quotient relations, so that results about quotients of additive
groups (finiteness, sums over cosets) apply to the module quotient. It sends the class of `a` to
the class of `a` (`Submodule.quotientSubmoduleOfEquivAddSubgroupOf_mk`), and its inverse sends the
class of `a` back to the class of `a` (`Submodule.quotientSubmoduleOfEquivAddSubgroupOf_symm_mk`).
-/

public section

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- The quotient of modules `M ⧸ K.submoduleOf M` is the quotient of additive groups of `M` by
`K.toAddSubgroup.addSubgroupOf M.toAddSubgroup`: both identify `a` and `b` when `b - a ∈ K`. -/
def quotientSubmoduleOfEquivAddSubgroupOf (K M : Submodule R V) :
    M ⧸ K.submoduleOf M ≃ M.toAddSubgroup ⧸ K.toAddSubgroup.addSubgroupOf M.toAddSubgroup :=
  Quotient.congr (Equiv.refl _) fun a b ↦ by
    simp [quotientRel_def, QuotientAddGroup.leftRel_apply, AddSubgroup.mem_addSubgroupOf,
      submoduleOf, neg_add_eq_sub, sub_mem_comm_iff]

@[simp]
theorem quotientSubmoduleOfEquivAddSubgroupOf_mk (K M : Submodule R V) (a : M) :
    quotientSubmoduleOfEquivAddSubgroupOf K M (Submodule.Quotient.mk a) =
      QuotientAddGroup.mk (s := K.toAddSubgroup.addSubgroupOf M.toAddSubgroup) a :=
  (rfl)

@[simp]
theorem quotientSubmoduleOfEquivAddSubgroupOf_symm_mk (K M : Submodule R V) (a : M) :
    (quotientSubmoduleOfEquivAddSubgroupOf K M).symm
        (QuotientAddGroup.mk (s := K.toAddSubgroup.addSubgroupOf M.toAddSubgroup) a) =
      Submodule.Quotient.mk a :=
  (rfl)

end Submodule
