/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.GroupAction.Basic
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# The action of the centralizer of a subgroup

Let a group `G` act on `Ω`, and let `K` be a subgroup of `G` with centralizer `C` in `G`. The
elements of `C` and of `K` act on `Ω` by commuting maps, so a translate `c • a` of a point by
`c ∈ C` has the same stabilizer in `K` as `a`. When `G` acts faithfully and `K` is transitive, it
follows that `C` acts freely: an element of `C` fixing one point fixes every translate of that
point by `K`, which is every point.

## Main results

* `Subgroup.centralizer_smul_comm`: `c • (k • a) = k • (c • a)` for `c` in the centralizer of `K`
  and `k` in `K`.
* `MulAction.stabilizer_centralizer_smul`: the stabilizer in `K` of `c • a` is the stabilizer in
  `K` of `a`.
* `Subgroup.isCancelSMul_centralizer_of_faithfulSMul_of_isPretransitive`: in a group acting
  faithfully, the centralizer of a transitive subgroup acts freely.

## References

* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, §4.2, Theorem 4.2A, p. 109.
-/

public section

namespace Subgroup

open MulAction

variable {G Ω : Type*} [Group G] [MulAction G Ω] (K : Subgroup G)

/-- Elements of a subgroup and its centralizer act by commuting permutations. -/
theorem centralizer_smul_comm (c : centralizer (K : Set G)) (k : K) (a : Ω) :
    c • (k • a) = k • (c • a) := by
  simp only [Subgroup.smul_def, ← mul_smul, mem_centralizer_iff.mp c.property k k.property]

/-- Translating a point by the centralizer preserves its stabilizer in the subgroup. -/
theorem _root_.MulAction.stabilizer_centralizer_smul (c : centralizer (K : Set G)) (a : Ω) :
    stabilizer K (c • a) = stabilizer K a :=
  TauCeti.MulAction.stabilizer_eq_of_injective (c • ·) (MulAction.injective c) fun k ↦
    centralizer_smul_comm K c k a

/-- The centralizer of a transitive subgroup of a faithfully acting group acts freely. -/
theorem isCancelSMul_centralizer_of_faithfulSMul_of_isPretransitive [FaithfulSMul G Ω]
    [IsPretransitive K Ω] : IsCancelSMul (centralizer (K : Set G)) Ω := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun c a ha ↦ eq_of_smul_eq_smul fun (b : Ω) ↦ ?_
  obtain ⟨k, rfl⟩ := exists_smul_eq K a b
  rw [one_smul, centralizer_smul_comm, ha]

end Subgroup
