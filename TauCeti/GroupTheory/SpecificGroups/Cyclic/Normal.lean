/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Cyclic normal subgroups

Conjugation acts on a cyclic normal subgroup `C` of a group `G` by power maps. Two consequences
are recorded here, for an arbitrary group `G`:

* `Subgroup.normal_of_le_of_isCyclic`: every subgroup of `C` is normal in `G`;
* `Subgroup.commutator_le_centralizer_of_isCyclic`: the commutator subgroup of `G` centralizes
  `C`, because the automorphism group of a cyclic group is commutative.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- Every subgroup of a cyclic normal subgroup is normal in the ambient group. -/
theorem normal_of_le_of_isCyclic {L C : Subgroup G} [hC : C.Normal] [IsCyclic C] (hLC : L ≤ C) :
    L.Normal := by
  obtain ⟨c, rfl⟩ := C.isCyclic_iff_exists_zpowers_eq.mp ‹IsCyclic C›
  refine ⟨fun x hx g ↦ ?_⟩
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (hLC hx)
  obtain ⟨m, hm⟩ := mem_zpowers_iff.mp (hC.conj_mem c (mem_zpowers c) g)
  rw [← conj_zpow, ← hm, ← zpow_mul, mul_comm, zpow_mul]
  exact zpow_mem hx m

/-- The commutator subgroup centralizes every cyclic normal subgroup. -/
theorem commutator_le_centralizer_of_isCyclic (C : Subgroup G) [C.Normal] [IsCyclic C] :
    _root_.commutator G ≤ centralizer (C : Set G) := by
  let f : G →* (ZMod (Nat.card C))ˣ :=
    (IsCyclic.mulAutMulEquiv C).toMonoidHom.comp MulAut.conjNormal
  intro g hg
  have hf : MulAut.conjNormal (H := C) g = 1 :=
    (IsCyclic.mulAutMulEquiv C).map_eq_one_iff.mp (Group.Abelianization.commutator_le_ker f hg)
  refine mem_centralizer_iff.mpr fun c hc ↦ ?_
  have h := congr(((($hf) ⟨c, hc⟩ : C) : G))
  rw [MulAut.conjNormal_apply, MulAut.one_apply] at h
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

end Subgroup
