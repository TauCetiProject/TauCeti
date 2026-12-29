/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Order.Atoms
import TauCeti.GroupTheory.Index.Coatom
import Mathlib.GroupTheory.QuotientGroup.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Cyclic normal subgroups

Conjugation acts on a cyclic normal subgroup `C` of a group `G` by power maps. Three consequences
are recorded here, for an arbitrary group `G`:

* `Subgroup.normal_of_le_of_isCyclic`: every subgroup of `C` is normal in `G`;
* `Subgroup.index_prime_of_isCoatom_of_not_le_of_isCyclic`: a maximal subgroup of `G` that does not
  contain `C` has prime index;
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

/-- A maximal subgroup that does not contain a given cyclic normal subgroup has prime index. -/
theorem index_prime_of_isCoatom_of_not_le_of_isCyclic {M C : Subgroup G} (hM : IsCoatom M)
    [C.Normal] [IsCyclic C] (hCM : ¬ C ≤ M) : M.index.Prime := by
  have hind := relIndex_eq_index_of_isCoatom_of_not_le hM hCM
  -- A subgroup of `C` that strictly contains `C ⊓ M` is all of `C`.
  have hcoatom : IsCoatom (M.subgroupOf C) := by
    refine ⟨fun h ↦ hCM (subgroupOf_eq_top.mp h), fun L hL ↦ ?_⟩
    have hLC : L.map C.subtype ≤ C := map_subtype_le L
    have : (L.map C.subtype).Normal := normal_of_le_of_isCyclic hLC
    have hLM : ¬ L.map C.subtype ≤ M := fun h ↦ hL.not_ge fun x hx ↦
      mem_subgroupOf.mpr (h (mem_map_of_mem _ hx))
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨m, hm, l, hl, hml⟩ := mem_sup_of_normal_right.mp
      ((hM.not_le_iff_codisjoint.mp hLM).eq_top ▸ mem_top (x : G))
    obtain ⟨l', hl', rfl⟩ := mem_map.mp hl
    have hmC : m ∈ C := by
      rw [eq_mul_inv_of_mul_eq hml]
      exact mul_mem x.property (inv_mem l'.property)
    have hx : x = ⟨m, hmC⟩ * l' := Subtype.ext (by rw [← hml, coe_mul, coe_subtype])
    rw [hx]
    exact mul_mem (hL.le (mem_subgroupOf.mpr hm)) hl'
  have : IsCyclic (C ⧸ M.subgroupOf C) :=
    isCyclic_of_surjective _ (QuotientGroup.mk'_surjective (M.subgroupOf C))
  have := Group.isSimpleGroup_of_isCoatom hcoatom
  rw [← hind, relIndex, index_eq_card]
  exact Group.is_simple_iff_prime_card.mp this

/-- The commutator subgroup centralizes every cyclic normal subgroup. -/
theorem commutator_le_centralizer_of_isCyclic (C : Subgroup G) [C.Normal] [IsCyclic C] :
    _root_.commutator G ≤ centralizer (C : Set G) := by
  let f : G →* (ZMod (Nat.card C))ˣ :=
    (IsCyclic.mulAutMulEquiv C).toMonoidHom.comp MulAut.conjNormal
  intro g hg
  have hf : MulAut.conjNormal (H := C) g = 1 := by
    have hfg := MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker f hg)
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff] at hfg
  refine mem_centralizer_iff.mpr fun c hc ↦ ?_
  have h := congr(((($hf) ⟨c, hc⟩ : C) : G))
  rw [MulAut.conjNormal_apply, MulAut.one_apply] at h
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

end Subgroup
