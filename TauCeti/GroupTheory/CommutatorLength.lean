/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Uniform commutator length

The commutator length is the least number of commutators sufficient to express every element
of the commutator subgroup. The defining `sInf` is zero when no uniform bound exists.
Finiteness of the commutator subgroup suffices for attainment; the ambient group may be infinite.
Consequently the zero and one characterizations below apply to every finite group.

This advances FiniteGroupInvariants §4.1, excluding the order-96 classification theorem.
-/

public section

open scoped Pointwise commutatorElement

namespace TauCeti

variable (G : Type*) [Group G]

/-- The least uniform bound on the number of commutators, with value zero if no bound exists. -/
noncomputable def commutatorLength : ℕ :=
  sInf {n | (commutator G : Set G) ⊆ commutatorSet G ^ n}

variable {G}

/-- Every element of the commutator subgroup is a finite product of commutators. -/
theorem exists_mem_pow_commutatorSet {x : G} (hx : x ∈ commutator G) :
    ∃ n : ℕ, x ∈ commutatorSet G ^ n := by
  have hinv : (commutatorSet G)⁻¹ ⊆ commutatorSet G := by
    intro y hy
    obtain ⟨a, b, hab⟩ := Set.mem_inv.mp hy
    refine ⟨b, a, ?_⟩
    rw [← commutatorElement_inv, hab, inv_inv]
  have hset : commutatorSet G ∪ (commutatorSet G)⁻¹ = commutatorSet G :=
    Set.union_eq_left.mpr hinv
  rw [commutator_eq_closure] at hx
  change x ∈ (Subgroup.closure (commutatorSet G)).toSubmonoid at hx
  rw [Subgroup.closure_toSubmonoid, hset] at hx
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
  refine ⟨l.length, ?_⟩
  clear hx
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.prod_cons, pow_succ']
    exact Set.mul_mem_mul (hl a List.mem_cons_self)
      (ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))

/-- A finite commutator subgroup admits a uniform bound on products of commutators. -/
theorem exists_commutator_subset_pow [Finite (commutator G)] :
    ∃ n : ℕ, (commutator G : Set G) ⊆ commutatorSet G ^ n := by
  classical
  let := Fintype.ofFinite (commutator G)
  let n (x : commutator G) : ℕ := (exists_mem_pow_commutatorSet x.property).choose
  have hn (x : commutator G) : (x : G) ∈ commutatorSet G ^ n x :=
    (exists_mem_pow_commutatorSet x.property).choose_spec
  refine ⟨Finset.univ.sup n, ?_⟩
  intro x hx
  exact Set.pow_subset_pow_right (one_mem_commutatorSet G)
    (Finset.le_sup (Finset.mem_univ (⟨x, hx⟩ : commutator G))) (hn ⟨x, hx⟩)

/-- A finite commutator subgroup attains its uniform commutator length. -/
theorem commutator_subset_pow_commutatorLength [Finite (commutator G)] :
    (commutator G : Set G) ⊆ commutatorSet G ^ commutatorLength G :=
  Nat.sInf_mem (s := {n : ℕ | (commutator G : Set G) ⊆ commutatorSet G ^ n})
    exists_commutator_subset_pow

/-- When a uniform bound exists, a bound on the length is exactly a product bound. -/
theorem commutatorLength_le_iff
    (hbound : ∃ n : ℕ, (commutator G : Set G) ⊆ commutatorSet G ^ n) {n : ℕ} :
    commutatorLength G ≤ n ↔ (commutator G : Set G) ⊆ commutatorSet G ^ n :=
  ⟨fun h => (Nat.sInf_mem
    (s := {k : ℕ | (commutator G : Set G) ⊆ commutatorSet G ^ k}) hbound).trans
    (Set.pow_subset_pow_right (one_mem_commutatorSet G) h),
    fun h ↦ Nat.sInf_le (s := {k : ℕ | (commutator G : Set G) ⊆ commutatorSet G ^ k}) h⟩

/-- A group with uniformly bounded commutator length has length zero exactly when it is abelian. -/
theorem commutatorLength_eq_zero_iff
    (hbound : ∃ n : ℕ, (commutator G : Set G) ⊆ commutatorSet G ^ n) :
    commutatorLength G = 0 ↔ IsMulCommutative G := by
  constructor
  · intro h
    apply (commutator_eq_bot_iff G).mp
    apply bot_unique
    intro x hx
    change x = 1
    have hx' : x ∈ commutatorSet G ^ commutatorLength G :=
      Nat.sInf_mem (s := {n : ℕ | (commutator G : Set G) ⊆ commutatorSet G ^ n}) hbound hx
    simpa only [h, pow_zero, Set.mem_one] using hx'
  · intro h
    let := h
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    change (commutator G : Set G) ⊆ commutatorSet G ^ 0
    simpa only [commutator_eq_bot, Subgroup.coe_bot, pow_zero, Set.singleton_one] using
      (show ({1} : Set G) ⊆ {1} from fun _ hx => hx)

/-- Length at most one means every element of the commutator subgroup is a commutator. -/
theorem commutatorLength_le_one_iff
    (hbound : ∃ n : ℕ, (commutator G : Set G) ⊆ commutatorSet G ^ n) :
    commutatorLength G ≤ 1 ↔ (commutator G : Set G) ⊆ commutatorSet G := by
  simpa only [pow_one] using (commutatorLength_le_iff hbound (n := 1))

/-- Length one means every derived element is a commutator and the group is nonabelian. -/
theorem commutatorLength_eq_one_iff : commutatorLength G = 1 ↔
      (commutator G : Set G) ⊆ commutatorSet G ∧ ¬ IsMulCommutative G := by
  have hz : 0 ∈ {n : ℕ | (commutator G : Set G) ⊆ commutatorSet G ^ n} ↔
      IsMulCommutative G := by
    change (commutator G : Set G) ⊆ commutatorSet G ^ 0 ↔ IsMulCommutative G
    rw [pow_zero]
    change commutator G ≤ ⊥ ↔ IsMulCommutative G
    rw [le_bot_iff, commutator_eq_bot_iff]
  have h := Nat.sInf_upward_closed_eq_succ_iff
    (s := {n : ℕ | (commutator G : Set G) ⊆ commutatorSet G ^ n})
    (fun a b hab ha ↦ ha.trans (Set.pow_subset_pow_right (one_mem_commutatorSet G) hab)) 0
  change commutatorLength G = 1 ↔ (commutator G : Set G) ⊆ commutatorSet G ^ 1 ∧
    ¬ 0 ∈ {n : ℕ | (commutator G : Set G) ⊆ commutatorSet G ^ n} at h
  simpa only [pow_one, hz] using h

variable {H : Type*} [Group H]

private theorem image_commutatorSet_of_surjective (f : G →* H)
    (hf : Function.Surjective f) : f '' commutatorSet G = commutatorSet H := by
  ext y
  constructor
  · rintro ⟨x, ⟨a, b, rfl⟩, rfl⟩
    exact ⟨f a, f b, (map_commutatorElement f a b).symm⟩
  · rintro ⟨a, b, rfl⟩
    obtain ⟨a, rfl⟩ := hf a
    obtain ⟨b, rfl⟩ := hf b
    exact ⟨⁅a, b⁆, ⟨a, b, rfl⟩, map_commutatorElement f a b⟩

/-- Isomorphic groups have the same uniform commutator length, even without a finite bound. -/
theorem _root_.MulEquiv.commutatorLength_eq (e : G ≃* H) :
    commutatorLength G = commutatorLength H := by
  apply congrArg sInf
  ext n
  change (commutator G : Set G) ⊆ commutatorSet G ^ n ↔
    (commutator H : Set H) ⊆ commutatorSet H ^ n
  have hcomm : e.toMonoidHom '' (commutator G : Set G) = (commutator H : Set H) := by
    simpa only [Subgroup.coe_map] using
      congrArg (fun K : Subgroup H => (K : Set H))
        (map_commutator_of_surjective (f := e.toMonoidHom) e.surjective)
  rw [← hcomm, ← image_commutatorSet_of_surjective e.toMonoidHom e.surjective,
    ← Set.image_pow e.toMonoidHom]
  exact (Set.image_subset_image_iff (f := e.toMonoidHom) e.injective).symm

private theorem commutatorSet_prod :
    commutatorSet (G × H) = commutatorSet G ×ˢ commutatorSet H := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨a, c⟩, ⟨b, d⟩, h⟩
    exact ⟨⟨a, b, congrArg Prod.fst h⟩, ⟨c, d, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨a, b, rfl⟩, ⟨c, d, rfl⟩⟩
    exact ⟨(a, c), (b, d), rfl⟩

/-- For groups with uniform commutator bounds, the length of a product is the maximum of the
lengths. Finiteness of the commutator subgroups supplies the two bounds. -/
theorem commutatorLength_prod
    (hG : ∃ n : ℕ, (commutator G : Set G) ⊆ commutatorSet G ^ n)
    (hH : ∃ n : ℕ, (commutator H : Set H) ⊆ commutatorSet H ^ n) :
    commutatorLength (G × H) = max (commutatorLength G) (commutatorLength H) := by
  have hcomm : (commutator (G × H) : Set (G × H)) =
      (commutator G : Set G) ×ˢ (commutator H : Set H) := by
    rw [← Subgroup.coe_prod]
    simp only [commutator_def, ← Subgroup.commutator_prod_prod, Subgroup.top_prod_top]
  have hbound (n : ℕ) :
      (commutator (G × H) : Set (G × H)) ⊆ commutatorSet (G × H) ^ n ↔
        (commutator G : Set G) ⊆ commutatorSet G ^ n ∧
        (commutator H : Set H) ⊆ commutatorSet H ^ n := by
    rw [hcomm, commutatorSet_prod, Set.prod_pow]
    exact Set.prod_subset_prod_iff' ⟨(1, 1), (commutator G).one_mem, (commutator H).one_mem⟩
  have hmax := (hbound (max (commutatorLength G) (commutatorLength H))).mpr
    ⟨(commutatorLength_le_iff hG).mp (Nat.le_max_left _ _),
      (commutatorLength_le_iff hH).mp (Nat.le_max_right _ _)⟩
  apply le_antisymm (Nat.sInf_le hmax)
  have hmin : (commutator (G × H) : Set (G × H)) ⊆
      commutatorSet (G × H) ^ commutatorLength (G × H) :=
    Nat.sInf_mem (s := {n : ℕ | (commutator (G × H) : Set (G × H)) ⊆
      commutatorSet (G × H) ^ n}) ⟨_, hmax⟩
  exact max_le (Nat.sInf_le ((hbound _).mp hmin).1)
    (Nat.sInf_le ((hbound _).mp hmin).2)

end TauCeti
