/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Lattice.Nat
public import TauCeti.GroupTheory.Commutator.Basic

import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Uniform commutator length

The commutator length is the least number of commutators sufficient to express every element
of the commutator subgroup. The defining `sInf` is zero when no uniform bound exists.
Finiteness of the commutator subgroup suffices for attainment; the ambient group may be infinite.
Consequently the zero and one characterizations below apply to every finite group.

-/

public section

open scoped Pointwise commutatorElement

namespace TauCeti

variable (G : Type*) [Group G]

/-- The least uniform bound on the number of commutators, with value zero if no bound exists. -/
noncomputable def commutatorLength : ℕ :=
  sInf {n | (commutator G : Set G) ⊆ commutatorSet G ^ n}

/-- The defining infimum of `commutatorLength`, for rewriting without unfolding the body. -/
theorem commutatorLength_def :
    commutatorLength G = sInf {n | (commutator G : Set G) ⊆ commutatorSet G ^ n} := (rfl)

variable {G}

/-- A product bound on the commutator subgroup bounds the length, with no other hypothesis. -/
theorem commutatorLength_le_of_subset_pow {n : ℕ}
    (h : (commutator G : Set G) ⊆ commutatorSet G ^ n) : commutatorLength G ≤ n := by
  rw [commutatorLength_def]
  exact Nat.sInf_le h

/-- Without any uniform bound on products of commutators, the length is zero by convention. -/
theorem commutatorLength_eq_zero_of_not_exists
    (h : ¬ ∃ n : ℕ, (commutator G : Set G) ⊆ commutatorSet G ^ n) : commutatorLength G = 0 := by
  rw [commutatorLength_def, Nat.sInf_eq_zero]
  exact Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ h ⟨n, hn⟩)

/-- When a uniform bound exists, the length itself is a bound. -/
theorem commutator_subset_pow_commutatorLength_of_bound
    (hbound : ∃ n : ℕ, (commutator G : Set G) ⊆ commutatorSet G ^ n) :
    (commutator G : Set G) ⊆ commutatorSet G ^ commutatorLength G := by
  rw [commutatorLength_def]
  exact Nat.sInf_mem (s := {n : ℕ | (commutator G : Set G) ⊆ commutatorSet G ^ n}) hbound

/-- The empty product of commutators covers the commutator subgroup exactly when the group is
abelian. -/
theorem commutator_subset_pow_zero_iff :
    (commutator G : Set G) ⊆ commutatorSet G ^ 0 ↔ IsMulCommutative G := by
  rw [pow_zero, ← Set.singleton_one, ← Subgroup.coe_bot, SetLike.coe_subset_coe, le_bot_iff,
    commutator_eq_bot_iff]

/-- An abelian group has commutator length zero. -/
@[simp]
theorem commutatorLength_eq_zero [IsMulCommutative G] : commutatorLength G = 0 :=
  Nat.eq_zero_of_le_zero
    (commutatorLength_le_of_subset_pow (commutator_subset_pow_zero_iff.mpr inferInstance))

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
  commutator_subset_pow_commutatorLength_of_bound exists_commutator_subset_pow

/-- When a uniform bound exists, a bound on the length is exactly a product bound. -/
theorem commutatorLength_le_iff
    (hbound : ∃ n : ℕ, (commutator G : Set G) ⊆ commutatorSet G ^ n) {n : ℕ} :
    commutatorLength G ≤ n ↔ (commutator G : Set G) ⊆ commutatorSet G ^ n :=
  ⟨fun h ↦ (commutator_subset_pow_commutatorLength_of_bound hbound).trans
    (Set.pow_subset_pow_right (one_mem_commutatorSet G) h), commutatorLength_le_of_subset_pow⟩

/-- A group with uniformly bounded commutator length has length zero exactly when it is abelian. -/
theorem commutatorLength_eq_zero_iff
    (hbound : ∃ n : ℕ, (commutator G : Set G) ⊆ commutatorSet G ^ n) :
    commutatorLength G = 0 ↔ IsMulCommutative G := by
  rw [← Nat.le_zero, commutatorLength_le_iff hbound, commutator_subset_pow_zero_iff]

/-- When a uniform bound exists, length at most one means every element of the commutator
subgroup is a commutator. -/
theorem commutatorLength_le_one_iff
    (hbound : ∃ n : ℕ, (commutator G : Set G) ⊆ commutatorSet G ^ n) :
    commutatorLength G ≤ 1 ↔ (commutator G : Set G) ⊆ commutatorSet G := by
  rw [commutatorLength_le_iff hbound, pow_one]

/-- Length one means every derived element is a commutator and the group is nonabelian. -/
theorem commutatorLength_eq_one_iff : commutatorLength G = 1 ↔
      (commutator G : Set G) ⊆ commutatorSet G ∧ ¬ IsMulCommutative G := by
  have h := Nat.sInf_upward_closed_eq_succ_iff
    (s := {n : ℕ | (commutator G : Set G) ⊆ commutatorSet G ^ n})
    (fun a b hab ha ↦ ha.trans (Set.pow_subset_pow_right (one_mem_commutatorSet G) hab)) 0
  rw [← commutatorLength_def] at h
  simpa only [zero_add, Set.mem_ofPred_eq, pow_one, commutator_subset_pow_zero_iff] using h

variable {H : Type*} [Group H]

/-- Isomorphic groups have the same uniform commutator length, even without a finite bound. -/
theorem _root_.MulEquiv.commutatorLength_eq (e : G ≃* H) :
    commutatorLength G = commutatorLength H := by
  rw [commutatorLength_def, commutatorLength_def]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  have hcomm : e.toMonoidHom '' (commutator G : Set G) = (commutator H : Set H) := by
    simpa only [Subgroup.coe_map] using
      congrArg (fun K : Subgroup H => (K : Set H))
        (map_commutator_of_surjective (f := e.toMonoidHom) e.surjective)
  rw [← hcomm, ← e.toMonoidHom.image_commutatorSet_of_surjective e.surjective,
    ← Set.image_pow e.toMonoidHom]
  exact (Set.image_subset_image_iff (f := e.toMonoidHom) e.injective).symm

/-- For groups with uniform commutator bounds, the length of a product is the maximum of the
lengths. Finiteness of the commutator subgroups supplies the two bounds. -/
theorem commutatorLength_prod
    (hG : ∃ n : ℕ, (commutator G : Set G) ⊆ commutatorSet G ^ n)
    (hH : ∃ n : ℕ, (commutator H : Set H) ⊆ commutatorSet H ^ n) :
    commutatorLength (G × H) = max (commutatorLength G) (commutatorLength H) := by
  have hbound (n : ℕ) :
      (commutator (G × H) : Set (G × H)) ⊆ commutatorSet (G × H) ^ n ↔
        (commutator G : Set G) ⊆ commutatorSet G ^ n ∧
        (commutator H : Set H) ⊆ commutatorSet H ^ n := by
    rw [commutator_prod, Subgroup.coe_prod, commutatorSet_prod, Set.prod_pow]
    exact Set.prod_subset_prod_iff' ⟨(1, 1), (commutator G).one_mem, (commutator H).one_mem⟩
  have hmax := (hbound (max (commutatorLength G) (commutatorLength H))).mpr
    ⟨(commutatorLength_le_iff hG).mp (Nat.le_max_left _ _),
      (commutatorLength_le_iff hH).mp (Nat.le_max_right _ _)⟩
  have hmin := (hbound _).mp (commutator_subset_pow_commutatorLength_of_bound ⟨_, hmax⟩)
  exact le_antisymm (commutatorLength_le_of_subset_pow hmax)
    (max_le (commutatorLength_le_of_subset_pow hmin.1) (commutatorLength_le_of_subset_pow hmin.2))

end TauCeti
