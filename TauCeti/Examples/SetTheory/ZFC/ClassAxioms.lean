/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class.Axioms

/-!
# Examples: the axioms of ZFC in a transitive class

* The class of all sets satisfies ZFC, by the criteria for transitive classes: each asks for a set
  that the universe contains.
* The transitive set `ω` satisfies Pairing, since `m` and `n` belong to `max m n + 1`, but it does
  not contain the pair `{0, 2}`. So Pairing alone does not give the pair itself, and `ω` fails an
  instance of Separation.
-/

public section

universe u

open FirstOrder Language ZFSet

namespace TauCeti.Examples.ClassAxioms

/-- The class of all sets is a model of ZFC. -/
example : (Set.univ : ZFClass.{u}) ⊨ Theory.zfc := by
  have hU := ZFClass.isTransitive_univ.{u}
  refine Theory.zfc_model_iff.2 ⟨hU.realize_choice_iff.2 fun F _ hne hdisj ↦ ?_,
    Theory.zf_model_iff.2 ⟨hU.realize_extensionality, ZFClass.realize_emptySet_iff.2 ⟨∅, trivial⟩,
      ZFClass.realize_pairing_iff.2 fun x _ y _ ↦ ⟨{x, y}, trivial, by simp, by simp⟩,
      hU.realize_union_iff.2 fun x _ ↦ ⟨⋃₀ x, trivial, subset_rfl⟩,
      hU.realize_powerSet_iff.2 fun x _ ↦ ⟨powerset x, trivial, fun y _ hy ↦ mem_powerset.2 hy⟩,
      hU.realize_infinity_iff.2 ⟨omega, trivial, omega_zero, fun _ ↦ omega_succ⟩,
      ZFClass.realize_foundation _,
      fun _ ↦ ZFClass.realize_separation_of_forall_subset_mem fun _ _ _ _ ↦ trivial,
      fun _ ↦ ZFClass.realize_replacement_of_forall_exists_range_subset fun x _ f ↦
        ⟨range fun y : x ↦ (f y : ZFSet.{u}), trivial, fun y ↦ mem_range_self y⟩⟩⟩
  obtain ⟨S, hS⟩ := exists_selector hne hdisj
  exact ⟨S, trivial, hS⟩

/-- The set `ω` satisfies Pairing. -/
theorem realize_pairing_omega : ((omega.{u} : ZFSet.{u}) : Set ZFSet.{u}) ⊨ set.pairing := by
  refine ZFClass.realize_pairing_iff.2 fun x hx y hy ↦ ?_
  obtain ⟨m, rfl⟩ := mem_omega_iff.1 hx
  obtain ⟨n, rfl⟩ := mem_omega_iff.1 hy
  refine ⟨((max m n + 1 : ℕ) : Ordinal.{u}).toZFSet, mem_omega_iff.2 ⟨_, rfl⟩, ?_, ?_⟩ <;>
    exact Ordinal.toZFSet_mem_toZFSet_iff.2 (by exact_mod_cast by omega)

/-- The pair `{0, 2}` of two members of `ω` is not a member of `ω`: it contains `2` but not `1`. -/
theorem pair_zero_two_notMem_omega :
    ({(0 : Ordinal.{u}).toZFSet, (2 : Ordinal.{u}).toZFSet} : ZFSet.{u}) ∉ omega := by
  intro h
  obtain ⟨n, hn⟩ := mem_omega_iff.1 h
  have h2 : (2 : Ordinal.{u}) < n :=
    Ordinal.toZFSet_mem_toZFSet_iff.1 (hn ▸ mem_pair.2 (.inr rfl))
  have h1 : (1 : Ordinal.{u}).toZFSet ∈ (n : Ordinal.{u}).toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.2 (one_lt_two.trans h2)
  rw [hn, mem_pair, Ordinal.toZFSet_injective.eq_iff, Ordinal.toZFSet_injective.eq_iff] at h1
  exact h1.elim one_ne_zero one_lt_two.ne

/-- The set `ω` fails an instance of Separation: otherwise, since it satisfies Pairing, it would
contain the pair `{0, 2}`. -/
example : ¬∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 1)),
    ((omega.{u} : ZFSet.{u}) : Set ZFSet.{u}) ⊨ set.separation φ := fun hsep ↦
  have hω : ZFClass.IsTransitive ((omega.{u} : ZFSet.{u}) : Set ZFSet.{u}) :=
    ZFClass.isTransitive_coe.2 (Ordinal.toZFSet_omega0 ▸ (isOrdinal_toZFSet _).isTransitive)
  pair_zero_two_notMem_omega <| hω.insert_singleton_mem_of_pairing hsep realize_pairing_omega
    (mem_omega_iff.2 ⟨0, by simp⟩) (mem_omega_iff.2 ⟨2, by simp⟩)

end TauCeti.Examples.ClassAxioms
