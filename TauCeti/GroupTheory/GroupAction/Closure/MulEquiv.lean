/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Action.End

/-!
# Recognizing a group from the action of its generators

Let `G` act faithfully on `α`, let a finite group `K` act on `β`, and let `e : α ≃ β` be a
bijection. Suppose that every element of a generating set of `G` acts on `α` as some element of `K`
acts on `β`. Then the image of `G` in the permutations of `α` is contained in the image of `K`. If
`K` has at most as many elements as `G`, the two images agree and `K` acts faithfully, so `G` and
`K` are isomorphic, compatibly with their actions.

## Main declarations

* `Equiv.exists_mulEquiv_smul_eq_of_closure`: the isomorphism of `G` with `K`.
-/

public section

open MulAction

namespace Equiv

/-- Let `G` act faithfully on `α`, let the finite group `K` act on `β`, and let `e` be a bijection
from `α` to `β`. If every element of a generating set of `G` acts as some element of `K`, and `K`
has at most as many elements as `G`, then `G` and `K` are isomorphic, compatibly with their
actions. -/
theorem exists_mulEquiv_smul_eq_of_closure {G K α β : Type*} [Group G] [MulAction G α]
    [FaithfulSMul G α] [Group K] [MulAction K β] [Finite K]
    (e : α ≃ β) {S : Set G} (hS : Subgroup.closure S = ⊤)
    (h : ∀ g ∈ S, ∃ k : K, ∀ i, k • e i = e (g • i)) (hcard : Nat.card K ≤ Nat.card G) :
    ∃ φ : G ≃* K, ∀ g i, φ g • e i = e (g • i) := by
  let f : K →* Equiv.Perm α := e.symm.permCongrHom.toMonoidHom.comp (toPermHom K β)
  have hf (k : K) (i : α) : e (f k i) = k • e i := by simp [f]
  have hG : Function.Injective (toPermHom G α) := toPerm_injective
  have hle : (toPermHom G α).range ≤ f.range := by
    rw [MonoidHom.range_eq_map, ← hS, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨k, hk⟩ := h g hg
    exact ⟨k, Equiv.ext fun i ↦ e.injective ((hf k i).trans (hk i))⟩
  have hKG : Nat.card K ≤ Nat.card (toPermHom G α).range :=
    hcard.trans_eq (Nat.card_congr (MonoidHom.ofInjective hG).toEquiv)
  have : Finite f.range := .of_surjective _ f.rangeRestrict_surjective
  -- The orders of `K` and its image agree, so `K` acts faithfully.
  have hbij : Function.Bijective f.rangeRestrict :=
    f.rangeRestrict_surjective.bijective_of_nat_card_le (hKG.trans (Subgroup.card_le_of_le hle))
  have heq := Subgroup.eq_of_le_of_card_ge hle ((Nat.card_congr (.ofBijective _ hbij)).ge.trans hKG)
  let φ := (MonoidHom.ofInjective hG).trans
    ((MulEquiv.subgroupCongr heq).trans (MulEquiv.ofBijective _ hbij).symm)
  have hφ (g : G) : f (φ g) = toPermHom G α g := by
    rw [← f.coe_rangeRestrict]
    simp only [φ, MulEquiv.trans_apply, MulEquiv.ofBijective_apply_symm_apply,
      MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply]
  exact ⟨φ, fun g i ↦ by rw [← hf, hφ, toPermHom_apply, toPerm_apply]⟩

end Equiv
