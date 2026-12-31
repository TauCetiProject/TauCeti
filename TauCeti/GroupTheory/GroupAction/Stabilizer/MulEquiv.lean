/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Recognizing a group as a point stabilizer

Let `G` act faithfully on `α` and let `H` act on `β`. The stabilizer of a point `x : β` acts on the
other points, `SubMulAction.ofStabilizer H x`. Suppose that a bijection `e` from `α` to the other
points is given, and that every element of a generating set of `G` acts on `α` as some element of
`H` acts on the other points. If the stabilizer is finite and has at most as many elements as `G`,
then `G` is isomorphic to it, and `e` is equivariant.

So a permutation group given by generators is identified with a point stabilizer in a larger one by
one element of the larger group for each generator, and the two orders.

## Main declarations

* `MulAction.mulEquivStabilizerOfClosure`: the isomorphism of `G` with the stabilizer.
* `MulAction.mulEquivStabilizerOfClosure_smul`: it is compatible with the actions.
-/

public section

open SubMulAction

namespace MulAction

variable {G H α β : Type*} [Group G] [MulAction G α] [FaithfulSMul G α] [Group H] [MulAction H β]

/-- If every element of a generating set of `G` acts as an element of a finite group `K` with at
most as many elements, then `G` and `K` are isomorphic, compatibly with their actions. -/
private theorem exists_mulEquiv_smul_eq {K : Type*} [Group K] [MulAction K β] [Finite K]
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
    (Nat.bijective_iff_surjective_and_card _).mpr ⟨f.rangeRestrict_surjective,
      (hKG.trans (Subgroup.card_le_of_le hle)).antisymm
        (Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective)⟩
  have heq := Subgroup.eq_of_le_of_card_ge hle ((Nat.card_congr (.ofBijective _ hbij)).ge.trans hKG)
  let φ := (MonoidHom.ofInjective hG).trans
    ((MulEquiv.subgroupCongr heq).trans (MulEquiv.ofBijective _ hbij).symm)
  have hφ (g : G) : f (φ g) = toPermHom G α g :=
    congrArg Subtype.val ((MulEquiv.ofBijective _ hbij).apply_symm_apply _)
  exact ⟨φ, fun g i ↦ by rw [← hf, hφ, toPermHom_apply, toPerm_apply]⟩

variable {x : β} [Finite (stabilizer H x)] (e : α ≃ ofStabilizer H x) {S : Set G}

private theorem exists_mulEquiv_stabilizer (hS : Subgroup.closure S = ⊤)
    (h : ∀ g ∈ S, ∃ k : H, ∀ i, k • (e i : β) = e (g • i))
    (hcard : Nat.card (stabilizer H x) ≤ Nat.card G) :
    ∃ φ : G ≃* stabilizer H x, ∀ g i, φ g • e i = e (g • i) := by
  refine exists_mulEquiv_smul_eq e hS (fun g hg ↦ ?_) hcard
  obtain ⟨k, hk⟩ := h g hg
  -- `k` permutes the points other than `x`, so it fixes `x`.
  have hx : k • x = x := by
    by_contra hne
    obtain ⟨i, hi⟩ := e.surjective ⟨k • x, hne⟩
    have := hk (g⁻¹ • i)
    rw [smul_inv_smul, hi] at this
    exact (e (g⁻¹ • i)).property (MulAction.injective k this)
  exact ⟨⟨k, hx⟩, fun i ↦ Subtype.ext (hk i)⟩

/-- Let `G` act faithfully on `α`, and let `e` be a bijection from `α` to the points other than `x`
of an action of `H`. If every element of a generating set of `G` acts as some element of `H` does on
these points, and the stabilizer of `x` is finite with at most as many elements as `G`, then `G` is
isomorphic to the stabilizer of `x`. By `MulAction.mulEquivStabilizerOfClosure_smul` the isomorphism
is compatible with the actions. -/
noncomputable def mulEquivStabilizerOfClosure (hS : Subgroup.closure S = ⊤)
    (h : ∀ g ∈ S, ∃ k : H, ∀ i, k • (e i : β) = e (g • i))
    (hcard : Nat.card (stabilizer H x) ≤ Nat.card G) : G ≃* stabilizer H x :=
  (exists_mulEquiv_stabilizer e hS h hcard).choose

/-- The bijection `e` is equivariant for the isomorphism
`MulAction.mulEquivStabilizerOfClosure`. -/
@[simp]
theorem mulEquivStabilizerOfClosure_smul (hS : Subgroup.closure S = ⊤)
    (h : ∀ g ∈ S, ∃ k : H, ∀ i, k • (e i : β) = e (g • i))
    (hcard : Nat.card (stabilizer H x) ≤ Nat.card G) (g : G) (i : α) :
    mulEquivStabilizerOfClosure e hS h hcard g • e i = e (g • i) :=
  (exists_mulEquiv_stabilizer e hS h hcard).choose_spec g i

end MulAction
