/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
import TauCeti.GroupTheory.GroupAction.Closure.MulEquiv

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

* `Equiv.mulEquivStabilizerOfClosure`: the isomorphism of `G` with the stabilizer.
* `Equiv.mulEquivStabilizerOfClosure_smul`: it is compatible with the actions.
-/

public section

open MulAction SubMulAction

namespace Equiv

variable {G H α β : Type*} [Group G] [MulAction G α] [FaithfulSMul G α] [Group H] [MulAction H β]
  {x : β} [Finite (stabilizer H x)] (e : α ≃ ofStabilizer H x) {S : Set G}

private theorem exists_mulEquiv_stabilizer (hS : Subgroup.closure S = ⊤)
    (h : ∀ g ∈ S, ∃ k : H, ∀ i, k • (e i : β) = e (g • i))
    (hcard : Nat.card (stabilizer H x) ≤ Nat.card G) :
    ∃ φ : G ≃* stabilizer H x, ∀ g i, φ g • e i = e (g • i) := by
  refine exists_mulEquiv_smul_eq_of_closure e hS (fun g hg ↦ ?_) hcard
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
isomorphic to the stabilizer of `x`. By `Equiv.mulEquivStabilizerOfClosure_smul` the isomorphism
is compatible with the actions. -/
noncomputable def mulEquivStabilizerOfClosure (hS : Subgroup.closure S = ⊤)
    (h : ∀ g ∈ S, ∃ k : H, ∀ i, k • (e i : β) = e (g • i))
    (hcard : Nat.card (stabilizer H x) ≤ Nat.card G) : G ≃* stabilizer H x :=
  (exists_mulEquiv_stabilizer e hS h hcard).choose

/-- The bijection `e` is equivariant for the isomorphism
`Equiv.mulEquivStabilizerOfClosure`. -/
@[simp]
theorem mulEquivStabilizerOfClosure_smul (hS : Subgroup.closure S = ⊤)
    (h : ∀ g ∈ S, ∃ k : H, ∀ i, k • (e i : β) = e (g • i))
    (hcard : Nat.card (stabilizer H x) ≤ Nat.card G) (g : G) (i : α) :
    mulEquivStabilizerOfClosure e hS h hcard g • e i = e (g • i) :=
  (exists_mulEquiv_stabilizer e hS h hcard).choose_spec g i

end Equiv
