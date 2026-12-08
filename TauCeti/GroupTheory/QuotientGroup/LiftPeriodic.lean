/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Functions on a coset space induced by periodic functions

A function `g` on a group `G` that is invariant under right multiplication by a subgroup `s`,
`g (a * v) = g a` for `v ∈ s`, is constant on the left cosets of `s`, so it descends to a function
`QuotientGroup.liftPeriodic s g hg` on `G ⧸ s`. In additive notation this descends an `s`-periodic
function, for example a function on a real vector space that is periodic for a lattice, to the
quotient torus. Mathlib's `QuotientGroup.lift` descends only homomorphisms, and its
`Function.Periodic.lift` only functions periodic for `AddSubgroup.zmultiples c`.

## Main results

* `QuotientGroup.liftPeriodic`, `QuotientAddGroup.liftPeriodic`: the induced function.
* `QuotientGroup.liftPeriodic_mk`: its value on the coset of `a` is `g a`.
* `QuotientGroup.eq_liftPeriodic_iff`: it is the only function on `G ⧸ s` whose composite with
  the quotient map is `g`.
* `QuotientGroup.apply_out_mk`: `g` takes the same value at `a` and at the chosen representative
  `Quotient.out` of the coset of `a`.
* `QuotientGroup.mul_mk_eq_mk_out_mul`: in a quotient group, `q * a` is the class of
  `Quotient.out q * a`.
-/

public section

namespace QuotientGroup

variable {G α : Type*} [Group G] (s : Subgroup G)

/-- The function on `G ⧸ s` induced by a function `g` on `G` that is invariant under right
multiplication by `s`. -/
@[to_additive /-- The function on `G ⧸ s` induced by an `s`-periodic function `g` on `G`. -/]
def liftPeriodic (g : G → α) (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) : G ⧸ s → α :=
  fun x ↦ Quotient.liftOn' x g fun a b h ↦ by
    rw [← mul_inv_cancel_left a b]
    exact (hg a _ (leftRel_apply.1 h)).symm

/-- The function induced by `g` takes the value `g a` on the coset of `a`. -/
@[to_additive (attr := simp) /-- The function induced by an `s`-periodic `g` takes the value `g a`
on the coset of `a`. -/]
theorem liftPeriodic_mk (g : G → α) (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) (a : G) :
    liftPeriodic s g hg a = g a := by
  unfold liftPeriodic
  rfl

/-- The function induced by `g`, composed with the quotient map, is `g`. -/
@[to_additive /-- The function induced by an `s`-periodic `g`, composed with the quotient map,
is `g`. -/]
theorem liftPeriodic_comp_mk (g : G → α) (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) :
    liftPeriodic s g hg ∘ ((↑) : G → G ⧸ s) = g :=
  funext (liftPeriodic_mk s g hg)

/-- A function on `G ⧸ s` is the function induced by `g` exactly when its composite with the
quotient map is `g`. -/
@[to_additive /-- A function on `G ⧸ s` is the function induced by an `s`-periodic `g` exactly when
its composite with the quotient map is `g`. -/]
theorem eq_liftPeriodic_iff {g : G → α} (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) {F : G ⧸ s → α} :
    F = liftPeriodic s g hg ↔ F ∘ ((↑) : G → G ⧸ s) = g := by
  refine ⟨fun h ↦ h ▸ liftPeriodic_comp_mk s g hg, fun h ↦ funext fun x ↦ ?_⟩
  induction x using QuotientGroup.induction_on with
  | H a => rw [liftPeriodic_mk, ← h, Function.comp_apply]

/-! ### Values at representatives -/

variable {s} in
/-- A function invariant under right multiplication by `s` takes the same value at `a` and at the
chosen representative of the coset of `a`. -/
@[to_additive /-- An `s`-periodic function takes the same value at `a` and at the chosen
representative of the coset of `a`. -/]
theorem apply_out_mk {g : G → α} (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) (a : G) :
    g (Quotient.out (a : G ⧸ s)) = g a := by
  obtain ⟨⟨v, hv⟩, h⟩ := mk_out_eq_mul s a
  rw [h, hg a v hv]

/-- In a quotient group, `q * a` is the class of `q.out * a`, `q.out` the chosen representative
of `q`. -/
@[to_additive /-- In a quotient group, `q + a` is the class of `q.out + a`, `q.out` the chosen
representative of `q`. -/]
theorem mul_mk_eq_mk_out_mul [s.Normal] (q : G ⧸ s) (a : G) :
    q * (a : G ⧸ s) = ((Quotient.out q * a : G) : G ⧸ s) := by
  rw [mk_mul, out_eq']

end QuotientGroup
