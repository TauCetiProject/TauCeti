/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.Coset.Basic
import TauCeti.Logic.Function.Extend

/-!
# Coset spaces of product subgroups

For a family of subgroups `H : ∀ i, Subgroup (G i)` of a dependent family of groups `G : ι → Type*`
and a set of coordinates `I : Set ι`, the coset space `(∀ i, G i) ⧸ Subgroup.pi I H` is equivalent
via coordinate restriction to the product of local coset spaces `∀ i : I, G i.val ⧸ H i.val`
(`Set.quotientPiEquiv`, with additive counterpart `Set.quotientAddPiEquiv`).

For the reduction `Subgroup.pi Set.univ H = Subgroup.pi I H` when `H i = ⊤` outside `I`, see
`TauCeti/Algebra/Group/Subgroup/Pi.lean`. For index formulas derived from this coset equivalence,
see `TauCeti/GroupTheory/Index/Pi.lean`.

## Main definitions

* `Set.quotientPiEquiv`, `Set.quotientAddPiEquiv`: coordinate-restriction equivalence
  `((∀ i, G i) ⧸ Subgroup.pi I H) ≃ ∀ i : I, G i.val ⧸ H i.val` for any `I : Set ι`.

## Main results

* `Set.quotientPiEquiv_mk`, `Set.quotientAddPiEquiv_mk`: evaluating the coset equivalence on a
  representative `g` gives `fun i ↦ (g i.val : G i.val ⧸ H i.val)`.
-/

public section

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

namespace Set

/-- Coordinate-restriction equivalence between cosets of `Subgroup.pi I H` in `∀ i, G i` and the
product of local coset spaces `∀ i : I, G i.val ⧸ H i.val`. -/
@[to_additive quotientAddPiEquiv
/-- Coordinate-restriction equivalence between cosets of `AddSubgroup.pi I H` in `∀ i, G i` and
the product of local coset spaces `∀ i : I, G i.val ⧸ H i.val`. -/]
noncomputable def quotientPiEquiv (I : Set ι) (H : ∀ i, Subgroup (G i)) :
    ((∀ i, G i) ⧸ Subgroup.pi I H) ≃ ∀ i : I, G i.val ⧸ H i.val :=
  let f : (∀ i, G i) → ∀ i : I, G i.val ⧸ H i.val := fun g i ↦ (g i.val : G i.val ⧸ H i.val)
  (Quotient.congrRight (r := QuotientGroup.leftRel (Subgroup.pi I H)) (r' := Setoid.ker f)
    fun a b ↦ by
      rw [Setoid.ker_def, QuotientGroup.leftRel_apply, funext_iff]
      exact ⟨fun h i ↦ QuotientGroup.eq.mpr (h i.val i.property),
        fun h i hi ↦ QuotientGroup.eq.mp (h ⟨i, hi⟩)⟩).trans
    (Setoid.quotientKerEquivOfSurjective f
      ((Function.Surjective.piMap fun _ : I ↦ QuotientGroup.mk_surjective).comp
        (Subtype.coe_injective.surjective_pi_comp_right (1 : ∀ i, G i)) : Function.Surjective f))

/-- Evaluating `Set.quotientPiEquiv` on the coset of `g` restricts `g` coordinatewise to the
local cosets. -/
@[to_additive (attr := simp) quotientAddPiEquiv_mk
/-- Evaluating `Set.quotientAddPiEquiv` on the coset of `g` restricts `g` coordinatewise to the
local cosets. -/]
theorem quotientPiEquiv_mk (I : Set ι) (H : ∀ i, Subgroup (G i)) (g : ∀ i, G i) (i : I) :
    quotientPiEquiv I H (g : (∀ j, G j) ⧸ Subgroup.pi I H) i = (g i.val : G i.val ⧸ H i.val) := by
  exact rfl

end Set
