/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Subgroups of a product of groups

For a family of subgroups `H : ∀ i, Subgroup (G i)`, Mathlib defines `Subgroup.pi Set.univ H` as
the subgroup of `∀ i, G i` whose `i`-th coordinate lies in `H i`, and `Equiv.Set.univPi` identifies
its underlying set with `∀ i, H i`. This file upgrades that equivalence to the group isomorphism
`Subgroup.piEquiv` (and additive group isomorphism `AddSubgroup.piEquiv`), the dependent-product
analogue of `Subgroup.prodEquiv`, and deduces over a finite index type that `Subgroup.pi Set.univ H`
has order `∏ i, #(H i)` (`Subgroup.card_pi`; compare Mathlib's `Subgroup.index_pi` for the index of
a family of subgroups of a single group).

Commuting an element of a normal subgroup with a tuple supported at one coordinate produces
an element of the subgroup supported at that coordinate.

## Main definitions and results

* `Subgroup.Normal.commutator_map_eval_le_comap_mulSingle` lifts commutators of a projection
  to elements of the normal subgroup supported at that coordinate.

* `Subgroup.piEquiv`, `AddSubgroup.piEquiv`: `Subgroup.pi Set.univ H ≃* ∀ i, H i` and
  `AddSubgroup.pi Set.univ H ≃+ ∀ i, H i`.
* `Subgroup.coe_piEquiv_apply`, `Subgroup.coe_piEquiv_symm_apply` (and additive forms):
  characteristic `simp` lemmas for evaluating `piEquiv` and its inverse.
* `Subgroup.card_pi`, `AddSubgroup.card_pi`:
  `Nat.card (Subgroup.pi Set.univ H) = ∏ i, Nat.card (H i)`.
* `Set.subgroup_pi_univ_eq_pi`, `Set.addSubgroup_pi_univ_eq_pi`: if `H i = ⊤` for all `i ∉ I`,
  then `Subgroup.pi Set.univ H = Subgroup.pi I H`.
-/

public section

namespace Subgroup

section PiEquiv

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- The product subgroup `Subgroup.pi Set.univ H` is isomorphic to the dependent product
`∀ i, H i`, the `Pi` analogue of `Subgroup.prodEquiv`. -/
@[to_additive
/-- The product additive subgroup `AddSubgroup.pi Set.univ H` is isomorphic to the dependent
product `∀ i, H i`, the `Pi` analogue of `AddSubgroup.prodEquiv`. -/]
def piEquiv (H : ∀ i, Subgroup (G i)) : Subgroup.pi Set.univ H ≃* ∀ i, H i :=
  { Equiv.Set.univPi fun i ↦ (H i : Set (G i)) with
    map_mul' := fun _ _ ↦ rfl }

/-- The `i`-th coordinate of `Subgroup.piEquiv H x` coerces to `(x : ∀ i, G i) i`. -/
@[to_additive (attr := simp)
/-- The `i`-th coordinate of `AddSubgroup.piEquiv H x` coerces to `(x : ∀ i, G i) i`. -/]
theorem coe_piEquiv_apply (H : ∀ i, Subgroup (G i)) (x : Subgroup.pi Set.univ H) (i : ι) :
    (piEquiv H x i : G i) = (x : ∀ i, G i) i :=
  (rfl)

/-- `(Subgroup.piEquiv H).symm x` coerces to the function `fun i ↦ (x i : G i)`. -/
@[to_additive (attr := simp)
/-- `(AddSubgroup.piEquiv H).symm x` coerces to the function `fun i ↦ (x i : G i)`. -/]
theorem coe_piEquiv_symm_apply (H : ∀ i, Subgroup (G i)) (x : ∀ i, H i) :
    ((piEquiv H).symm x : ∀ i, G i) = fun i ↦ (x i : G i) :=
  (rfl)

end PiEquiv

section Card

variable {η : Type*} {f : η → Type*} [∀ i, Group (f i)]

/-- The product of a finite family of subgroups has the product of their orders. -/
@[to_additive /-- The product of a finite family of additive subgroups has the product of their
orders. -/]
theorem card_pi [Fintype η] (H : ∀ i, Subgroup (f i)) :
    Nat.card (Subgroup.pi Set.univ H) = ∏ i, Nat.card (H i) := by
  rw [← Nat.card_pi]
  exact Nat.card_congr (piEquiv H).toEquiv

end Card

end Subgroup

namespace Set

/-- If `H i = ⊤` for all `i ∉ I`, then `Subgroup.pi Set.univ H = Subgroup.pi I H`. -/
@[to_additive
/-- If `H i = ⊤` for all `i ∉ I`, then `AddSubgroup.pi Set.univ H = AddSubgroup.pi I H`. -/]
theorem subgroup_pi_univ_eq_pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (I : Set ι) (H : ∀ i, Subgroup (G i)) (hH : ∀ i ∉ I, H i = ⊤) :
    Subgroup.pi Set.univ H = Subgroup.pi I H := by
  ext x
  simp only [Subgroup.mem_pi, Set.mem_univ, forall_const]
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i ∈ I
  · exact h i hi
  · rw [hH i hi]
    exact Subgroup.mem_top _

end Set

namespace Subgroup.Normal

open scoped commutatorElement

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- In a normal subgroup of a product, commutators of a coordinate projection with the entire
factor lift to elements supported just on that coordinate. -/
theorem commutator_map_eval_le_comap_mulSingle [DecidableEq ι]
    (H : Subgroup (∀ i, G i)) [H.Normal] (i : ι) :
    ⁅H.map (Pi.evalMonoidHom G i), (⊤ : Subgroup (G i))⁆ ≤ H.comap (MonoidHom.mulSingle G i) := by
  apply commutator_le.mpr
  rintro _ ⟨g, hg, rfl⟩ x _
  have hmem := commutator_le_left H ⊤ (commutator_mem_commutator hg
    (show Pi.mulSingle i x ∈ (⊤ : Subgroup (∀ j, G j)) from Subgroup.mem_top _))
  rw [Subgroup.mem_comap, MonoidHom.mulSingle_apply, Pi.evalMonoidHom_apply]
  convert hmem using 1
  ext j
  by_cases hj : j = i
  · subst j
    simp [commutatorElement_def]
  · simp [commutatorElement_def, Pi.mulSingle_eq_of_ne hj]

end Subgroup.Normal
