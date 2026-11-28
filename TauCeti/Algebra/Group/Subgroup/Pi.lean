/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Product equivalences and orders for `Subgroup.pi`

For a family of subgroups `H : ∀ i, Subgroup (G i)`, Mathlib defines `Subgroup.pi Set.univ H` as
the subgroup of `∀ i, G i` whose `i`-th coordinate lies in `H i`, and `Equiv.Set.univPi` identifies
its underlying set with `∀ i, H i`. This file upgrades that equivalence to the group isomorphism
`Subgroup.piEquiv` (and additive group isomorphism `AddSubgroup.piEquiv`), the dependent-product
analogue of `Subgroup.prodEquiv`, and deduces over a finite index type that `Subgroup.pi Set.univ H`
has order `∏ i, #(H i)` (`Subgroup.card_pi`; compare Mathlib's `Subgroup.index_pi` for the index of
a family of subgroups of a single group).

## Main definitions and results

* `Subgroup.piEquiv`, `AddSubgroup.piEquiv`: `Subgroup.pi Set.univ H ≃* ∀ i, H i` and
  `AddSubgroup.pi Set.univ H ≃+ ∀ i, H i`.
* `Subgroup.coe_piEquiv_apply`, `Subgroup.coe_piEquiv_symm_apply` (and additive forms):
  characteristic `simp` lemmas for evaluating `piEquiv` and its inverse.
* `Subgroup.card_pi`, `AddSubgroup.card_pi`:
  `Nat.card (Subgroup.pi Set.univ H) = ∏ i, Nat.card (H i)`.
* `Subgroup.sup_pi_eq_pi`, `AddSubgroup.sup_pi_eq_pi`: the join of two product subgroups with
  coordinatewise comparable factors is the product of their coordinatewise joins.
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

section Sup

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- **Coordinatewise join of product subgroups:** if at each coordinate one of `H i`, `K i`
contains the other, then `Subgroup.pi Set.univ H ⊔ Subgroup.pi Set.univ K` is the product of the
coordinatewise joins `H i ⊔ K i`. -/
@[to_additive
/-- **Coordinatewise join of additive product subgroups:** if at each coordinate one of `H i`,
`K i` contains the other, then `AddSubgroup.pi Set.univ H ⊔ AddSubgroup.pi Set.univ K` is the
product of the coordinatewise joins `H i ⊔ K i`. -/]
theorem sup_pi_eq_pi (H K : ∀ i, Subgroup (G i)) (hHK : ∀ i, H i ≤ K i ∨ K i ≤ H i) :
    Subgroup.pi Set.univ H ⊔ Subgroup.pi Set.univ K = Subgroup.pi Set.univ fun i ↦ H i ⊔ K i := by
  classical
  refine le_antisymm (sup_le (fun _ ha i hi ↦ Subgroup.mem_sup_left (ha i hi))
      (fun _ ha i hi ↦ Subgroup.mem_sup_right (ha i hi))) fun a ha ↦ ?_
  let x : ∀ i, G i := fun i ↦ if H i ≤ K i then 1 else a i
  let y : ∀ i, G i := fun i ↦ if H i ≤ K i then a i else 1
  have hx : x ∈ Subgroup.pi Set.univ H := fun i hi ↦ by
    dsimp only [x]
    split_ifs with hle
    · exact (H i).one_mem
    · exact (sup_eq_left.mpr ((hHK i).resolve_left hle)) ▸ (ha i hi)
  have hy : y ∈ Subgroup.pi Set.univ K := fun i hi ↦ by
    dsimp only [y]
    split_ifs with hle
    · exact (sup_eq_right.mpr hle) ▸ (ha i hi)
    · exact (K i).one_mem
  have hmul : x * y = a := funext fun i ↦ by
    dsimp only [Pi.mul_apply, x, y]
    split_ifs <;> simp
  rw [← hmul]
  exact Subgroup.mul_mem_sup hx hy

end Sup

end Subgroup
