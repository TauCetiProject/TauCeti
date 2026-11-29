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
* `Subgroup.eq_sup_of_mulEquiv_pi_antitone`, `AddSubgroup.eq_sup_of_addEquiv_pi_antitone`:
  join law for subgroups identified through a product equivalence with antitone coordinate kernels.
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

/-- If a group isomorphism `e : G' ≃* ∀ i, G i` identifies subgroups `A`, `B`, `C` with products of
coordinatewise antitone subgroups `K i` at parameters `a i`, `b i`, and `min (a i) (b i)`, then
`C = A ⊔ B`. -/
@[to_additive
/-- If an additive group isomorphism `e : G' ≃+ ∀ i, G i` identifies additive subgroups `A`, `B`,
`C` with products of coordinatewise antitone additive subgroups `K i` at parameters `a i`, `b i`,
and `min (a i) (b i)`, then `C = A ⊔ B`. -/]
theorem eq_sup_of_mulEquiv_pi_antitone {G' : Type*} [Group G']
    {α : ι → Type*} [∀ i, LinearOrder (α i)]
    (e : G' ≃* ∀ i, G i) (K : ∀ i, α i → Subgroup (G i)) (hK : ∀ i, Antitone (K i))
    {A B C : Subgroup G'} {a b : ∀ i, α i}
    (hA : ∀ x, x ∈ A ↔ ∀ i, e x i ∈ K i (a i))
    (hB : ∀ x, x ∈ B ↔ ∀ i, e x i ∈ K i (b i))
    (hC : ∀ x, x ∈ C ↔ ∀ i, e x i ∈ K i (min (a i) (b i))) :
    C = A ⊔ B := by
  have hmap (S : Subgroup G') (c : ∀ i, α i) (hS : ∀ x, x ∈ S ↔ ∀ i, e x i ∈ K i (c i)) :
      S = (Subgroup.pi Set.univ fun i ↦ K i (c i)).map e.symm.toMonoidHom := by
    refine Eq.trans ?_
      (Subgroup.comap_equiv_eq_map_symm e (Subgroup.pi Set.univ fun i ↦ K i (c i)))
    ext x
    simpa [Subgroup.mem_pi] using hS x
  have hcomp : ∀ i, K i (a i) ≤ K i (b i) ∨ K i (b i) ≤ K i (a i) := fun i ↦
    (le_total (a i) (b i)).elim (fun h ↦ Or.inr (hK i h)) (fun h ↦ Or.inl (hK i h))
  have hmin : (fun i ↦ K i (a i) ⊔ K i (b i)) = fun i ↦ K i (min (a i) (b i)) := by
    funext i
    rcases le_total (a i) (b i) with h | h
    · rw [sup_of_le_left (hK i h), min_eq_left h]
    · rw [sup_of_le_right (hK i h), min_eq_right h]
  rw [hmap C _ hC, hmap A _ hA, hmap B _ hB, ← Subgroup.map_sup,
    Subgroup.sup_pi_eq_pi _ _ hcomp, hmin]

end Sup

end Subgroup
