/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import TauCeti.Algebra.Group.Subgroup.Pi
import TauCeti.GroupTheory.Coset.Pi

/-!
# Index of product subgroups

For a family of subgroups `H : ∀ i, Subgroup (G i)` of a dependent family of groups `G : ι → Type*`
and a finite set of coordinates `I : Set ι`, if each `H i` (`i ∈ I`) has finite index then
`Subgroup.pi I H` has finite index (`Subgroup.instFiniteIndexPi`). More precisely, for any
`s : Finset ι`, the index of `Subgroup.pi s H` is the product `∏ i ∈ s, (H i).index` (with infinite
index read as `0`, `Finset.subgroup_index_pi`), generalizing Mathlib's `Subgroup.index_pi` from
constant to dependent families of groups and to arbitrary finite index subsets.

For the underlying coordinate-restriction coset equivalence `Set.quotientPiEquiv`, see
`TauCeti/GroupTheory/Coset/Pi.lean`. For the reduction
`Subgroup.pi Set.univ H = Subgroup.pi I H` when `H i = ⊤` outside `I`, see
`TauCeti/Algebra/Group/Subgroup/Pi.lean`.

## Main results

* `Subgroup.instFiniteIndexPi`, `AddSubgroup.instFiniteIndexPi`: `Subgroup.pi I H` has finite index
  whenever `I` is finite and `H i` has finite index for each `i ∈ I`.
* `Finset.subgroup_index_pi`, `Finset.addSubgroup_index_pi`: for `s : Finset ι`,
  `(Subgroup.pi (s : Set ι) H).index = ∏ i ∈ s, (H i).index`.
* `TauCeti.subgroup_index_pi_univ`, `TauCeti.addSubgroup_index_pi_univ`: for `[Fintype ι]`,
  `(Subgroup.pi Set.univ H).index = ∏ i, (H i).index`.
* `TauCeti.subgroup_relIndex_pi_univ`, `TauCeti.addSubgroup_relIndex_pi_univ`: relative indices
  of two coordinatewise subgroups also multiply over a finite product.
* `Subgroup.relIndex_prod`, `AddSubgroup.relIndex_prod`: the same for a product of two groups,
  `[K₁ × K₂ : H₁ × H₂] = [K₁ : H₁] [K₂ : H₂]`, and finite relative indices are preserved
  (`Subgroup.instIsFiniteRelIndexProd`).

## Provenance

`TauCeti.subgroup_index_pi_univ` is adapted from `New.Seesaw.index_pi_univ` in
`grh/src/Lib/General/Groups/IndexOfProduct.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Groups/IndexOfProduct.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to arbitrary `s : Finset ι`
(`Finset.subgroup_index_pi`, without `[Fintype ι]`), paired with `@[to_additive]`.
-/

public section

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

namespace Subgroup

/-- A product subgroup constrained on finitely many coordinates by finite-index subgroups has
finite index. -/
@[to_additive
/-- A product additive subgroup constrained on finitely many coordinates by finite-index additive
subgroups has finite index. -/]
instance instFiniteIndexPi (I : Set ι) [Finite I] (H : ∀ i, Subgroup (G i))
    [∀ i : I, (H i.val).FiniteIndex] : (Subgroup.pi I H).FiniteIndex := by
  have hpi : Subgroup.pi I H = ⨅ i : I, (H i.val).comap (Pi.evalMonoidHom G i.val) := by
    ext x
    simp [Subgroup.mem_pi]
  rw [hpi]
  exact finiteIndex_iInf fun i ↦ inferInstance

/-- Relative indices of product subgroups multiply: `[K₁ × K₂ : H₁ × H₂] = [K₁ : H₁] [K₂ : H₂]`,
with infinite index read as `0`. -/
@[to_additive (attr := simp) relIndex_prod
/-- Relative indices of product additive subgroups multiply:
`[K₁ × K₂ : H₁ × H₂] = [K₁ : H₁] [K₂ : H₂]`, with infinite index read as `0`. -/]
theorem relIndex_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂] (H₁ K₁ : Subgroup G₁)
    (H₂ K₂ : Subgroup G₂) :
    (H₁.prod H₂).relIndex (K₁.prod K₂) = H₁.relIndex K₁ * H₂.relIndex K₂ := by
  have h : (H₁.prod H₂).subgroupOf (K₁.prod K₂) =
      ((H₁.subgroupOf K₁).prod (H₂.subgroupOf K₂)).comap (K₁.prodEquiv K₂).toMonoidHom := by
    -- Both sides test the two coordinates of the same element; `prodEquiv` only splits it.
    ext
    exact Iff.rfl
  rw [relIndex, h, index_comap_of_surjective _ (K₁.prodEquiv K₂).surjective, index_prod,
    ← relIndex, ← relIndex]

/-- If `H₁` has finite index in `K₁` and `H₂` in `K₂`, then `H₁ × H₂` has finite index in
`K₁ × K₂`. -/
@[to_additive instIsFiniteRelIndexProd
/-- If `H₁` has finite index in `K₁` and `H₂` in `K₂`, then `H₁ × H₂` has finite index in
`K₁ × K₂`. -/]
instance instIsFiniteRelIndexProd {G₁ G₂ : Type*} [Group G₁] [Group G₂] (H₁ K₁ : Subgroup G₁)
    (H₂ K₂ : Subgroup G₂) [H₁.IsFiniteRelIndex K₁] [H₂.IsFiniteRelIndex K₂] :
    (H₁.prod H₂).IsFiniteRelIndex (K₁.prod K₂) :=
  ⟨relIndex_prod H₁ K₁ H₂ K₂ ▸ mul_ne_zero relIndex_ne_zero relIndex_ne_zero⟩

end Subgroup

/-- The index of a product subgroup `Subgroup.pi (s : Set ι) H` constrained on a finite set `s` of
coordinates is the product `∏ i ∈ s, (H i).index` (with infinite index read as `0`). -/
@[to_additive (attr := simp)
/-- The index of an additive product subgroup `AddSubgroup.pi (s : Set ι) H` constrained on a
finite set `s` of coordinates is the product `∏ i ∈ s, (H i).index` (with infinite index read as
`0`). -/]
theorem Finset.subgroup_index_pi (s : Finset ι) (H : ∀ i, Subgroup (G i)) :
    (Subgroup.pi (s : Set ι) H).index = ∏ i ∈ s, (H i).index := by
  rw [Subgroup.index_eq_card, Nat.card_congr (Set.quotientPiEquiv (s : Set ι) H), Nat.card_pi]
  simp only [Subgroup.index_eq_card]
  exact Finset.prod_coe_sort s fun i ↦ Nat.card (G i ⧸ H i)

namespace TauCeti

/-- In a finite product of groups `G i`, the index of `Subgroup.pi Set.univ H` is the product of
the indices `∏ i, (H i).index` (with infinite index read as `0`). -/
@[to_additive (attr := simp)
/-- In a finite product of additive groups `G i`, the index of `AddSubgroup.pi Set.univ H` is the
product of the indices `∏ i, (H i).index` (with infinite index read as `0`). -/]
theorem subgroup_index_pi_univ [Fintype ι] (H : ∀ i, Subgroup (G i)) :
    (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  simpa only [Finset.coe_univ] using Finset.subgroup_index_pi Finset.univ H

/-- Relative indices of coordinatewise subgroups multiply over a finite product. -/
@[to_additive (attr := simp)
/-- Relative indices of coordinatewise additive subgroups multiply over a finite
product. -/]
theorem subgroup_relIndex_pi_univ [Fintype ι] (H K : ∀ i, Subgroup (G i)) :
    (Subgroup.pi Set.univ H).relIndex (Subgroup.pi Set.univ K) = ∏ i, (H i).relIndex (K i) := by
  rw [Subgroup.relIndex, subgroup_pi_subgroupOf_pi,
    Subgroup.index_comap_of_surjective _ (Subgroup.piEquiv K).surjective, subgroup_index_pi_univ]
  simp only [Subgroup.relIndex]

end TauCeti
