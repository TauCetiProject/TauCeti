/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index

/-!
# Index of product subgroups

For a family of subgroups `H : ∀ i, Subgroup (G i)` of a dependent family of groups `G : ι → Type*`
and a finite set of coordinates `I : Set ι`, the product subgroup `Subgroup.pi I H` (and its
additive counterpart `AddSubgroup.pi I H`) has finite index in `∀ i, G i` whenever `H i` has finite
index for each `i ∈ I`. More precisely, for any `s : Finset ι`, the index of `Subgroup.pi s H` is
the product `∏ i ∈ s, (H i).index` (with infinite index read as `0`), generalizing Mathlib's
`Subgroup.index_pi` from constant to dependent families of groups and to arbitrary finite index
subsets.

## Main results

* `Subgroup.instFiniteIndexPi`, `AddSubgroup.instFiniteIndexPi`: `Subgroup.pi I H` has finite index
  whenever `I` is finite and `H i` has finite index for each `i ∈ I`.
* `Subgroup.index_pi_finset`, `AddSubgroup.index_pi_finset`: for `s : Finset ι`,
  `(Subgroup.pi (s : Set ι) H).index = ∏ i ∈ s, (H i).index`.
* `Subgroup.index_pi_univ`, `AddSubgroup.index_pi_univ`: for `[Fintype ι]`,
  `(Subgroup.pi Set.univ H).index = ∏ i, (H i).index`.

## Provenance

`Subgroup.index_pi_univ` is adapted from `New.Seesaw.index_pi_univ` in
`grh/src/Lib/General/Groups/IndexOfProduct.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Groups/IndexOfProduct.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to arbitrary `s : Finset ι`
(`Subgroup.index_pi_finset`, without `[Fintype ι]`) and paired with `@[to_additive]`.
-/

public section

namespace Subgroup

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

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

/-- The index of a product subgroup `Subgroup.pi (s : Set ι) H` constrained on a finite set `s` of
coordinates is the product `∏ i ∈ s, (H i).index` (with infinite index read as `0`). -/
@[to_additive (attr := simp)
/-- The index of an additive product subgroup `AddSubgroup.pi (s : Set ι) H` constrained on a
finite set `s` of coordinates is the product `∏ i ∈ s, (H i).index` (with infinite index read as
`0`). -/]
theorem index_pi_finset (s : Finset ι) (H : ∀ i, Subgroup (G i)) :
    (Subgroup.pi (s : Set ι) H).index = ∏ i ∈ s, (H i).index := by
  classical
  let φ : (∀ i, G i) →* (∀ i : s, G i.val) :=
    MonoidHom.pi fun i : s ↦ Pi.evalMonoidHom G i.val
  have hφ : Function.Surjective φ := fun f ↦
    ⟨fun i ↦ if hi : i ∈ s then f ⟨i, hi⟩ else 1, funext fun i ↦ dite_eq_left i.property⟩
  have hpi : Subgroup.pi (s : Set ι) H = (Subgroup.pi Set.univ fun i : s ↦ H i.val).comap φ := by
    ext x
    simp [φ, Subgroup.mem_pi]
  rw [hpi, Subgroup.index_comap_of_surjective _ hφ, Subgroup.index_eq_card]
  let e : ((∀ i : s, G i.val) ⧸ Subgroup.pi Set.univ fun i : s ↦ H i.val) ≃
      ∀ i : s, G i.val ⧸ H i.val :=
    (Quotient.congrRight fun _ _ ↦ by rw [QuotientGroup.leftRel_pi]).trans
      (Setoid.piQuotientEquiv _).symm
  rw [Nat.card_congr e, Nat.card_pi, Finset.prod_coe_sort s fun i ↦ Nat.card (G i ⧸ H i)]
  simp only [Subgroup.index_eq_card]

/-- In a finite product of groups `G i`, the index of `Subgroup.pi Set.univ H` is the product of
the indices `∏ i, (H i).index` (with infinite index read as `0`). -/
@[to_additive (attr := simp)
/-- In a finite product of additive groups `G i`, the index of `AddSubgroup.pi Set.univ H` is the
product of the indices `∏ i, (H i).index` (with infinite index read as `0`). -/]
theorem index_pi_univ [Fintype ι] (H : ∀ i, Subgroup (G i)) :
    (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  simpa only [Finset.coe_univ] using index_pi_finset Finset.univ H

end Subgroup
