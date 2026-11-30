/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
import TauCeti.Algebra.Group.Pi.Lemmas

/-!
# Index and coset spaces of product subgroups

For a family of subgroups `H : ∀ i, Subgroup (G i)` of a dependent family of groups `G : ι → Type*`
and a set of coordinates `I : Set ι`, the coset space `(∀ i, G i) ⧸ Subgroup.pi I H` is equivalent
via coordinate restriction to the product of local coset spaces `∀ i : I, G i.val ⧸ H i.val`
(`TauCeti.quotientPiEquiv`, with additive counterpart `TauCeti.quotientAddPiEquiv`). When
`H i = ⊤` for all `i ∉ I`, `Subgroup.pi Set.univ H = Subgroup.pi I H`
(`TauCeti.subgroup_pi_univ_eq_pi`).

When `I` is finite and each `H i` (`i ∈ I`) has finite index, `Subgroup.pi I H` has finite index
(`Subgroup.instFiniteIndexPi`). More precisely, for any `s : Finset ι`, the index of
`Subgroup.pi s H` is the product `∏ i ∈ s, (H i).index` (with infinite index read as `0`,
`Finset.subgroup_index_pi`), generalizing Mathlib's `Subgroup.index_pi` from constant to dependent
families of groups and to arbitrary finite index subsets.

## Main definitions

* `TauCeti.quotientPiEquiv`, `TauCeti.quotientAddPiEquiv`: coordinate-restriction equivalence
  `((∀ i, G i) ⧸ Subgroup.pi I H) ≃ ∀ i : I, G i.val ⧸ H i.val` for any `I : Set ι`.

## Main results

* `Subgroup.instFiniteIndexPi`, `AddSubgroup.instFiniteIndexPi`: `Subgroup.pi I H` has finite index
  whenever `I` is finite and `H i` has finite index for each `i ∈ I`.
* `TauCeti.subgroup_pi_univ_eq_pi`, `TauCeti.addSubgroup_pi_univ_eq_pi`: if `H i = ⊤` for all
  `i ∉ I`, then `Subgroup.pi Set.univ H = Subgroup.pi I H`.
* `TauCeti.quotientPiEquiv_mk`, `TauCeti.quotientAddPiEquiv_mk`: evaluating the coset equivalence
  on a representative `g` gives `fun i ↦ (g i.val : G i.val ⧸ H i.val)`.
* `Finset.subgroup_index_pi`, `Finset.addSubgroup_index_pi`: for `s : Finset ι`,
  `(Subgroup.pi (s : Set ι) H).index = ∏ i ∈ s, (H i).index`.
* `TauCeti.subgroup_index_pi_univ`, `TauCeti.addSubgroup_index_pi_univ`: for `[Fintype ι]`,
  `(Subgroup.pi Set.univ H).index = ∏ i, (H i).index`.

## Provenance

`TauCeti.subgroup_index_pi_univ` is adapted from `New.Seesaw.index_pi_univ` in
`grh/src/Lib/General/Groups/IndexOfProduct.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Groups/IndexOfProduct.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to a coset equivalence over
an arbitrary coordinate set `I : Set ι` (`TauCeti.quotientPiEquiv`) and to arbitrary `s : Finset ι`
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

end Subgroup

namespace TauCeti

/-- If `H i = ⊤` for all `i ∉ I`, then `Subgroup.pi Set.univ H = Subgroup.pi I H`. -/
@[to_additive
/-- If `H i = ⊤` for all `i ∉ I`, then `AddSubgroup.pi Set.univ H = AddSubgroup.pi I H`. -/]
theorem subgroup_pi_univ_eq_pi (I : Set ι) (H : ∀ i, Subgroup (G i)) (hH : ∀ i ∉ I, H i = ⊤) :
    Subgroup.pi Set.univ H = Subgroup.pi I H := by
  ext x
  simp only [Subgroup.mem_pi, Set.mem_univ, forall_const]
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i ∈ I
  · exact h i hi
  · rw [hH i hi]
    exact Subgroup.mem_top _

/-- Coordinate-restriction equivalence between cosets of `Subgroup.pi I H` in `∀ i, G i` and the
product of local coset spaces `∀ i : I, G i.val ⧸ H i.val`. -/
@[to_additive quotientAddPiEquiv
/-- Coordinate-restriction equivalence between cosets of `AddSubgroup.pi I H` in `∀ i, G i` and
the product of local coset spaces `∀ i : I, G i.val ⧸ H i.val`. -/]
noncomputable def quotientPiEquiv (I : Set ι) (H : ∀ i, Subgroup (G i)) :
    ((∀ i, G i) ⧸ Subgroup.pi I H) ≃ ∀ i : I, G i.val ⧸ H i.val :=
  Equiv.ofBijective
    (Quotient.lift (fun g i ↦ (g i.val : G i.val ⧸ H i.val)) fun a b hab ↦ funext fun i ↦
      QuotientGroup.eq.mpr (by
        have h : a⁻¹ * b ∈ Subgroup.pi I H := QuotientGroup.leftRel_apply.mp hab
        exact h i.val i.property))
    ⟨fun x y hxy ↦ Quotient.inductionOn₂' x y (fun a b h ↦ QuotientGroup.eq.mpr fun i hi ↦
        QuotientGroup.eq.mp (congrFun h ⟨i, hi⟩)) hxy,
      fun q ↦ by
        obtain ⟨g, hg⟩ :=
          MonoidHom.pi_evalMonoidHom_surjective_of_injective (G := G) Subtype.coe_injective
            (fun i : I ↦ Quotient.out (q i))
        refine ⟨(g : (∀ j, G j) ⧸ Subgroup.pi I H), funext fun i ↦ ?_⟩
        have hgi : g i.val = Quotient.out (q i) := by
          simpa only [MonoidHom.pi_apply, Pi.coe_evalMonoidHom] using congrFun hg i
        exact congrArg QuotientGroup.mk hgi |>.trans (Quotient.out_eq (q i))⟩

/-- Evaluating `TauCeti.quotientPiEquiv` on the coset of `g` restricts `g` coordinatewise to the
local cosets. -/
@[to_additive (attr := simp) quotientAddPiEquiv_mk
/-- Evaluating `TauCeti.quotientAddPiEquiv` on the coset of `g` restricts `g` coordinatewise to
the local cosets. -/]
theorem quotientPiEquiv_mk (I : Set ι) (H : ∀ i, Subgroup (G i)) (g : ∀ i, G i) (i : I) :
    quotientPiEquiv I H (g : (∀ j, G j) ⧸ Subgroup.pi I H) i = (g i.val : G i.val ⧸ H i.val) := by
  rfl

end TauCeti

/-- The index of a product subgroup `Subgroup.pi (s : Set ι) H` constrained on a finite set `s` of
coordinates is the product `∏ i ∈ s, (H i).index` (with infinite index read as `0`). -/
@[to_additive (attr := simp)
/-- The index of an additive product subgroup `AddSubgroup.pi (s : Set ι) H` constrained on a
finite set `s` of coordinates is the product `∏ i ∈ s, (H i).index` (with infinite index read as
`0`). -/]
theorem Finset.subgroup_index_pi (s : Finset ι) (H : ∀ i, Subgroup (G i)) :
    (Subgroup.pi (s : Set ι) H).index = ∏ i ∈ s, (H i).index := by
  rw [Subgroup.index_eq_card, Nat.card_congr (TauCeti.quotientPiEquiv (s : Set ι) H), Nat.card_pi]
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

end TauCeti
