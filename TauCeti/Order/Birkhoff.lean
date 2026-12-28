/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Birkhoff
public import TauCeti.Order.UpperLower.Finite
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Set.OrderIso
import TauCeti.Order.Sublattice

/-!
# Birkhoff representation of finitary distributive lattices

Mathlib represents a finite distributive lattice as the lattice of lower sets of its
sup-irreducible elements (`OrderIso.lowerSetSupIrred`), and a finite partial order as the
sup-irreducible elements of its lattice of lower sets (`OrderIso.supIrredLowerSet`). This file
replaces finiteness by finiteness of every principal ideal `Set.Iic a`, and lower sets by finite
lower sets (`TauCeti.finiteLowerSets`):

* a partial order `α` with finite principal ideals is isomorphic to the sup-irreducible elements of
  `finiteLowerSets α`;
* a distributive lattice `L` with a least element and finite principal ideals is isomorphic to the
  finite lower sets of its sup-irreducible elements, which again have finite principal ideals.

Conversely, the existence of either isomorphism forces the corresponding finiteness hypothesis
(`TauCeti.nonempty_orderIsoSupIrredFiniteLowerSets_iff` and
`TauCeti.nonempty_orderIsoFiniteLowerSetsSupIrred_iff`), even without prescribing the map.
For example, `WithTop ℕ` is a distributive lattice with a least element,
but its principal ideal of `⊤` is infinite, and both statements fail for it.

## Main definitions

* `TauCeti.orderIsoSupIrredFiniteLowerSets`: the isomorphism of `α` with the sup-irreducible
  elements of `finiteLowerSets α`, sending `a` to `LowerSet.Iic a`.
* `TauCeti.orderIsoFiniteLowerSetsSupIrred`: the isomorphism of `L` with the finite lower sets of
  its sup-irreducible elements, sending `x` to the set of the sup-irreducible elements below `x`.

## Main results

* `LowerSet.supIrred_iff_of_coe_finite`, `TauCeti.finiteLowerSets.supIrred_iff`: a finite lower set
  is sup-irreducible, among all lower sets or among the finite ones, exactly when it is principal.
* `TauCeti.finite_Iic_supIrred`: the sup-irreducible elements of `L` have finite principal ideals if
  the elements of `L` do.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.4, Proposition 3.4.3.
* `TauCeti.orderIsoFiniteLowerSetsSupIrred` is adapted from
  `finiteLowerSets_finitary_representation` in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/Poset/Lattice/Distributive.lean`, by Colin Defant (Apache-2.0), and
  from Mathlib's `OrderIso.lowerSetSupIrred`.
* `LowerSet.supIrred_iff_of_coe_finite` and `TauCeti.orderIsoSupIrredFiniteLowerSets` follow
  Mathlib's `LowerSet.supIrred_iff_of_finite` and `OrderIso.supIrredLowerSet`, by Yaël Dillies,
  Filippo A. E. Nuccio and Sam van Gool.
-/

public section

/-- A finite lower set is sup-irreducible in the lattice of all lower sets exactly when it is
principal. Mathlib's `LowerSet.supIrred_iff_of_finite` is the case of a finite order. -/
theorem LowerSet.supIrred_iff_of_coe_finite {α : Type*} [PartialOrder α] {s : LowerSet α}
    (hs : (s : Set α).Finite) : SupIrred s ↔ ∃ a, LowerSet.Iic a = s := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨a, ha, hmax⟩ := hs.exists_maximal (LowerSet.coe_nonempty.2 h.ne_bot)
    exact ⟨a, (h.2 <| LowerSet.erase_sup_Iic ha fun b hb hab ↦
      (hmax hb hab).antisymm hab).resolve_left (LowerSet.erase_lt.2 ha).ne⟩
  · rintro ⟨a, rfl⟩
    exact LowerSet.supIrred_Iic a

namespace TauCeti

/-- A finite lower set is sup-irreducible among the finite lower sets exactly when it is so among
all lower sets. -/
@[simp, norm_cast]
theorem finiteLowerSets.supIrred_coe {α : Type*} [Preorder α] {s : finiteLowerSets α} :
    SupIrred (s : LowerSet α) ↔ SupIrred s :=
  Sublattice.supIrred_coe (isLowerSet_finiteLowerSets α)

section PartialOrder

variable {α : Type*} [PartialOrder α]

/-- The sup-irreducible finite lower sets are the principal ones. -/
@[simp]
theorem finiteLowerSets.supIrred_iff {s : finiteLowerSets α} :
    SupIrred s ↔ ∃ a, LowerSet.Iic a = (s : LowerSet α) :=
  supIrred_coe.symm.trans (LowerSet.supIrred_iff_of_coe_finite (finite_coe s))

/-- **Birkhoff representation of partial orders with finite principal ideals.** If every principal
ideal of `α` is finite, then `a ↦ LowerSet.Iic a` is an isomorphism from `α` onto the
sup-irreducible elements of the lattice of finite lower sets of `α`. -/
noncomputable def orderIsoSupIrredFiniteLowerSets (hα : ∀ a : α, (Set.Iic a).Finite) :
    α ≃o {s : finiteLowerSets α // SupIrred s} :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun a ↦ ⟨⟨LowerSet.Iic a, mem_finiteLowerSets.2 (by simpa using hα a)⟩,
        finiteLowerSets.supIrred_iff.2 ⟨a, rfl⟩⟩)
      fun a b ↦ LowerSet.Iic_le.trans LowerSet.mem_Iic_iff)
    fun s ↦ (finiteLowerSets.supIrred_iff.1 s.property).imp fun _ ha ↦
      Subtype.ext (Subtype.ext ha)

/-- The sup-irreducible finite lower set of `a` is the principal ideal of `a`. -/
@[simp]
theorem coe_orderIsoSupIrredFiniteLowerSets_apply (hα : ∀ a : α, (Set.Iic a).Finite) (a : α) :
    ((orderIsoSupIrredFiniteLowerSets hα a : finiteLowerSets α) : LowerSet α) = LowerSet.Iic a :=
  (rfl)

/-- A sup-irreducible finite lower set is the principal ideal of the element it comes from. -/
@[simp]
theorem Iic_orderIsoSupIrredFiniteLowerSets_symm_apply (hα : ∀ a : α, (Set.Iic a).Finite)
    (s : {s : finiteLowerSets α // SupIrred s}) :
    LowerSet.Iic ((orderIsoSupIrredFiniteLowerSets hα).symm s) = (s : finiteLowerSets α) := by
  rw [← coe_orderIsoSupIrredFiniteLowerSets_apply hα, OrderIso.apply_symm_apply]

end PartialOrder

/-- If every principal ideal of `L` is finite, then so is every principal ideal of the order of
sup-irreducible elements of `L`. -/
theorem finite_Iic_supIrred {L : Type*} [SemilatticeSup L] (hL : ∀ x : L, (Set.Iic x).Finite)
    (a : {a : L // SupIrred a}) : (Set.Iic a).Finite :=
  (hL a).preimage Subtype.val_injective.injOn

/-- A partial order is isomorphic to the sup-irreducible elements of its lattice of finite lower
sets exactly when every principal ideal is finite. -/
theorem nonempty_orderIsoSupIrredFiniteLowerSets_iff {α : Type*} [PartialOrder α] :
    Nonempty (α ≃o {s : finiteLowerSets α // SupIrred s}) ↔ ∀ a : α, (Set.Iic a).Finite := by
  refine ⟨fun ⟨e⟩ a ↦ ?_, fun h ↦ ⟨orderIsoSupIrredFiniteLowerSets h⟩⟩
  rw [← Set.finite_image_iff e.injective.injOn, e.image_Iic]
  exact finite_Iic_supIrred finiteLowerSets.finite_Iic (e a)

section DistribLattice

variable {L : Type*} [DistribLattice L] [OrderBot L]

/-- **Birkhoff representation of finitary distributive lattices.** A distributive lattice with a
least element in which every principal ideal is finite is isomorphic to the lattice of finite lower
sets of its sup-irreducible elements, by sending `x` to the set of the sup-irreducible elements
below `x`. The inverse sends a finite lower set to the supremum of its elements. -/
noncomputable def orderIsoFiniteLowerSetsSupIrred (hL : ∀ x : L, (Set.Iic x).Finite) :
    L ≃o finiteLowerSets {a : L // SupIrred a} :=
  Equiv.toOrderIso
    { toFun x := ⟨⟨(↑) ⁻¹' Set.Iic x, (IsLowerSet.Iic x).preimage (Subtype.val_monotone _)⟩,
        mem_finiteLowerSets.2 <| (hL x).preimage Subtype.val_injective.injOn⟩
      invFun s := (finiteLowerSets.finite_coe s).toFinset.sup (↑)
      left_inv x := by
        classical
        let := LocallyFiniteOrderBot.ofIic L (fun x ↦ (hL x).toFinset) (by simp)
        obtain ⟨t, rfl, ht⟩ := exists_supIrred_decomposition x
        refine le_antisymm (Finset.sup_le fun b hb ↦ (Set.Finite.mem_toFinset _).1 hb)
          (Finset.sup_le fun i hi ↦ ?_)
        exact Finset.le_sup (f := ((↑) : {a : L // SupIrred a} → L)) (b := ⟨i, ht hi⟩) <|
          (Set.Finite.mem_toFinset _).2 (Finset.le_sup (f := id) hi)
      right_inv s := by
        ext a
        simp only [LowerSet.coe_mk, Set.mem_preimage, Set.mem_Iic,
          a.property.supPrime.le_finset_sup, Set.Finite.mem_toFinset]
        exact ⟨fun ⟨b, hb, hab⟩ ↦ s.val.lower hab hb, fun ha ↦ ⟨a, ha, le_rfl⟩⟩ }
    (fun _ _ hxy _ ha ↦ le_trans ha hxy)
    fun _ _ hst ↦ Finset.sup_mono <| Set.Finite.toFinset_subset_toFinset.2 hst

/-- A sup-irreducible element belongs to the lower set of `x` exactly when it lies below `x`. -/
@[simp]
theorem mem_orderIsoFiniteLowerSetsSupIrred_apply {hL : ∀ x : L, (Set.Iic x).Finite} {x : L}
    {a : {a : L // SupIrred a}} :
    a ∈ (orderIsoFiniteLowerSetsSupIrred hL x : LowerSet {a : L // SupIrred a}) ↔ (a : L) ≤ x :=
  Iff.rfl

/-- The element of `L` given by a finite lower set of sup-irreducible elements is the supremum of
that set. -/
theorem orderIsoFiniteLowerSetsSupIrred_symm_apply (hL : ∀ x : L, (Set.Iic x).Finite)
    (s : finiteLowerSets {a : L // SupIrred a}) :
    (orderIsoFiniteLowerSetsSupIrred hL).symm s =
      (finiteLowerSets.finite_coe s).toFinset.sup ((↑) : {a : L // SupIrred a} → L) :=
  (rfl)

/-- The sup-irreducible elements below the element of `L` given by a finite lower set are the
elements of that set. -/
@[simp]
theorem coe_le_orderIsoFiniteLowerSetsSupIrred_symm_apply {hL : ∀ x : L, (Set.Iic x).Finite}
    {s : finiteLowerSets {a : L // SupIrred a}} {a : {a : L // SupIrred a}} :
    (a : L) ≤ (orderIsoFiniteLowerSetsSupIrred hL).symm s ↔
      a ∈ (s : LowerSet {a : L // SupIrred a}) := by
  rw [← mem_orderIsoFiniteLowerSetsSupIrred_apply (hL := hL), OrderIso.apply_symm_apply]

/-- A distributive lattice with bottom is isomorphic to the finite lower sets of its
sup-irreducible elements exactly when every principal ideal is finite. -/
theorem nonempty_orderIsoFiniteLowerSetsSupIrred_iff :
    Nonempty (L ≃o finiteLowerSets {a : L // SupIrred a}) ↔ ∀ x : L, (Set.Iic x).Finite := by
  refine ⟨fun ⟨e⟩ x ↦ ?_, fun h ↦ ⟨orderIsoFiniteLowerSetsSupIrred h⟩⟩
  rw [← Set.finite_image_iff e.injective.injOn, e.image_Iic]
  exact finiteLowerSets.finite_Iic (e x)

end DistribLattice

end TauCeti
