/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Order.Hom.Set
public import TauCeti.Order.Pi
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Pi
import TauCeti.Order.Hom.Set
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Closed intervals in `pi`-space

The interval `Icc x y` of `Π i, π i` is order isomorphic to the product of the intervals
`Icc (x i) (y i)` (`Pi.iccOrderIso`), the principal ideal `Iic x` to the product of the principal
ideals `Iic (x i)` (`Pi.iicOrderIso`), and the principal filter `Ici x` to the product of the
principal filters `Ici (x i)` (`Pi.iciOrderIso`), all by restriction to coordinates.

Suppose that the principal ideal `Iic y` of an arbitrary preorder is order isomorphic to a product
of preorders `β i`. For a finite index type, the number of minimal elements below `y` is the product
of the numbers of minimal elements of the `β i` (`OrderIso.natCard_isMin_and_le_eq_prod`); the
numbers are values of `Nat.card`, so an infinite set of minimal elements counts as zero. For any
index type, if the principal filter of every minimal element of `β i` is order isomorphic to `γ i`,
then for every minimal `x ≤ y` the interval `Icc x y` is order isomorphic to the product of the
`γ i` (`OrderIso.nonempty_orderIso_Icc_pi_of_isMin`).

A point `x` of the box `Icc a b` in `Π i, π i` stays in the box obtained by replacing `b i`
with `s ≥ x i`, or by replacing `a i` with `s ≤ x i`. Only the indicated comparison with
`x i` is required. Equivalently, intersecting `Icc a b` with the coordinate half-space
`eval i ⁻¹' Iic s` (for `s ≤ b i`) or `eval i ⁻¹' Ici s` (for `a i ≤ s`) updates the
corresponding endpoint (`Set.Icc_inter_eval_preimage_Iic`, `Set.Icc_inter_eval_preimage_Ici`).
When `π i` is linearly ordered and `s ∈ Icc (a i) (b i)`, the two updated boxes cover the
original box and describe its cut along coordinate `i` at `s`.

A point `x` lies in a symmetric box `Icc (-a) a` of a product of linearly ordered additive groups
exactly when `|x i| ≤ a i` for every `i` (`Set.mem_Icc_neg_iff_forall_abs_le`).

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Section 5.5, the properties of types
  following Definition 5.5.1, for the intervals of a product.
* `Pi.iccOrderIso` is adapted from `exists_orderIso_Icc_pi` in
  `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureType.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, which treats partial orders indexed by `Fin m` and
  assumes `x ≤ y`.
* `OrderIso.nonempty_orderIso_Icc_pi_of_isMin` and `OrderIso.natCard_isMin_and_le_eq_prod` are
  adapted from `IsExponentialStructure.nonempty_orderIso_Icc_of_orderIso_Iic` in the same file and
  `IsExponentialStructure.card_isMin_Iic_eq_prod_denomSeq` in
  `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureFormula.lean`, which treat the
  members of an exponential structure.
* `OrderIso.nonempty_orderIso_Icc_pi_of_isMin`, with its proof and its use for
  `TauCeti.isExponentialStructure_iff`, is shared with
  https://github.com/TauCetiProject/TauCeti/pull/74016 by @chrisromanmiller, and
  `OrderIso.natCard_isMin_and_le_eq_prod` generalizes `IsExponentialStructure.natCard_isMin_and_le`
  there from exponential structures to preorders.
-/

public section

open Function

namespace Set

section Preorder

variable {ι : Type*} {π : ι → Type*} [DecidableEq ι] [∀ i, Preorder (π i)] {a b x : ∀ i, π i}
  {i : ι} {s : π i}

/-- A point of the box `Icc a b` whose `i`-th coordinate is at most `s` lies in the box whose
upper endpoint has its `i`-th coordinate replaced by `s`. -/
theorem mem_Icc_update_right (hx : x ∈ Icc a b) (hxs : x i ≤ s) : x ∈ Icc a (update b i s) :=
  ⟨hx.1, le_update_iff.2 ⟨hxs, fun j _ ↦ hx.2 j⟩⟩

/-- A point of the box `Icc a b` whose `i`-th coordinate is at least `s` lies in the box whose
lower endpoint has its `i`-th coordinate replaced by `s`. -/
theorem mem_Icc_update_left (hx : x ∈ Icc a b) (hsx : s ≤ x i) : x ∈ Icc (update a i s) b :=
  ⟨update_le_iff.2 ⟨hsx, fun j _ ↦ hx.1 j⟩, hx.2⟩

/-- Cutting a closed box `Icc a b` by the lower half-space `x i ≤ s` replaces the upper endpoint's
`i`-th coordinate by `s`, provided `s ≤ b i`. -/
theorem Icc_inter_eval_preimage_Iic (hs : s ≤ b i) :
    Icc a b ∩ eval i ⁻¹' Iic s = Icc a (update b i s) := by
  refine Subset.antisymm (fun _ ⟨hx, hxs⟩ ↦ mem_Icc_update_right hx hxs) fun _ hx ↦ ?_
  exact ⟨⟨hx.1, hx.2.trans (update_le_iff.2 ⟨hs, fun _ _ ↦ le_rfl⟩)⟩, by simpa using hx.2 i⟩

/-- Cutting a closed box `Icc a b` by the upper half-space `s ≤ x i` replaces the lower endpoint's
`i`-th coordinate by `s`, provided `a i ≤ s`. -/
theorem Icc_inter_eval_preimage_Ici (hs : a i ≤ s) :
    Icc a b ∩ eval i ⁻¹' Ici s = Icc (update a i s) b := by
  refine Subset.antisymm (fun _ ⟨hx, hsx⟩ ↦ mem_Icc_update_left hx hsx) fun _ hx ↦ ?_
  exact ⟨⟨(le_update_iff.2 ⟨hs, fun _ _ ↦ le_rfl⟩).trans hx.1, hx.2⟩, by simpa using hx.1 i⟩

end Preorder

section LinearOrder

variable {ι : Type*} {π : ι → Type*} [DecidableEq ι] [∀ j, Preorder (π j)]

/-- When the cut coordinate `π i` is linearly ordered, splitting a closed box `Icc a b` along
coordinate `i` at `s ∈ Icc (a i) (b i)` decomposes it as the union of its lower and upper
sub-boxes. -/
theorem Icc_update_union_Icc_update (a b : ∀ j, π j) (i : ι) [Std.IsLinearOrder (π i)]
    {s : π i} (hs : s ∈ Icc (a i) (b i)) :
    Icc a (update b i s) ∪ Icc (update a i s) b = Icc a b := by
  refine Subset.antisymm (union_subset
      (Icc_subset_Icc le_rfl (update_le_iff.2 ⟨hs.2, fun _ _ ↦ le_rfl⟩))
      (Icc_subset_Icc (le_update_iff.2 ⟨hs.1, fun _ _ ↦ le_rfl⟩) le_rfl)) fun x hx ↦ ?_
  rcases Std.Total.total (r := (· ≤ ·)) (x i) s with hxs | hsx
  · exact Or.inl (mem_Icc_update_right hx hxs)
  · exact Or.inr (mem_Icc_update_left hx hsx)

end LinearOrder

section Abs

variable {ι : Type*} {π : ι → Type*} [∀ i, AddCommGroup (π i)] [∀ i, LinearOrder (π i)]
  [∀ i, IsOrderedAddMonoid (π i)] {a x : ∀ i, π i}

/-- A point lies in the symmetric box `Icc (-a) a` exactly when each coordinate satisfies
`|x i| ≤ a i`. -/
theorem mem_Icc_neg_iff_forall_abs_le : x ∈ Icc (-a) a ↔ ∀ i, |x i| ≤ a i := by
  simp only [mem_Icc, Pi.le_def, Pi.neg_apply, abs_le, forall_and]

end Abs

end Set

namespace Pi

variable {ι : Type*} {π : ι → Type*} [∀ i, Preorder (π i)] (x y : ∀ i, π i)

/-- The interval `[x, y]` of a dependent product is order isomorphic to the product of the
intervals `[x i, y i]`, by restriction to coordinates. -/
def iccOrderIso : Set.Icc x y ≃o ∀ i, Set.Icc (x i) (y i) :=
  (Set.orderIsoOfEq _ _ (Set.pi_univ_Icc x y).symm).trans (OrderIso.Set.univPi _)

/-- The `i`-th component of the image of `z ∈ [x, y]` under `Pi.iccOrderIso` is `z i`. -/
@[simp]
theorem coe_iccOrderIso_apply (z : Set.Icc x y) (i : ι) :
    (iccOrderIso x y z i : π i) = (z : ∀ i, π i) i :=
  OrderIso.Set.coe_univPi_apply _ _ i

/-- The inverse of `Pi.iccOrderIso` assembles the coordinates into a point of `[x, y]`. -/
@[simp]
theorem coe_iccOrderIso_symm_apply (z : ∀ i, Set.Icc (x i) (y i)) :
    ((iccOrderIso x y).symm z : ∀ i, π i) = fun i ↦ (z i : π i) :=
  OrderIso.Set.coe_univPi_symm_apply _ z

/-- The principal ideal of `x` in a dependent product is order isomorphic to the product of the
principal ideals of the coordinates `x i`, by restriction to coordinates. -/
def iicOrderIso : Set.Iic x ≃o ∀ i, Set.Iic (x i) :=
  (Set.orderIsoOfEq _ _ (Set.pi_univ_Iic x).symm).trans (OrderIso.Set.univPi _)

/-- The `i`-th component of the image of `z ≤ x` under `Pi.iicOrderIso` is `z i`. -/
@[simp]
theorem coe_iicOrderIso_apply (z : Set.Iic x) (i : ι) :
    (iicOrderIso x z i : π i) = (z : ∀ i, π i) i :=
  OrderIso.Set.coe_univPi_apply _ _ i

/-- The inverse of `Pi.iicOrderIso` assembles the coordinates into a point below `x`. -/
@[simp]
theorem coe_iicOrderIso_symm_apply (z : ∀ i, Set.Iic (x i)) :
    ((iicOrderIso x).symm z : ∀ i, π i) = fun i ↦ (z i : π i) :=
  OrderIso.Set.coe_univPi_symm_apply _ z

/-- The principal filter of `x` in a dependent product is order isomorphic to the product of the
principal filters of the coordinates `x i`, by restriction to coordinates. -/
def iciOrderIso : Set.Ici x ≃o ∀ i, Set.Ici (x i) :=
  (Set.orderIsoOfEq _ _ (Set.pi_univ_Ici x).symm).trans (OrderIso.Set.univPi _)

/-- The `i`-th component of the image of `z ≥ x` under `Pi.iciOrderIso` is `z i`. -/
@[simp]
theorem coe_iciOrderIso_apply (z : Set.Ici x) (i : ι) :
    (iciOrderIso x z i : π i) = (z : ∀ i, π i) i :=
  OrderIso.Set.coe_univPi_apply _ _ i

/-- The inverse of `Pi.iciOrderIso` assembles the coordinates into a point above `x`. -/
@[simp]
theorem coe_iciOrderIso_symm_apply (z : ∀ i, Set.Ici (x i)) :
    ((iciOrderIso x).symm z : ∀ i, π i) = fun i ↦ (z i : π i) :=
  OrderIso.Set.coe_univPi_symm_apply _ z

end Pi

namespace OrderIso

variable {α ι : Type*} {β γ : ι → Type*} [Preorder α] [∀ i, Preorder (β i)] {x y : α}

/-- Suppose that the elements below `y` form the product of the preorders `β i`, and that the
elements above every minimal element of `β i` form a copy of `γ i`. Then the interval `[x, y]` is
the product of the `γ i` for every minimal element `x ≤ y`. -/
theorem nonempty_orderIso_Icc_pi_of_isMin [∀ i, Preorder (γ i)] (f : Set.Iic y ≃o ∀ i, β i)
    (hx : IsMin x) (hxy : x ≤ y)
    (h : ∀ i, ∀ b : β i, IsMin b → Nonempty (Set.Ici b ≃o γ i)) :
    Nonempty (Set.Icc x y ≃o ∀ i, γ i) := by
  -- the image of `x` in the product has minimal coordinates, above which each factor is known
  have hfx : IsMin (f ⟨x, hxy⟩) := (OrderIso.isMin_apply f).2 (Set.Iic.isMin_coe.1 hx)
  exact ⟨(((iciSubtypeIic ⟨x, hxy⟩).symm.trans
    (f.subtypeEquiv fun _ => f.le_iff_le.symm)).trans (Pi.iciOrderIso _)).trans
    (.piCongrRight fun i => (h i _ (hfx.apply i)).some)⟩

/-- If the elements below `y` form the finite product of the preorders `β i`, then the number of
minimal elements below `y` is the product of the numbers of minimal elements of the `β i`. -/
theorem natCard_isMin_and_le_eq_prod [Fintype ι] (f : Set.Iic y ≃o ∀ i, β i) :
    Nat.card {x : α // IsMin x ∧ x ≤ y} = ∏ i, Nat.card {b : β i // IsMin b} := by
  rw [← Pi.card_isMin]
  exact Nat.card_congr <|
    ((Equiv.subtypeEquivRight fun _ => and_comm).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ≤ y) IsMin).symm).trans
      (f.toEquiv.subtypeEquiv fun _ => Set.Iic.isMin_coe.trans (OrderIso.isMin_apply f).symm)

end OrderIso
