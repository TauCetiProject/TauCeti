/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Max
public import Mathlib.Order.Hom.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.DFinsupp.WellFounded

/-!
# Order structure of dependent products

For the pointwise order on dependent functions, `IsMin.apply` and `IsMax.apply` project a minimal
or maximal element to a minimal or maximal element of a factor, and `Pi.isMin_iff` and
`Pi.isMax_iff` say that an element is minimal or maximal exactly when all its coordinates are.
Hence a finite product has as many minimal elements as the product of the numbers of minimal
elements of its factors (`Pi.card_isMin`). A finite product of orders with well-founded `>` has
well-founded `>` (`Pi.wellFoundedGT`).

The order isomorphism `OrderIso.piCongrLeft'` reindexes a dependent product along an equivalence of
its index types, `OrderIso.piCongrRight` is the product of a family of order isomorphisms,
`OrderIso.Set.univPi` identifies the box `Set.pi univ s` with the product of the sets `s i`, and
`Pi.exists_le_le_iff` says that two dependent functions have a common lower bound exactly when
their values at each coordinate do.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Section 5.5, the properties of types
  following Definition 5.5.1, for the minimal elements of a product.
* `Pi.isMin_iff` is `isMin_pi_iff` in
  `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureType.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, stated there for partial orders indexed by `Fin m`.
-/

public section

/-- Every coordinate of a minimal element of a dependent product is minimal. -/
theorem IsMin.apply {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)]
    {x : ∀ i, α i} (hx : IsMin x) (i : ι) : IsMin (x i) := by
  classical
  exact fun _ hb ↦ le_update_self_iff.mp (hx (update_le_self_iff.mpr hb))

/-- Every coordinate of a maximal element of a dependent product is maximal. -/
theorem IsMax.apply {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)]
    {x : ∀ i, α i} (hx : IsMax x) (i : ι) : IsMax (x i) := by
  classical
  exact fun _ hb ↦ update_le_self_iff.mp (hx (le_update_self_iff.mpr hb))

namespace Pi

section Preorder

variable {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)]

/-- An element of a dependent product is minimal exactly when all its coordinates are. -/
theorem isMin_iff {x : ∀ i, α i} : IsMin x ↔ ∀ i, IsMin (x i) :=
  ⟨fun h i ↦ h.apply i, fun h _ hy i ↦ h i (hy i)⟩

/-- An element of a dependent product is maximal exactly when all its coordinates are. -/
theorem isMax_iff {x : ∀ i, α i} : IsMax x ↔ ∀ i, IsMax (x i) :=
  ⟨fun h i ↦ h.apply i, fun h _ hy i ↦ h i (hy i)⟩

variable (α) in
/-- The number of minimal elements of a finite product is the product of the numbers of minimal
elements of the factors. As for `Nat.card`, an infinite set of minimal elements counts as `0`. -/
theorem card_isMin [Fintype ι] :
    Nat.card {x : ∀ i, α i // IsMin x} = ∏ i, Nat.card {y : α i // IsMin y} := by
  rw [← Nat.card_pi]
  exact Nat.card_congr ((Equiv.subtypeEquivRight fun _ ↦ isMin_iff).trans Equiv.subtypePiEquivPi)

/-- A finite product of orders with well-founded `>` has well-founded `>`. -/
instance wellFoundedGT [Finite ι] [∀ i, WellFoundedGT (α i)] : WellFoundedGT (∀ i, α i) :=
  StrictAnti.wellFoundedGT (f := fun x i ↦ OrderDual.toDual (x i)) fun x y h ↦ by
    simpa [Pi.lt_def, Pi.le_def] using h

end Preorder

end Pi

/-- Two dependent functions have a common lower bound exactly when their values at each
coordinate do. -/
theorem Pi.exists_le_le_iff {ι : Type*} {α : ι → Type*} [∀ i, LE (α i)] {x y : ∀ i, α i} :
    (∃ r, r ≤ x ∧ r ≤ y) ↔ ∀ i, ∃ r, r ≤ x i ∧ r ≤ y i := by
  refine ⟨fun ⟨r, hrx, hry⟩ i ↦ ⟨r i, hrx i, hry i⟩, fun h ↦ ?_⟩
  choose r hrx hry using h
  exact ⟨r, hrx, hry⟩

namespace OrderIso

/-- Reindex a dependent product of ordered types along an equivalence of index types. -/
def piCongrLeft' {ι κ : Type*} (α : ι → Type*) [∀ i, LE (α i)] (e : ι ≃ κ) :
    (∀ i, α i) ≃o (∀ j, α (e.symm j)) :=
  { Equiv.piCongrLeft' α e with
    map_rel_iff' := by
      intro x y
      simp only [Equiv.piCongrLeft'_apply, Pi.le_def]
      exact (e.symm.surjective.forall (p := fun i ↦ x i ≤ y i)).symm }

/-- Reindexing evaluates a function at the corresponding original coordinate. -/
@[simp] theorem piCongrLeft'_apply {ι κ : Type*} (α : ι → Type*) [∀ i, LE (α i)]
    (e : ι ≃ κ) (x : ∀ i, α i) (j : κ) : piCongrLeft' α e x j = x (e.symm j) :=
  (rfl)

/-- The inverse reindexing agrees with the inverse equivalence on dependent functions. -/
@[simp] theorem piCongrLeft'_symm_apply {ι κ : Type*} (α : ι → Type*)
    [∀ i, LE (α i)] (e : ι ≃ κ) (x : ∀ j, α (e.symm j)) :
    (piCongrLeft' α e).symm x = (Equiv.piCongrLeft' α e).symm x :=
  (rfl)

/-- The inverse of a non-dependent reindexing is the reindexing along the inverse equivalence. -/
@[simp] theorem piCongrLeft'_symm {ι κ : Type*} (α : Type*) [LE α] (e : ι ≃ κ) :
    (piCongrLeft' (fun _ ↦ α) e).symm = piCongrLeft' (fun _ ↦ α) e.symm :=
  RelIso.toEquiv_injective (Equiv.piCongrLeft'_symm α e)

/-- The underlying equivalence of reindexing is `Equiv.piCongrLeft'`. -/
@[simp] theorem toEquiv_piCongrLeft' {ι κ : Type*} (α : ι → Type*)
    [∀ i, LE (α i)] (e : ι ≃ κ) :
    (piCongrLeft' α e).toEquiv = Equiv.piCongrLeft' α e :=
  (rfl)

/-- A family of order isomorphisms `α i ≃o β i` induces an order isomorphism of the dependent
products. This is `Equiv.piCongrRight` for order isomorphisms. -/
def piCongrRight {ι : Type*} {α β : ι → Type*} [∀ i, LE (α i)] [∀ i, LE (β i)]
    (e : ∀ i, α i ≃o β i) : (∀ i, α i) ≃o ∀ i, β i where
  toEquiv := Equiv.piCongrRight fun i ↦ (e i).toEquiv
  map_rel_iff' := forall_congr' fun i ↦ (e i).map_rel_iff

/-- The product of a family of order isomorphisms applies them coordinatewise. -/
@[simp] theorem piCongrRight_apply {ι : Type*} {α β : ι → Type*} [∀ i, LE (α i)]
    [∀ i, LE (β i)] (e : ∀ i, α i ≃o β i) (x : ∀ i, α i) (i : ι) :
    piCongrRight e x i = e i (x i) :=
  (rfl)

/-- The inverse of the product of a family of order isomorphisms applies the inverses
coordinatewise. -/
@[simp] theorem piCongrRight_symm_apply {ι : Type*} {α β : ι → Type*} [∀ i, LE (α i)]
    [∀ i, LE (β i)] (e : ∀ i, α i ≃o β i) (y : ∀ i, β i) (i : ι) :
    (piCongrRight e).symm y i = (e i).symm (y i) :=
  (rfl)

section univPi

variable {ι : Type*} {α : ι → Type*} [∀ i, LE (α i)] (s : ∀ i, Set (α i))

/-- The box `Set.pi univ s` in a dependent product of ordered types is order isomorphic to the
dependent product of the sets `s i`, by restriction to coordinates. -/
protected def Set.univPi : Set.pi .univ s ≃o ∀ i, s i where
  toEquiv := Equiv.Set.univPi s
  map_rel_iff' := Iff.rfl

/-- The underlying equivalence of `OrderIso.Set.univPi` is `Equiv.Set.univPi`. -/
@[simp]
theorem Set.toEquiv_univPi : (OrderIso.Set.univPi s).toEquiv = Equiv.Set.univPi s :=
  (rfl)

/-- The `i`-th component of the image of a point of `Set.pi univ s` is its `i`-th coordinate. -/
@[simp]
theorem Set.coe_univPi_apply (z : Set.pi .univ s) (i : ι) :
    (OrderIso.Set.univPi s z i : α i) = (z : ∀ i, α i) i :=
  (rfl)

/-- The inverse of `OrderIso.Set.univPi` assembles the coordinates into a point of the product. -/
@[simp]
theorem Set.coe_univPi_symm_apply (z : ∀ i, s i) :
    ((OrderIso.Set.univPi s).symm z : ∀ i, α i) = fun i ↦ (z i : α i) :=
  (rfl)

end univPi

end OrderIso
