/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Max
public import Mathlib.Order.Hom.Basic

/-!
# Order structure of dependent products

For the pointwise order on dependent functions, `IsMin.apply` projects a minimal
element to a minimal element of a factor. The order isomorphism `OrderIso.piCongrLeft'`
reindexes a dependent product along an equivalence of its index types,
`OrderIso.piCongrRight` is the product of a family of order isomorphisms,
`OrderIso.subtypePiEquivPi` identifies the dependent functions satisfying a condition at each
coordinate with a product of subtypes, and
`Pi.exists_le_le_iff` says that two dependent functions have a common lower bound exactly when
their values at each coordinate do.
-/

public section

/-- Every coordinate of a minimal element of a dependent product is minimal. -/
theorem IsMin.apply {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)]
    {x : ∀ i, α i} (hx : IsMin x) (i : ι) : IsMin (x i) := by
  classical
  exact fun _ hb ↦ le_update_self_iff.mp (hx (update_le_self_iff.mpr hb))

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

/-- The dependent functions whose value at each coordinate `i` satisfies `p i` form the product of
the subtypes of the `p i`. This is `Equiv.subtypePiEquivPi` for order isomorphisms. For example, the
elements above `x` in a product form the product of the `Set.Ici (x i)`. -/
def subtypePiEquivPi {ι : Type*} {α : ι → Type*} [∀ i, LE (α i)] {p : ∀ i, α i → Prop} :
    {f : ∀ i, α i // ∀ i, p i (f i)} ≃o ∀ i, {a : α i // p i a} where
  toEquiv := Equiv.subtypePiEquivPi
  map_rel_iff' := Iff.rfl

/-- The function into the subtypes has the same values as the original function. -/
@[simp] theorem subtypePiEquivPi_apply_coe {ι : Type*} {α : ι → Type*} [∀ i, LE (α i)]
    {p : ∀ i, α i → Prop} (f : {f : ∀ i, α i // ∀ i, p i (f i)}) (i : ι) :
    (subtypePiEquivPi f i : α i) = f.val i :=
  (rfl)

/-- The function obtained from a function into the subtypes has the same values. -/
@[simp] theorem subtypePiEquivPi_symm_apply_coe {ι : Type*} {α : ι → Type*} [∀ i, LE (α i)]
    {p : ∀ i, α i → Prop} (f : ∀ i, {a : α i // p i a}) (i : ι) :
    (subtypePiEquivPi.symm f).val i = (f i).val :=
  (rfl)

end OrderIso
