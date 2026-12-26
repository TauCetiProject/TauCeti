/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Enumerative.DyckWord.AreaSequence

/-!
# Dyck paths and order-preserving maps above the identity

The area sequences of the Dyck paths of size `n` correspond to the order-preserving maps
`f : Fin n → Fin n` with `i ≤ f i` for every `i`. The map `f` of an area sequence `a` is
`f i = i + a (n - 1 - i)`. In terms of lattice paths, `f i + 1` is the number of East steps of the
path that have not yet been taken at the North step of row `n - 1 - i`. Hence there are `catalan n`
such maps.

Such maps arise as the running maxima of permutations.

## Main definitions

* `TauCeti.DyckArea.equivOrderHom`: the correspondence.

## Main results

* `TauCeti.card_orderHom_le_apply`: there are `catalan n` order-preserving maps `f` from `Fin n` to
  itself with `i ≤ f i` for every `i`.
-/

public section

namespace TauCeti

variable {n : ℕ}

namespace DyckArea

private theorem val_add_apply_rev_lt (a : DyckArea n) (i : Fin n) : i + a i.rev < n := by
  have := a.apply_le i.rev
  have := Fin.val_rev i
  omega

private theorem monotone_val_add_apply_rev (a : DyckArea n) :
    Monotone fun i : Fin n => (⟨i + a i.rev, a.val_add_apply_rev_lt i⟩ : Fin n) := by
  intro i j hij
  have := a.coarea_monotone (Fin.rev_le_rev.2 hij)
  have := a.apply_add_coarea i.rev
  have := a.apply_add_coarea j.rev
  have := Fin.val_rev i
  have := Fin.val_rev j
  rw [Fin.le_def] at hij ⊢
  dsimp only
  omega

/-- Area sequences `a` of size `n` correspond to the order-preserving maps `f : Fin n → Fin n` with
`i ≤ f i` for every `i`, by `f i = i + a (n - 1 - i)`. -/
def equivOrderHom (n : ℕ) : DyckArea n ≃ {f : Fin n →o Fin n // ∀ i, i ≤ f i} where
  toFun a := ⟨⟨fun i => ⟨i + a i.rev, a.val_add_apply_rev_lt i⟩, a.monotone_val_add_apply_rev⟩,
    fun i => Fin.le_def.2 (Nat.le_add_right _ _)⟩
  invFun f := ⟨fun j => f.val j.rev - j.rev, fun j hj => by
      have := (f.val j.rev).isLt
      have := Fin.val_rev j
      omega, fun i j hij => by
      have hle : f.val j.rev ≤ f.val i.rev :=
        f.val.monotone (Fin.rev_le_rev.2 (Fin.le_def.2 (by omega)))
      have := Fin.val_rev i
      have := Fin.val_rev j
      rw [Fin.le_def] at hle
      omega⟩
  left_inv a := by
    ext j
    simp only [OrderHom.coe_mk, DyckArea.coe_mk, Fin.rev_rev, Nat.add_sub_cancel_left]
  right_inv f := by
    ext i
    have := Fin.le_def.1 (f.property i)
    simp only [Fin.rev_rev, OrderHom.coe_mk, DyckArea.coe_mk]
    omega

/-- The map of an area sequence `a` sends `i` to `i + a (n - 1 - i)`. -/
@[simp]
theorem coe_equivOrderHom_apply (a : DyckArea n) (i : Fin n) :
    ((equivOrderHom n a : Fin n →o Fin n) i : ℕ) = i + a i.rev :=
  (rfl)

/-- Row `j` of the area sequence of a map `f` has area `f (n - 1 - j) - (n - 1 - j)`. -/
@[simp]
theorem equivOrderHom_symm_apply (f : {f : Fin n →o Fin n // ∀ i, i ≤ f i}) (j : Fin n) :
    (equivOrderHom n).symm f j = (f : Fin n →o Fin n) j.rev - j.rev :=
  (rfl)

end DyckArea

/-- There are `catalan n` order-preserving maps `f` from `Fin n` to itself with `i ≤ f i` for
every `i`. -/
theorem card_orderHom_le_apply (n : ℕ) :
    Nat.card {f : Fin n →o Fin n // ∀ i, i ≤ f i} = catalan n := by
  rw [← Nat.card_congr (DyckArea.equivOrderHom n), Nat.card_eq_fintype_card,
    DyckArea.card_eq_catalan]

end TauCeti
