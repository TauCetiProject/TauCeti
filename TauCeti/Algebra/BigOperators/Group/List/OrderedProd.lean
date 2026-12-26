/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Range

/-!
# Descending and ascending products of a sequence

For a sequence `p` in a monoid, not necessarily commutative, `TauCeti.descendingProd p t` is the
product `p (t - 1) * ⋯ * p 1 * p 0` and `TauCeti.ascendingProd p m k` is the product
`p k * p (k + 1) * ⋯ * p (m - 1)`. They are mirror images of each other, and an element commuting
with the factors commutes with the products.
-/

public section

namespace TauCeti

variable {M : Type*} [Monoid M]

/-- The descending product `p (t - 1) * ⋯ * p 1 * p 0`. -/
def descendingProd (p : ℕ → M) (t : ℕ) : M := ((List.range t).reverse.map p).prod

theorem descendingProd_def (p : ℕ → M) (t : ℕ) :
    descendingProd p t = ((List.range t).reverse.map p).prod := (rfl)

@[simp]
theorem descendingProd_zero (p : ℕ → M) : descendingProd p 0 = 1 := by
  simp [descendingProd]

theorem descendingProd_succ (p : ℕ → M) (t : ℕ) :
    descendingProd p (t + 1) = p t * descendingProd p t := by
  simp [descendingProd, List.range_succ]

theorem commute_descendingProd {p : ℕ → M} {t : ℕ} {c : M} (h : ∀ s < t, Commute c (p s)) :
    Commute c (descendingProd p t) := by
  rw [descendingProd]
  exact Commute.list_prod_right _ _ (by simpa using h)

/-- The ascending product `p k * p (k + 1) * ⋯ * p (m - 1)`. -/
def ascendingProd (p : ℕ → M) (m k : ℕ) : M := descendingProd (fun s => p (m - 1 - s)) (m - k)

theorem ascendingProd_def (p : ℕ → M) (m k : ℕ) :
    ascendingProd p m k = descendingProd (fun s => p (m - 1 - s)) (m - k) := (rfl)

@[simp]
theorem ascendingProd_self (p : ℕ → M) (m : ℕ) : ascendingProd p m m = 1 := by
  simp [ascendingProd]

theorem ascendingProd_of_lt (p : ℕ → M) {m k : ℕ} (hk : k < m) :
    ascendingProd p m k = p k * ascendingProd p m (k + 1) := by
  rw [ascendingProd, ascendingProd, show m - k = m - (k + 1) + 1 by omega, descendingProd_succ,
    show m - 1 - (m - (k + 1)) = k by omega]

theorem commute_ascendingProd {p : ℕ → M} {m k : ℕ} {c : M}
    (h : ∀ s < m, k ≤ s → Commute c (p s)) : Commute c (ascendingProd p m k) :=
  commute_descendingProd fun s hs => h _ (by omega) (by omega)

end TauCeti
