/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Exponent vectors of bounded degree

The exponent vectors `α : Fin m → ℕ` of total degree `|α| = α₁ + ⋯ + αₘ ≤ k` form the finite type
`TauCeti.MultiIndex m k`. They index the monomials of degree at most `k` in `m` variables, for
instance the ordered PBW monomials and Sobolev seminorms of a Lie group representation, and the
coefficients of a Kostlan random polynomial.

## Main definitions

* `TauCeti.MultiIndex m k`: the exponent vectors `α : Fin m → ℕ` with `|α| ≤ k`.
* `TauCeti.MultiIndex.exponent α`: the exponent vector in `ℕ` of an index.

## Main results

* `TauCeti.MultiIndex.exponent_injective`: an index is determined by its exponent vector.
-/

public section

namespace TauCeti

variable {m : ℕ}

/-- The exponent vectors `α : Fin m → ℕ` of total degree `|α| = ∑ i, α i ≤ k`, with entries
recorded in `Fin (k + 1)` so that they form a finite type. -/
abbrev MultiIndex (m k : ℕ) : Type :=
  {α : Fin m → Fin (k + 1) // ∑ i, (α i : ℕ) ≤ k}

/-- The exponent vector in `ℕ` of an index in `MultiIndex m k`. -/
def MultiIndex.exponent {k : ℕ} (α : MultiIndex m k) (i : Fin m) : ℕ :=
  α.val i

/-- The `i`-th entry of the exponent vector of `α`. -/
@[simp]
theorem MultiIndex.exponent_apply {k : ℕ} (α : MultiIndex m k) (i : Fin m) :
    α.exponent i = α.val i :=
  (rfl)

/-- An index in `MultiIndex m k` is determined by its exponent vector. -/
theorem MultiIndex.exponent_injective {k : ℕ} :
    Function.Injective (MultiIndex.exponent (m := m) (k := k)) := fun _ _ h ↦
  Subtype.ext (funext fun i ↦ Fin.ext (congrFun h i))

end TauCeti
