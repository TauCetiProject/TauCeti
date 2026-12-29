/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finsupp.Weight

/-!
# Exponent vectors of bounded degree

The exponent vectors `α : Fin m → ℕ` of total degree `|α| = α₁ + ⋯ + αₘ ≤ k` form the finite type
`TauCeti.MultiIndex m k`. They index the monomials of degree at most `k` in `m` variables, for
instance the ordered PBW monomials and Sobolev seminorms of a Lie group representation, and the
coefficients of a Kostlan random polynomial.

## Main definitions

* `TauCeti.MultiIndex m k`: the exponent vectors `α : Fin m → ℕ` with `|α| ≤ k`.
* `TauCeti.MultiIndex.exponent α`: the exponent vector in `ℕ` of an index.
* the instance `Zero (TauCeti.MultiIndex m k)`: the zero exponent vector, the index of the constant
  monomial.
* `TauCeti.MultiIndex.equivDegreeLE m k`: the equivalence with the finitely supported exponent
  vectors `s : Fin m →₀ ℕ` with `s.degree ≤ k`.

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

/-- The zero exponent vector, which indexes the constant monomial. -/
instance {k : ℕ} : Zero (MultiIndex m k) :=
  ⟨⟨0, by simp⟩⟩

/-- The entries of the zero exponent vector are `0`. -/
@[simp]
theorem MultiIndex.val_zero {k : ℕ} : (0 : MultiIndex m k).val = 0 :=
  (rfl)

/-- The indices in `MultiIndex m k` correspond to the finitely supported exponent vectors
`s : Fin m →₀ ℕ` of degree at most `k`, with the same entries. -/
noncomputable def MultiIndex.equivDegreeLE (m k : ℕ) :
    MultiIndex m k ≃ {s : Fin m →₀ ℕ // s.degree ≤ k} where
  toFun α := ⟨Finsupp.equivFunOnFinite.symm α.exponent, by
    simpa [Finsupp.degree_eq_sum] using α.property⟩
  invFun s := ⟨fun i ↦ ⟨s.val i, Nat.lt_succ_of_le ((Finsupp.le_degree i s.val).trans s.property)⟩,
    by simpa [Finsupp.degree_eq_sum] using s.property⟩
  left_inv α := by
    ext i
    simp
  right_inv s := by
    ext i
    simp

/-- The exponent vector attached to an index `α` has the entries of `α`. -/
@[simp]
theorem MultiIndex.equivDegreeLE_apply_coe {k : ℕ} (α : MultiIndex m k) (i : Fin m) :
    (equivDegreeLE m k α).val i = α.val i := by
  simp [equivDegreeLE]

/-- The index attached to an exponent vector `s` of degree at most `k` has the entries of `s`. -/
@[simp]
theorem MultiIndex.equivDegreeLE_symm_apply_coe {k : ℕ} (s : {s : Fin m →₀ ℕ // s.degree ≤ k})
    (i : Fin m) : (((equivDegreeLE m k).symm s).val i : ℕ) = s.val i := by
  simp [equivDegreeLE]

end TauCeti
