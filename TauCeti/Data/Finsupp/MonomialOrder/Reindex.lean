/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.MonomialOrder

/-!
# Relabelling the variables of a monomial order

A bijection `e : σ ≃ τ` carries a monomial order `m` on the exponents of the variables `σ` to a
monomial order `MonomialOrder.reindex m e` on the exponents of the variables `τ`. Constructions
which need numbered variables, such as `MonomialOrder.insertNth`, apply in this way to any finite
type of variables.

The comparison `MonomialOrder.le_iff_mapDomain_le_reindex` has the form of the hypothesis of
`MonomialOrder.degree_rename`, `MonomialOrder.leadingTerm_rename` and
`MonomialOrder.IsGroebnerBasis.comap_rename`.
-/

public section

open scoped MonomialOrder

namespace MonomialOrder

variable {σ τ : Type*}

/-- The monomial order on the variables `τ` obtained from the monomial order `m` on `σ` by
relabelling the variables along `e : σ ≃ τ`. -/
noncomputable def reindex (m : MonomialOrder σ) (e : σ ≃ τ) : MonomialOrder τ where
  syn := m.syn
  toSyn := (Finsupp.domCongr e.symm).trans m.toSyn
  toSyn_monotone _ _ h := m.toSyn_monotone fun s ↦ h (e s)

variable (m : MonomialOrder σ) (e : σ ≃ τ)

/-- The weak comparison in `MonomialOrder.reindex`. -/
theorem reindex_le_iff {a b : τ →₀ ℕ} :
    a ≼[m.reindex e] b ↔ a.mapDomain e.symm ≼[m] b.mapDomain e.symm := by
  rw [← Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.equivMapDomain_eq_mapDomain]
  exact Iff.rfl

/-- The strict comparison in `MonomialOrder.reindex`. -/
theorem reindex_lt_iff {a b : τ →₀ ℕ} :
    a ≺[m.reindex e] b ↔ a.mapDomain e.symm ≺[m] b.mapDomain e.symm := by
  rw [← Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.equivMapDomain_eq_mapDomain]
  exact Iff.rfl

/-- Relabelling the variables along `e` carries the order `m` to `m.reindex e`. -/
theorem le_iff_mapDomain_le_reindex (a b : σ →₀ ℕ) :
    a ≼[m] b ↔ a.mapDomain e ≼[m.reindex e] b.mapDomain e := by
  simp [reindex_le_iff, ← Finsupp.mapDomain_comp]

end MonomialOrder
