/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Order.Sum.Order

/-!
# Finitely supported functions on disjoint unions

`Finsupp.sumElim_inj` characterizes equality of finitely supported functions obtained by
joining functions on two disjoint domains, and `Finsupp.mapDomain_inl_eq_mapDomain_inr_iff`
says that pushforwards into the two summands agree only when both vanish.
`Finsupp.sumLexFinsuppEquivProdFinsupp` splits a finitely supported function on the ordered sum
`α ⊕ₗ β` into its two halves.
-/

public section

namespace Finsupp

/-- Joining finitely supported functions on disjoint domains is injective in both arguments. -/
@[simp]
theorem sumElim_inj {α β γ : Type*} [Zero γ] {a a' : α →₀ γ} {b b' : β →₀ γ} :
    a.sumElim b = a'.sumElim b' ↔ a = a' ∧ b = b' := by
  simpa only [sumFinsuppEquivProdFinsupp_symm_apply] using
    (sumFinsuppEquivProdFinsupp.symm.injective.eq_iff
      (a := (a, b)) (b := (a', b'))).trans Prod.ext_iff

/-- Pushforwards into the two summands of a disjoint union agree only when both vanish. -/
theorem mapDomain_inl_eq_mapDomain_inr_iff {α β M : Type*} [AddCommMonoid M] {a : α →₀ M}
    {b : β →₀ M} : a.mapDomain Sum.inl = b.mapDomain Sum.inr ↔ a = 0 ∧ b = 0 := by
  have ha : a.mapDomain Sum.inl = a.sumElim (0 : β →₀ M) := by simp [sumElim_eq_add]
  have hb : b.mapDomain (Sum.inr (α := α)) = (0 : α →₀ M).sumElim b := by simp [sumElim_eq_add]
  rw [ha, hb, sumElim_inj, eq_comm (a := (0 : β →₀ M))]

/-- A finitely supported function on the ordered sum `α ⊕ₗ β` is a pair of finitely supported
functions on `α` and on `β`: `Finsupp.sumFinsuppEquivProdFinsupp` transported along `ofLex`. -/
noncomputable def sumLexFinsuppEquivProdFinsupp {α β γ : Type*} [Zero γ] :
    (α ⊕ₗ β →₀ γ) ≃ (α →₀ γ) × (β →₀ γ) :=
  (equivCongrLeft ofLex).trans sumFinsuppEquivProdFinsupp

/-- The function on `α ⊕ₗ β` with halves `f` and `g` is the sum of their pushforwards along the
two inclusions. -/
@[simp]
theorem sumLexFinsuppEquivProdFinsupp_symm_apply {α β M : Type*} [AddCommMonoid M]
    (fg : (α →₀ M) × (β →₀ M)) :
    sumLexFinsuppEquivProdFinsupp.symm fg =
      fg.1.mapDomain (toLex ∘ Sum.inl) + fg.2.mapDomain (toLex ∘ Sum.inr) := by
  rw [sumLexFinsuppEquivProdFinsupp, Equiv.symm_trans_apply, equivCongrLeft_symm,
    equivCongrLeft_apply, sumFinsuppEquivProdFinsupp_symm_apply, equivMapDomain_eq_mapDomain,
    sumElim_eq_add, mapDomain_add, ← mapDomain_comp, ← mapDomain_comp, ofLex_symm_eq]

/-- The function on `α ⊕ₗ β` with halves `f` and `g` agrees with `f` on `α`. -/
theorem sumLexFinsuppEquivProdFinsupp_symm_toLex_inl {α β γ : Type*} [Zero γ]
    (fg : (α →₀ γ) × (β →₀ γ)) (x : α) :
    sumLexFinsuppEquivProdFinsupp.symm fg (toLex (Sum.inl x)) = fg.1 x := by
  rw [sumLexFinsuppEquivProdFinsupp, Equiv.symm_trans_apply, equivCongrLeft_symm,
    equivCongrLeft_apply, equivMapDomain_apply, Equiv.symm_symm, ofLex_toLex,
    sumFinsuppEquivProdFinsupp_symm_inl]

/-- The function on `α ⊕ₗ β` with halves `f` and `g` agrees with `g` on `β`. -/
theorem sumLexFinsuppEquivProdFinsupp_symm_toLex_inr {α β γ : Type*} [Zero γ]
    (fg : (α →₀ γ) × (β →₀ γ)) (y : β) :
    sumLexFinsuppEquivProdFinsupp.symm fg (toLex (Sum.inr y)) = fg.2 y := by
  rw [sumLexFinsuppEquivProdFinsupp, Equiv.symm_trans_apply, equivCongrLeft_symm,
    equivCongrLeft_apply, equivMapDomain_apply, Equiv.symm_symm, ofLex_toLex,
    sumFinsuppEquivProdFinsupp_symm_inr]

end Finsupp
