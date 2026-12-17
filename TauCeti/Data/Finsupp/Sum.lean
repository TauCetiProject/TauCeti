/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic

/-!
# Finitely supported functions on disjoint unions

`Finsupp.sumElim_inj` characterizes equality of finitely supported functions obtained by
joining functions on two disjoint domains, and `Finsupp.mapDomain_inl_eq_mapDomain_inr_iff`
says that pushforwards into the two summands agree only when both vanish.
`Finsupp.mapDomain_inl_eq_sumElim` and `Finsupp.mapDomain_inr_eq_sumElim` write the pushforward
into one summand as a join with zero, and `Finsupp.eq_mapDomain_inl_iff` and
`Finsupp.eq_mapDomain_inr_iff` characterize such pushforwards by their values.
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

section MapDomain

variable {α β M : Type*} [AddCommMonoid M]

/-- Pushing forward into the left summand of a disjoint union is joining with zero. -/
theorem mapDomain_inl_eq_sumElim (a : α →₀ M) :
    a.mapDomain Sum.inl = a.sumElim (0 : β →₀ M) := by
  simp [sumElim_eq_add]

/-- Pushing forward into the right summand of a disjoint union is joining zero with it. -/
theorem mapDomain_inr_eq_sumElim (b : β →₀ M) :
    b.mapDomain Sum.inr = (0 : α →₀ M).sumElim b := by
  simp [sumElim_eq_add]

/-- A finitely supported function on `α ⊕ β` is the pushforward of `a` into the left summand
exactly when it agrees with `a` on the left and vanishes on the right. -/
theorem eq_mapDomain_inl_iff {l : α ⊕ β →₀ M} {a : α →₀ M} :
    l = a.mapDomain Sum.inl ↔ (∀ u, l (Sum.inl u) = a u) ∧ ∀ v, l (Sum.inr v) = 0 := by
  simp [mapDomain_inl_eq_sumElim, Finsupp.ext_iff, Sum.forall]

/-- A finitely supported function on `α ⊕ β` is the pushforward of `b` into the right summand
exactly when it vanishes on the left and agrees with `b` on the right. -/
theorem eq_mapDomain_inr_iff {l : α ⊕ β →₀ M} {b : β →₀ M} :
    l = b.mapDomain Sum.inr ↔ (∀ u, l (Sum.inl u) = 0) ∧ ∀ v, l (Sum.inr v) = b v := by
  simp [mapDomain_inr_eq_sumElim, Finsupp.ext_iff, Sum.forall]

/-- Pushforwards into the two summands of a disjoint union agree only when both vanish. -/
theorem mapDomain_inl_eq_mapDomain_inr_iff {a : α →₀ M} {b : β →₀ M} :
    a.mapDomain Sum.inl = b.mapDomain Sum.inr ↔ a = 0 ∧ b = 0 := by
  rw [mapDomain_inl_eq_sumElim, mapDomain_inr_eq_sumElim, sumElim_inj,
    eq_comm (a := (0 : β →₀ M))]

end MapDomain

end Finsupp
