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

end Finsupp
