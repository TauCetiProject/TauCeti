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
`Finsupp.mapDomain_inl_eq_sumElim` and `Finsupp.mapDomain_inr_eq_sumElim` write the pushforward
into one summand as a join with zero, and `Finsupp.eq_mapDomain_inl_iff` and
`Finsupp.eq_mapDomain_inr_iff` characterize such pushforwards by their values.
`Finsupp.mapDomain_sumMap_sumElim` computes the pushforward of a join along `Sum.map f g`, and
`Finsupp.embDomain_sumMap_sumElim` its extension by zero along `Function.Embedding.sumMap f g`.
`Finsupp.sumLexFinsuppEquivProdFinsupp` splits a finitely supported function on the ordered sum
`α ⊕ₗ β` into its two halves, the restrictions to `α` and to `β`
(`Finsupp.fst_sumLexFinsuppEquivProdFinsupp`, `Finsupp.snd_sumLexFinsuppEquivProdFinsupp`).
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

/-- Extending by zero along `f.sumMap g` extends each half of a join along its own embedding. -/
@[simp]
theorem embDomain_sumMap_sumElim {α β α' β' γ : Type*} [Zero γ] (f : α ↪ α') (g : β ↪ β')
    (a : α →₀ γ) (b : β →₀ γ) :
    (a.sumElim b).embDomain (f.sumMap g) = (a.embDomain f).sumElim (b.embDomain g) := by
  ext (x | x)
  · by_cases hx : x ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hx
      simpa using embDomain_apply_self (f.sumMap g) (a.sumElim b) (Sum.inl i)
    · simp_all [embDomain_of_notMem_range]
  · by_cases hx : x ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hx
      simpa using embDomain_apply_self (f.sumMap g) (a.sumElim b) (Sum.inr j)
    · simp_all [embDomain_of_notMem_range]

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

/-- Pushing forward along `Sum.map f g` pushes each half of a join forward along its own map. -/
@[simp]
theorem mapDomain_sumMap_sumElim {α' β' : Type*} (f : α → α') (g : β → β') (a : α →₀ M)
    (b : β →₀ M) :
    (a.sumElim b).mapDomain (Sum.map f g) = (a.mapDomain f).sumElim (b.mapDomain g) := by
  simp [sumElim_eq_add, mapDomain_add, ← mapDomain_comp, Function.comp_def]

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

/-- A finitely supported function on the ordered sum `α ⊕ₗ β` is a pair of finitely supported
functions on `α` and on `β`: `Finsupp.sumFinsuppEquivProdFinsupp` transported along `ofLex`. -/
noncomputable def sumLexFinsuppEquivProdFinsupp {α β γ : Type*} [Zero γ] :
    (α ⊕ₗ β →₀ γ) ≃ (α →₀ γ) × (β →₀ γ) :=
  (equivCongrLeft ofLex).trans sumFinsuppEquivProdFinsupp

/-- The first half of a function on `α ⊕ₗ β` is its restriction to `α`. -/
@[simp]
theorem fst_sumLexFinsuppEquivProdFinsupp {α β γ : Type*} [Zero γ] (f : α ⊕ₗ β →₀ γ) (x : α) :
    (sumLexFinsuppEquivProdFinsupp f).1 x = f (toLex (Sum.inl x)) := by
  rw [sumLexFinsuppEquivProdFinsupp, Equiv.trans_apply, fst_sumFinsuppEquivProdFinsupp,
    equivCongrLeft_apply, equivMapDomain_apply, ofLex_symm_eq]

/-- The second half of a function on `α ⊕ₗ β` is its restriction to `β`. -/
@[simp]
theorem snd_sumLexFinsuppEquivProdFinsupp {α β γ : Type*} [Zero γ] (f : α ⊕ₗ β →₀ γ) (y : β) :
    (sumLexFinsuppEquivProdFinsupp f).2 y = f (toLex (Sum.inr y)) := by
  rw [sumLexFinsuppEquivProdFinsupp, Equiv.trans_apply, snd_sumFinsuppEquivProdFinsupp,
    equivCongrLeft_apply, equivMapDomain_apply, ofLex_symm_eq]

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
