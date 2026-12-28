/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Logic.Equiv.Basic

/-!
# Transporting dependent functions along composite equivalences

`Equiv.piCongrLeft P e : (∀ a, P (e a)) ≃ ∀ b, P b` transports dependent functions along an
equivalence `e : α ≃ β` of the index types. Transporting along `e₁ : α ≃ β` and then along
`e₂ : β ≃ γ` is transporting along the composite `e₁.trans e₂` (`Equiv.piCongrLeft_trans`), so
relabelling the factors of a product along two bijections in turn is relabelling them along the
composite bijection. For non-dependent functions, transporting along `e` with `Equiv.arrowCongr`,
leaving the codomain fixed, is precomposition with `e.symm` (`Equiv.arrowCongr_refl_right_apply`).

If `Sum.elim e f : α ⊕ β → γ` is bijective, a family indexed by `α` with values in `P (e i)`
and a family indexed by `β` with values in `P (f j)` combine into one dependent family on `γ`,
`Function.Bijective.sumElimCases`. Its value at `e i` is the first family at `i`, its value at
`f j` is the second at `j` (`Function.Bijective.sumElimCases_left`,
`Function.Bijective.sumElimCases_right`), and a family on `γ` is this combination exactly when its
values at `e i` and `f j` agree with the two families
(`Function.Bijective.eq_sumElimCases_iff`). For example, the steps of a refined flag combine
the retained steps and the inserted steps in this way.

## Source

`Function.Bijective.sumElimCases` is adapted from the merging of retained and inserted steps in
Richard Eager's unpublished Lean formalization of Grassmannians
(`Grassmannians.Refinement.GapShape`).
-/

public section

namespace Equiv

/-- Transporting dependent functions along `e₁ : α ≃ β` and then along `e₂ : β ≃ γ` is
transporting them along the composite `e₁.trans e₂`. -/
theorem piCongrLeft_trans {α β γ : Sort*} (P : γ → Sort*) (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (piCongrLeft (fun b ↦ P (e₂ b)) e₁).trans (piCongrLeft P e₂) =
      piCongrLeft P (e₁.trans e₂) :=
  symm_bijective.injective <| Equiv.ext fun _ ↦ funext fun _ ↦ (rfl)

/-- Transporting functions along an equivalence `e : α ≃ β` of their domains, leaving the codomain
fixed, is precomposition with `e.symm`. -/
theorem arrowCongr_refl_right_apply {α β γ : Sort*} (e : α ≃ β) (f : α → γ) :
    e.arrowCongr (Equiv.refl γ) f = f ∘ e.symm :=
  rfl

end Equiv

namespace Function.Bijective

variable {α β γ : Type*} {e : α → γ} {f : β → γ} (h : Bijective (Sum.elim e f))
  (P : γ → Type*) (L : ∀ i, P (e i)) (R : ∀ j, P (f j))

/-- Combine a family on `α` and a family on `β` into a dependent family on `γ` along the
bijection `Sum.elim e f`: the value at `e i` is `L i` and the value at `f j` is `R j`. This is
`Equiv.piCongrLeft` along `Equiv.ofBijective (Sum.elim e f) h`. -/
noncomputable def sumElimCases : ∀ k, P k :=
  -- `Equiv.ofBijective_apply` and `Sum.elim_inl` are `rfl`, so the index `σ (.inl i)` is `e i`
  -- and `σ (.inr j)` is `f j` by definition. This is how `L` and `R` fit the family below.
  let σ := Equiv.ofBijective (Sum.elim e f) h
  Equiv.piCongrLeft P σ ((Equiv.sumPiEquivProdPi (fun x ↦ P (σ x))).symm (L, R))

/-- The combined family takes the value `L i` at `e i`. -/
@[simp] theorem sumElimCases_left (i : α) : h.sumElimCases P L R (e i) = L i :=
  -- The index `Equiv.ofBijective (Sum.elim e f) h (.inl i)` of this lemma is `e i` by
  -- `Equiv.ofBijective_apply` and `Sum.elim_inl`, both `rfl`.
  Equiv.piCongrLeft_sumInl P (Equiv.ofBijective _ h) L R i

/-- The combined family takes the value `R j` at `f j`. -/
@[simp] theorem sumElimCases_right (j : β) : h.sumElimCases P L R (f j) = R j :=
  -- As in `sumElimCases_left`, the index of this lemma is `f j` by `Sum.elim_inr`.
  Equiv.piCongrLeft_sumInr P (Equiv.ofBijective _ h) L R j

/-- A family on `γ` is the combination of `L` and `R` exactly when it agrees with `L` at each
`e i` and with `R` at each `f j`. -/
theorem eq_sumElimCases_iff (F : ∀ k, P k) :
    F = h.sumElimCases P L R ↔ (∀ i, F (e i) = L i) ∧ ∀ j, F (f j) = R j := by
  refine ⟨?_, fun ⟨hL, hR⟩ ↦ funext fun k ↦ ?_⟩
  · rintro rfl
    exact ⟨sumElimCases_left h P L R, sumElimCases_right h P L R⟩
  obtain ⟨i | j, rfl⟩ := h.2 k
  · rw [Sum.elim_inl, hL, sumElimCases_left]
  · rw [Sum.elim_inr, hR, sumElimCases_right]

/-- Combining the values of a family at the points `e i` and `f j` recovers the family. -/
@[simp] theorem sumElimCases_eta (F : ∀ k, P k) :
    h.sumElimCases P (fun i ↦ F (e i)) (fun j ↦ F (f j)) = F :=
  ((eq_sumElimCases_iff h P _ _ F).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩).symm

end Function.Bijective
