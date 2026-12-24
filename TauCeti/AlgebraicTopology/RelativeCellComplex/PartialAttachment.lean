/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.RelativeCellComplex.AttachCells

/-!
# Attaching some of the cells first

Let `c : AttachCells g f` present `f : X₁ ⟶ X₂` as an attachment of cells, and let `S` be a set of
cells of `c`. Attaching to `X₁` only the cells in `S` gives an object `Q` with a map
`f₁ : X₁ ⟶ Q`, and `X₂` is obtained from `Q` by attaching the remaining cells
(`HomotopicalAlgebra.AttachCells.isPushout_desc_compl`). Thus `f` factors as `X₁ ⟶ Q ⟶ X₂`, where
the first map attaches the cells in `S` and the second map attaches the others. With `S` finite,
this reduces statements about finitely many cells of an arbitrary attachment to attachments of
finitely many cells.

## References

* M. Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, American Mathematical
  Society, 1999, Section 2.1.
-/

public section

open CategoryTheory Limits

universe w t v u

namespace HomotopicalAlgebra.AttachCells

variable {C : Type u} [Category.{v} C] {α : Type t} {A B : α → C} {g : ∀ a, A a ⟶ B a}
  {X₁ X₂ Q : C} {f : X₁ ⟶ X₂} (c : AttachCells.{w} g f) (S : Set c.ι)
  [HasCoproduct fun k : S ↦ A (c.π k)] [HasCoproduct fun k : S ↦ B (c.π k)]

/-- The attaching map of a cell, followed by the map `f` which attaches all cells, is the boundary
of the cell followed by the inclusion of the cell. -/
@[reassoc]
lemma inj_g₁_comp (i : c.ι) : c.cofan₁.inj i ≫ c.g₁ ≫ f = g (c.π i) ≫ c.cell i := by
  rw [c.isPushout.w, c.hm_assoc, cell_def]

/-- The attaching maps of the cells in `S` are compatible with the inclusions of these cells. -/
lemma sigmaDesc_inj_g₁_comp :
    Sigma.desc (fun k : S ↦ c.cofan₁.inj k ≫ c.g₁) ≫ f =
      Limits.Sigma.map (fun k : S ↦ g (c.π k)) ≫ Sigma.desc fun k : S ↦ c.cell k :=
  Sigma.hom_ext _ _ fun k ↦ by simp [inj_g₁_comp]

variable [HasCoproduct fun k : (Sᶜ : Set c.ι) ↦ A (c.π k)]
  [HasCoproduct fun k : (Sᶜ : Set c.ι) ↦ B (c.π k)]

/-- **Cells can be attached in two steps**: if `Q` is obtained from `X₁` by attaching the cells of
`c` in a set `S`, then `X₂` is obtained from `Q` by attaching the cells of `c` outside `S`. -/
theorem isPushout_desc_compl {f₁ : X₁ ⟶ Q} {t : (∐ fun k : S ↦ B (c.π k)) ⟶ Q}
    (sq : IsPushout (Sigma.desc fun k : S ↦ c.cofan₁.inj k ≫ c.g₁)
      (Limits.Sigma.map fun k : S ↦ g (c.π k)) f₁ t) :
    IsPushout (Sigma.desc fun k : (Sᶜ : Set c.ι) ↦ c.cofan₁.inj k ≫ c.g₁ ≫ f₁)
      (Limits.Sigma.map fun k : (Sᶜ : Set c.ι) ↦ g (c.π k))
      (sq.desc f (Sigma.desc fun k : S ↦ c.cell k) (c.sigmaDesc_inj_g₁_comp S))
      (Sigma.desc fun k : (Sᶜ : Set c.ι) ↦ c.cell k) := by
  classical
  refine ⟨⟨Sigma.hom_ext _ _ fun k ↦ by simp [inj_g₁_comp]⟩,
    ⟨PushoutCocone.IsColimit.mk _
      (fun s ↦ c.isPushout.desc (f₁ ≫ s.inl) (Cofan.IsColimit.desc c.isColimit₂ fun i ↦
        if hi : i ∈ S then Sigma.ι (fun k : S ↦ B (c.π k)) ⟨i, hi⟩ ≫ t ≫ s.inl
        else Sigma.ι (fun k : (Sᶜ : Set c.ι) ↦ B (c.π k)) ⟨i, hi⟩ ≫ s.inr) ?_)
      (fun s ↦ ?_) (fun s ↦ ?_) (fun s l hl₁ hl₂ ↦ ?_)⟩⟩
  · refine Cofan.IsColimit.hom_ext c.isColimit₁ _ _ fun i ↦ ?_
    by_cases hi : i ∈ S
    · have := Sigma.ι _ ⟨i, hi⟩ ≫= sq.w =≫ s.inl
      simpa [hi] using this
    · have := Sigma.ι _ ⟨i, hi⟩ ≫= s.condition
      simpa [hi] using this
  · apply sq.hom_ext
    · simp
    · refine Sigma.hom_ext _ _ fun k ↦ ?_
      simp [cell_def]
  · refine Sigma.hom_ext _ _ fun k ↦ ?_
    have : k.val ∉ S := k.property
    simp [cell_def, this]
  · refine c.hom_ext (by simp [← hl₁]) fun i ↦ ?_
    by_cases hi : i ∈ S
    · simp [cell_def, hi, ← hl₁]
    · simp [cell_def, hi, ← hl₂]

end HomotopicalAlgebra.AttachCells
