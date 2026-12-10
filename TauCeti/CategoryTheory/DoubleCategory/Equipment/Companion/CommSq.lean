/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Opposite
import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic

/-!
# Canonical cells induced by commutative squares on companions and conjoints

A commutative tight square `f₁ ≫ k = h ≫ f₂` induces a canonical cell `Companion.cellOfCommSq`
between any companion `C₁ : Companion f₁` and companion `C₂ : Companion f₂`, and dually a
canonical cell `Conjoint.cellOfCommSq` between conjoints `G₁ : Conjoint f₁` and
`G₂ : Conjoint f₂`. Each cell is uniquely characterized by either its unit or counit compatibility
law, restricts to `uniqueUpToIso.hom` on identity squares, respects vertical and horizontal
composition of squares, and slides along companions (or conjoints) for `h` and `k` to
`uniqueUpToIso.hom`.

## Main declarations

* `TauCeti.Companion.cellOfCommSq` and `TauCeti.Conjoint.cellOfCommSq`: canonical cells induced by
  a commutative tight square `f₁ ≫ k = h ≫ f₂`, with `@[simp]` unit/counit laws, uniqueness
  (`eq_cellOfCommSq_of_unit`, `eq_cellOfCommSq_of_counit`), identity (`cellOfCommSq_id`), vertical
  and horizontal pasting (`cellOfCommSq_vcomp`, `cellOfCommSq_hcomp`), and sliding compatibility
  (`slide_cellOfCommSq_eq_uniqueUpToIso_hom`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6, after Example 6.4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

/-! ### Cells induced by commutative squares on companions -/

namespace Companion

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Canonical cell between companions `C₁ : Companion f₁` and `C₂ : Companion f₂` induced by a
commutative tight square `f₁ ≫ k = h ≫ f₂`. -/
def cellOfCommSq {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (C₁ : Companion f₁) (C₂ : Companion f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) : Cell C₁.loose C₂.loose h k :=
  vcomp (vcomp (leftUnitorInv C₁.loose)
      (hcomp (vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl)
        (vcomp C₁.counit (unitCell k) sq (Category.id_comp k)))
      (Category.id_comp h) (Category.id_comp k))
    (rightUnitor C₂.loose) (Category.comp_id h) (Category.comp_id k)

/-- Vertically composing `C₁.unit` with `cellOfCommSq C₁ C₂ sq` factors through `C₂.unit`. -/
@[simp] theorem unit_vcomp_cellOfCommSq {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (C₁ : Companion f₁) (C₂ : Companion f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    vcomp C₁.unit (cellOfCommSq C₁ C₂ sq) (Category.id_comp h) sq =
      vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl := by
  -- Slide `C₁.unit` past `leftUnitorInv`, cancel `C₁.unit ≫ C₁.counit`, and reassociate unitors.
  unfold cellOfCommSq
  calc vcomp C₁.unit (vcomp (vcomp (leftUnitorInv C₁.loose) _ _ _) (rightUnitor C₂.loose) _ _)
        (Category.id_comp h) sq
      = vcomp (vcomp (vcomp (leftUnitorInv (looseId a₁)) (hcomp (unitCell (𝟙 a₁)) C₁.unit)
            (Category.id_comp _) (Category.id_comp _))
          (hcomp (vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl)
            (vcomp C₁.counit (unitCell k) sq (Category.id_comp k)))
          (Category.id_comp h) sq)
        (rightUnitor C₂.loose) (Category.comp_id h) (Category.comp_id (h ≫ f₂)) := by
          rw [← vcomp_vcomp_globular, ← vcomp_globular_vcomp,
            PseudoDoubleCategory.leftUnitorInv_naturality C₁.unit, globular_vcomp_vcomp]
    _ = vcomp (vcomp (leftUnitorInv (looseId a₁))
          (hcomp (vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl)
            (vcomp (unitCell h) (unitCell f₂) rfl rfl))
          (Category.id_comp h) (Category.id_comp (h ≫ f₂)))
        (rightUnitor C₂.loose) (Category.comp_id h) (Category.comp_id (h ≫ f₂)) := by
          rw [PseudoDoubleCategory.unitCell_id, globular_vcomp_vcomp,
            ← PseudoDoubleCategory.interchange (cellId (looseId a₁))
              (vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl)
              C₁.unit (vcomp C₁.counit (unitCell k) sq (Category.id_comp k))
              (Category.id_comp h) (Category.id_comp (h ≫ f₂)) sq,
            PseudoDoubleCategory.id_vcomp,
            ← PseudoDoubleCategory.vcomp_assoc C₁.unit C₁.counit (unitCell k)
              (hf₁₂ := Category.id_comp f₁) (hg₁₂ := Category.comp_id f₁)
              (hf₂₃ := sq) (hg₂₃ := Category.id_comp k),
            C₁.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp f₁ k sq,
            ← PseudoDoubleCategory.unitCell_comp h f₂ rfl]
    _ = vcomp (unitCell h)
          (vcomp (vcomp (leftUnitorInv (looseId a₂)) (hcomp C₂.unit (unitCell f₂))
              (Category.id_comp (𝟙 a₂)) (Category.id_comp f₂))
            (rightUnitor C₂.loose) (Category.comp_id (𝟙 a₂)) (Category.comp_id f₂))
          (Category.comp_id h) rfl := by
          rw [PseudoDoubleCategory.interchange (unitCell h) C₂.unit (unitCell h) (unitCell f₂)
              (Category.comp_id h) rfl rfl,
            ← globular_vcomp_vcomp, ← PseudoDoubleCategory.leftUnitorInv_naturality (unitCell h),
            PseudoDoubleCategory.vcomp_assoc (unitCell h) (leftUnitorInv (looseId a₂))
              (hcomp C₂.unit (unitCell f₂))
              (hf₁₂ := Category.comp_id h) (hg₁₂ := Category.comp_id h)
              (hf₂₃ := Category.id_comp (𝟙 a₂)) (hg₂₃ := Category.id_comp f₂)
              (hf := Category.comp_id h) (hg := rfl) (hf' := Category.comp_id h) (hg' := rfl),
            vcomp_vcomp_globular]
    _ = vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl := by
          rw [leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
            rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor]

/-- Vertically composing `cellOfCommSq C₁ C₂ sq` with `C₂.counit` factors through `C₁.counit`. -/
@[simp] theorem cellOfCommSq_vcomp_counit {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (C₁ : Companion f₁) (C₂ : Companion f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    vcomp (cellOfCommSq C₁ C₂ sq) C₂.counit sq.symm (Category.comp_id k) =
      vcomp C₁.counit (unitCell k) rfl (Category.id_comp k) := by
  -- Slide `C₂.counit` past `rightUnitor`, cancel `C₂.unit ≫ C₂.counit`, and reassociate unitors.
  unfold cellOfCommSq
  calc vcomp (vcomp (vcomp (leftUnitorInv C₁.loose) _ _ _) (rightUnitor C₂.loose) _ _) C₂.counit
        sq.symm (Category.comp_id k)
      = vcomp (leftUnitorInv C₁.loose)
          (vcomp (hcomp (vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl)
              (vcomp C₁.counit (unitCell k) sq (Category.id_comp k)))
            (vcomp (hcomp C₂.counit (unitCell (𝟙 b₂))) (rightUnitor (looseId b₂))
              (Category.comp_id _) (Category.comp_id _))
            sq.symm (Category.comp_id k))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [vcomp_globular_vcomp, ← PseudoDoubleCategory.rightUnitor_naturality C₂.counit,
            globular_vcomp_vcomp]
    _ = vcomp (leftUnitorInv C₁.loose)
          (vcomp (hcomp (vcomp (unitCell f₁) (unitCell k) rfl sq)
              (vcomp C₁.counit (unitCell k) sq (Category.id_comp k)))
            (rightUnitor (looseId b₂)) (Category.comp_id _) (Category.comp_id k))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [← vcomp_vcomp_globular,
            ← PseudoDoubleCategory.interchange (vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl)
              C₂.counit (vcomp C₁.counit (unitCell k) sq (Category.id_comp k)) (unitCell (𝟙 b₂))
              sq.symm (Category.comp_id (h ≫ f₂)) (Category.comp_id k),
            PseudoDoubleCategory.vcomp_assoc (unitCell h) C₂.unit C₂.counit
              (hf₁₂ := Category.comp_id h) (hg₁₂ := rfl)
              (hf₂₃ := Category.id_comp f₂) (hg₂₃ := Category.comp_id f₂),
            C₂.unit_vcomp_counit,
            ← PseudoDoubleCategory.cast_vcomp (unitCell h) (unitCell f₂) rfl rfl sq.symm rfl,
            PseudoDoubleCategory.unitCell_comp h f₂ rfl,
            ← PseudoDoubleCategory.unitCell_comp f₁ k sq,
            PseudoDoubleCategory.cast_vcomp (unitCell f₁) (unitCell k) sq sq sq.symm rfl,
            PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id]
    _ = vcomp C₁.counit
          (vcomp (leftUnitorInv (looseId b₁))
            (vcomp (hcomp (unitCell k) (unitCell k)) (rightUnitor (looseId b₂))
              (Category.comp_id k) (Category.comp_id k))
            (Category.id_comp k) (Category.id_comp k))
          rfl (Category.id_comp k) := by
          rw [PseudoDoubleCategory.interchange (unitCell f₁) (unitCell k) C₁.counit (unitCell k)
              rfl sq (Category.id_comp k),
            ← globular_vcomp_vcomp, ← globular_vcomp_vcomp,
            ← PseudoDoubleCategory.leftUnitorInv_naturality C₁.counit,
            vcomp_globular_vcomp, vcomp_vcomp_globular, globular_vcomp_vcomp]
    _ = vcomp C₁.counit (unitCell k) rfl (Category.id_comp k) := by
          rw [← globular_vcomp_vcomp, ← PseudoDoubleCategory.leftUnitorInv_naturality (unitCell k),
            vcomp_vcomp_globular, ← leftUnitor_looseId_eq_rightUnitor_looseId,
            PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]

/-- Uniqueness of `cellOfCommSq` from its unit compatibility law. -/
theorem eq_cellOfCommSq_of_unit {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (C₁ : Companion f₁) (C₂ : Companion f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) (α : Cell C₁.loose C₂.loose h k)
    (hv : vcomp C₁.unit α (Category.id_comp h) sq =
      vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl) :
    α = cellOfCommSq C₁ C₂ sq :=
  IsOpcartesianCell.vcomp_ext C₁.unit (Category.id_comp h) sq
    (hv.trans (unit_vcomp_cellOfCommSq C₁ C₂ sq).symm)

/-- Uniqueness of `cellOfCommSq` from its counit compatibility law. -/
theorem eq_cellOfCommSq_of_counit {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (C₁ : Companion f₁) (C₂ : Companion f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) (α : Cell C₁.loose C₂.loose h k)
    (hc : vcomp α C₂.counit sq.symm (Category.comp_id k) =
      vcomp C₁.counit (unitCell k) rfl (Category.id_comp k)) :
    α = cellOfCommSq C₁ C₂ sq :=
  IsCartesianCell.vcomp_ext C₂.counit sq.symm (Category.comp_id k)
    (hc.trans (cellOfCommSq_vcomp_counit C₁ C₂ sq).symm)

/-- On an identity commutative square, `cellOfCommSq` is the forward cell of the canonical
comparison isomorphism. -/
@[simp] theorem cellOfCommSq_id {a b : D} {f : a ⟶ b} (C₁ C₂ : Companion f)
    (sq : f ≫ 𝟙 b = 𝟙 a ≫ f := by simp) :
    cellOfCommSq C₁ C₂ sq = (C₁.uniqueUpToIso C₂).hom := by
  refine (eq_cellOfCommSq_of_unit C₁ C₂ sq (C₁.uniqueUpToIso C₂).hom (eq_of_heq ?_)).symm
  refine (PseudoDoubleCategory.vcomp_heq_vcomp C₁.unit (C₁.uniqueUpToIso C₂).hom
    (Category.id_comp (𝟙 a)) sq (Category.comp_id (𝟙 a)) (Category.comp_id f)).trans ?_
  rw [C₁.unit_vcomp_uniqueUpToIso_hom C₂]
  refine (heq_of_eq (by
    rw [PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp] :
      C₂.unit = vcomp (unitCell (𝟙 a)) C₂.unit
        (Category.comp_id (𝟙 a)) (Category.id_comp f))).trans ?_
  exact PseudoDoubleCategory.vcomp_heq_vcomp (unitCell (𝟙 a)) C₂.unit
    (Category.comp_id (𝟙 a)) (Category.id_comp f) (Category.comp_id (𝟙 a)) rfl

/-- Vertical composition of `cellOfCommSq` along vertically pasted commutative squares. -/
theorem cellOfCommSq_vcomp {a₁ b₁ a₂ b₂ a₃ b₃ : D}
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {f₃ : a₃ ⟶ b₃}
    (C₁ : Companion f₁) (C₂ : Companion f₂) (C₃ : Companion f₃)
    {h₁ : a₁ ⟶ a₂} {k₁ : b₁ ⟶ b₂} {h₂ : a₂ ⟶ a₃} {k₂ : b₂ ⟶ b₃}
    {h : a₁ ⟶ a₃} {k : b₁ ⟶ b₃} (hh : h₁ ≫ h₂ = h) (hk : k₁ ≫ k₂ = k)
    (sq₁ : f₁ ≫ k₁ = h₁ ≫ f₂) (sq₂ : f₂ ≫ k₂ = h₂ ≫ f₃) :
    vcomp (cellOfCommSq C₁ C₂ sq₁) (cellOfCommSq C₂ C₃ sq₂) hh hk =
      cellOfCommSq C₁ C₃ (by rw [← hk, ← Category.assoc, sq₁, Category.assoc, sq₂,
        ← Category.assoc, hh]) := by
  refine eq_cellOfCommSq_of_unit C₁ C₃ _ _ ?_
  calc vcomp C₁.unit (vcomp (cellOfCommSq C₁ C₂ sq₁) (cellOfCommSq C₂ C₃ sq₂) hh hk)
        (Category.id_comp h) _
      = vcomp (vcomp C₁.unit (cellOfCommSq C₁ C₂ sq₁) (Category.id_comp h₁) sq₁)
          (cellOfCommSq C₂ C₃ sq₂) hh (by rw [Category.assoc, sq₂, ← Category.assoc, hh]) :=
          (PseudoDoubleCategory.vcomp_assoc C₁.unit (cellOfCommSq C₁ C₂ sq₁)
            (cellOfCommSq C₂ C₃ sq₂) _ _ hh hk _ _ _ _).symm
    _ = vcomp (unitCell h₁) (vcomp C₂.unit (cellOfCommSq C₂ C₃ sq₂) (Category.id_comp h₂) sq₂)
          hh (by rw [← Category.assoc, hh]) := by
          rw [unit_vcomp_cellOfCommSq,
            PseudoDoubleCategory.vcomp_assoc (unitCell h₁) C₂.unit (cellOfCommSq C₂ C₃ sq₂)
              (hf₁₂ := Category.comp_id h₁) (hg₁₂ := rfl)
              (hf₂₃ := Category.id_comp h₂) (hg₂₃ := sq₂)
              (hf := hh) (hg := by rw [Category.assoc, sq₂, ← Category.assoc, hh])
              (hf' := hh) (hg' := by rw [← Category.assoc, hh])]
    _ = vcomp (unitCell h) C₃.unit (Category.comp_id h) rfl := by
          rw [unit_vcomp_cellOfCommSq,
            ← PseudoDoubleCategory.vcomp_assoc (unitCell h₁) (unitCell h₂) C₃.unit
              (hf₁₂ := hh) (hg₁₂ := hh) (hf₂₃ := Category.comp_id h₂) (hg₂₃ := rfl)
              (hf := Category.comp_id h) (hg := rfl)
              (hf' := hh) (hg' := by rw [← Category.assoc, hh]),
            PseudoDoubleCategory.unitCell_comp h₁ h₂ hh]

private theorem comp_unit_vcomp_hcomp_cellOfCommSq {a₁ b₁ c₁ a₂ b₂ c₂ : D}
    {f₁ : a₁ ⟶ b₁} {g₁ : b₁ ⟶ c₁} {f₂ : a₂ ⟶ b₂} {g₂ : b₂ ⟶ c₂}
    (C₁ : Companion f₁) (D₁ : Companion g₁) (C₂ : Companion f₂) (D₂ : Companion g₂)
    {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂} {l : c₁ ⟶ c₂}
    (sq₁ : f₁ ≫ k = h ≫ f₂) (sq₂ : g₁ ≫ l = k ≫ g₂) :
    vcomp (vcomp (vcomp C₁.unit (rightUnitorInv C₁.loose) (Category.comp_id _) (Category.comp_id _))
          (hcomp (cellId C₁.loose) D₁.unit) (Category.id_comp _) rfl)
        (hcomp (cellOfCommSq C₁ C₂ sq₁) (cellOfCommSq D₁ D₂ sq₂))
        (Category.id_comp h) (by rw [Category.assoc, sq₂, ← Category.assoc, sq₁, Category.assoc]) =
      vcomp (vcomp C₁.unit (cellOfCommSq C₁ C₂ sq₁) (Category.id_comp h) sq₁)
        (vcomp (rightUnitorInv C₂.loose) (hcomp (cellId C₂.loose) D₂.unit)
          (Category.id_comp _) rfl)
        (Category.comp_id h) (by simp) := by
  -- Interchange `D₁.unit` out of `hcomp`, cancel via `unit_vcomp_cellOfCommSq`, and pass
  -- `rightUnitorInv` across `cellOfCommSq`.
  calc _ = vcomp (vcomp C₁.unit (rightUnitorInv C₁.loose) (Category.comp_id _) (Category.comp_id _))
          (hcomp (cellOfCommSq C₁ C₂ sq₁) (vcomp (unitCell k) D₂.unit (Category.comp_id k) rfl))
          (Category.id_comp h) (by rw [← Category.assoc, sq₁, Category.assoc]) := by
          -- Slide `D₁.unit` past `cellOfCommSq D₁ D₂ sq₂` via interchange.
          rw [PseudoDoubleCategory.vcomp_assoc (vcomp C₁.unit (rightUnitorInv C₁.loose) _ _)
              (hcomp (cellId C₁.loose) D₁.unit)
              (hcomp (cellOfCommSq C₁ C₂ sq₁) (cellOfCommSq D₁ D₂ sq₂))
              (hf₁₂ := Category.id_comp _) (hg₁₂ := rfl)
              (hf₂₃ := Category.id_comp h) (hg₂₃ := sq₂)
              (hf := Category.id_comp h)
              (hg := by rw [Category.assoc, sq₂, ← Category.assoc, sq₁, Category.assoc])
              (hf' := Category.id_comp h) (hg' := by rw [← Category.assoc, sq₁, Category.assoc]),
            ← PseudoDoubleCategory.interchange (cellId C₁.loose) (cellOfCommSq C₁ C₂ sq₁)
              D₁.unit (cellOfCommSq D₁ D₂ sq₂) (Category.id_comp h) (Category.id_comp k) sq₂,
            PseudoDoubleCategory.id_vcomp, unit_vcomp_cellOfCommSq]
    _ = _ := by
          -- Split `unitCell k ≫ D₂.unit` and pull `rightUnitorInv` past `cellOfCommSq C₁ C₂ sq₁`.
          rw [← PseudoDoubleCategory.vcomp_id (cellOfCommSq C₁ C₂ sq₁),
            PseudoDoubleCategory.interchange (cellOfCommSq C₁ C₂ sq₁) (cellId C₂.loose)
              (unitCell k) D₂.unit (Category.comp_id h) (Category.comp_id k) rfl,
            PseudoDoubleCategory.vcomp_id,
            ← PseudoDoubleCategory.vcomp_assoc (vcomp C₁.unit (rightUnitorInv C₁.loose) _ _)
              (hcomp (cellOfCommSq C₁ C₂ sq₁) (unitCell k)) (hcomp (cellId C₂.loose) D₂.unit)
              (hf₁₂ := Category.id_comp h) (hg₁₂ := sq₁)
              (hf₂₃ := Category.comp_id h) (hg₂₃ := rfl)
              (hf := Category.comp_id h) (hg := Category.assoc h f₂ g₂)
              (hf' := Category.id_comp h) (hg' := by rw [← Category.assoc, sq₁, Category.assoc]),
            PseudoDoubleCategory.vcomp_assoc C₁.unit (rightUnitorInv C₁.loose)
              (hcomp (cellOfCommSq C₁ C₂ sq₁) (unitCell k))
              (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _)
              (hf₂₃ := Category.id_comp h) (hg₂₃ := Category.id_comp k),
            ← PseudoDoubleCategory.rightUnitorInv_naturality (cellOfCommSq C₁ C₂ sq₁),
            ← PseudoDoubleCategory.vcomp_assoc C₁.unit (cellOfCommSq C₁ C₂ sq₁)
              (rightUnitorInv C₂.loose)
              (hf₁₂ := Category.id_comp h) (hg₁₂ := sq₁)
              (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _),
            PseudoDoubleCategory.vcomp_assoc (vcomp C₁.unit (cellOfCommSq C₁ C₂ sq₁) _ _)
              (rightUnitorInv C₂.loose) (hcomp (cellId C₂.loose) D₂.unit)
              (hf₁₂ := Category.comp_id h) (hg₁₂ := Category.comp_id (h ≫ f₂))
              (hf₂₃ := Category.id_comp _) (hg₂₃ := rfl)
              (hf := Category.comp_id h) (hg := by simp)]

/-- Horizontal composition of `cellOfCommSq` along horizontally pasted commutative squares. -/
theorem cellOfCommSq_hcomp {a₁ b₁ c₁ a₂ b₂ c₂ : D}
    {f₁ : a₁ ⟶ b₁} {g₁ : b₁ ⟶ c₁} {f₂ : a₂ ⟶ b₂} {g₂ : b₂ ⟶ c₂}
    (C₁ : Companion f₁) (D₁ : Companion g₁) (C₂ : Companion f₂) (D₂ : Companion g₂)
    {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂} {l : c₁ ⟶ c₂}
    (sq₁ : f₁ ≫ k = h ≫ f₂) (sq₂ : g₁ ≫ l = k ≫ g₂) :
    hcomp (cellOfCommSq C₁ C₂ sq₁) (cellOfCommSq D₁ D₂ sq₂) =
      cellOfCommSq (C₁.comp D₁) (C₂.comp D₂)
        (by rw [Category.assoc, sq₂, ← Category.assoc, sq₁, Category.assoc]) := by
  refine eq_cellOfCommSq_of_unit (C₁.comp D₁) (C₂.comp D₂) _ _ ?_
  dsimp only [Companion.comp]
  rw [comp_unit_vcomp_hcomp_cellOfCommSq, unit_vcomp_cellOfCommSq,
    PseudoDoubleCategory.vcomp_assoc (unitCell h) C₂.unit
      (vcomp (rightUnitorInv C₂.loose) (hcomp (cellId C₂.loose) D₂.unit) _ _)
      (hf₁₂ := Category.comp_id h) (hg₁₂ := rfl)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := by simp)
      (hf := Category.comp_id h) (hg := by simp)
      (hf' := Category.comp_id h) (hg' := rfl),
    ← PseudoDoubleCategory.vcomp_assoc C₂.unit (rightUnitorInv C₂.loose)
      (hcomp (cellId C₂.loose) D₂.unit)
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.id_comp _) (hg₂₃ := rfl)]

private theorem slide_unit_vcomp_step {a₁ b₁ a₂ b₂ : D}
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (C₁ : Companion f₁) (C₂ : Companion f₂) (H : Companion h) (K : Companion k)
    (sq : f₁ ≫ k = h ≫ f₂) :
    vcomp (vcomp (vcomp C₁.unit (rightUnitorInv C₁.loose)
            (Category.comp_id _) (Category.comp_id _))
          (hcomp (cellId C₁.loose) K.unit) (Category.id_comp _) rfl |>.cast rfl sq)
        (vcomp (leftUnitorInv (C₁.loose ⊙ K.loose))
          (hcomp H.unit (vcomp (hcomp (cellOfCommSq C₁ C₂ sq) K.counit) (rightUnitor C₂.loose)
            (Category.comp_id h) (Category.comp_id _)))
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp (𝟙 a₁)) (Category.comp_id (h ≫ f₂)) =
      vcomp (leftUnitorInv (looseId a₁))
        (hcomp H.unit (vcomp C₁.unit (cellOfCommSq C₁ C₂ sq) (Category.id_comp h) sq))
        (Category.id_comp (𝟙 a₁)) (Category.id_comp (h ≫ f₂)) := by
  -- Stage 1: absorb cast, slide `(C₁.comp K).unit` past `leftUnitorInv`, and interchange with
  -- `H.unit`.
  rw [PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.vcomp_assoc _ (leftUnitorInv (C₁.loose ⊙ K.loose)) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _),
    PseudoDoubleCategory.leftUnitorInv_naturality, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a₁)) _ _
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _),
    ← PseudoDoubleCategory.interchange (cellId (looseId a₁)) H.unit _ _
      (Category.id_comp _) (Category.id_comp h) (Category.comp_id _),
    PseudoDoubleCategory.id_vcomp]
  -- Stage 2: interchange `cellId C₁.loose ⊙ K.unit` with `cellOfCommSq ⊙ K.counit` and cancel
  -- `K.unit ≫ K.counit = unitCell k`.
  rw [← PseudoDoubleCategory.vcomp_assoc _ (hcomp (cellOfCommSq C₁ C₂ sq) K.counit)
      (rightUnitor C₂.loose) (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.comp_id _),
    PseudoDoubleCategory.vcomp_assoc (vcomp C₁.unit (rightUnitorInv C₁.loose) _ _) _ _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := rfl)
      (hf₂₃ := Category.id_comp h) (hg₂₃ := Category.comp_id k),
    ← PseudoDoubleCategory.interchange (cellId C₁.loose) (cellOfCommSq C₁ C₂ sq)
      K.unit K.counit (Category.id_comp h) (Category.id_comp k) (Category.comp_id k),
    PseudoDoubleCategory.id_vcomp, K.unit_vcomp_counit]
  -- Stage 3: slide `rightUnitorInv` across `cellOfCommSq`, cancel `rightUnitorInv ≫ rightUnitor`,
  -- and absorb casts.
  rw [PseudoDoubleCategory.vcomp_assoc C₁.unit (rightUnitorInv C₁.loose) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.id_comp h) (hg₂₃ := Category.id_comp k),
    ← PseudoDoubleCategory.rightUnitorInv_naturality (cellOfCommSq C₁ C₂ sq),
    PseudoDoubleCategory.vcomp_assoc C₁.unit _ (rightUnitor C₂.loose)
      (hf₂₃ := Category.comp_id h) (hg₂₃ := Category.comp_id k),
    PseudoDoubleCategory.vcomp_assoc (cellOfCommSq C₁ C₂ sq) (rightUnitorInv C₂.loose)
      (rightUnitor C₂.loose) (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _),
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.cast_vcomp C₁.unit (cellOfCommSq C₁ C₂ sq)
      (Category.id_comp h) sq rfl sq.symm,
    PseudoDoubleCategory.hcomp_cast_right, PseudoDoubleCategory.vcomp_cast_right]

/-- Sliding `cellOfCommSq C₁ C₂ sq` along companions `H : Companion h` and `K : Companion k`
yields the forward cell of the canonical comparison isomorphism
`((C₁.comp K).cast sq).uniqueUpToIso (H.comp C₂)`. -/
theorem slide_cellOfCommSq_eq_uniqueUpToIso_hom {a₁ b₁ a₂ b₂ : D}
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (C₁ : Companion f₁) (C₂ : Companion f₂) (H : Companion h) (K : Companion k)
    (sq : f₁ ≫ k = h ≫ f₂) :
    vcomp (leftUnitorInv (C₁.loose ⊙ K.loose))
        (hcomp H.unit
          (vcomp (hcomp (cellOfCommSq C₁ C₂ sq) K.counit) (rightUnitor C₂.loose)
            (Category.comp_id h) (Category.comp_id _)))
        (Category.id_comp _) (Category.id_comp _) =
      (((C₁.comp K).cast sq).uniqueUpToIso (H.comp C₂)).hom := by
  -- Cancel `(C₁.comp K).unit` against `K.counit` via `slide_unit_vcomp_step`, collapse
  -- `C₁.unit ≫ cellOfCommSq`, and pull `leftUnitorInv` across `H.unit` to match `(H.comp C₂).unit`.
  refine Companion.eq_uniqueUpToIso_hom_of_unit ((C₁.comp K).cast sq) (H.comp C₂) _ ?_
  dsimp only [Companion.comp, Companion.cast]
  rw [slide_unit_vcomp_step, unit_vcomp_cellOfCommSq, ← PseudoDoubleCategory.vcomp_id H.unit,
    PseudoDoubleCategory.interchange H.unit (cellId H.loose) (unitCell h) C₂.unit
      (Category.comp_id _) (Category.comp_id _) rfl,
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a₁)) _ _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _),
    leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    ← PseudoDoubleCategory.rightUnitorInv_naturality H.unit, PseudoDoubleCategory.vcomp_id H.unit]

end

end Companion

/-! ### Cells induced by commutative squares on conjoints -/

namespace Conjoint

section

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- Canonical cell between conjoints `G₁ : Conjoint f₁` and `G₂ : Conjoint f₂` induced by a
commutative tight square `f₁ ≫ k = h ≫ f₂`. -/
def cellOfCommSq {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) : Cell G₁.loose G₂.loose k h :=
  (Companion.cellOfCommSq ((Companion.looseOpEquivConjoint f₁).symm G₁)
    ((Companion.looseOpEquivConjoint f₂).symm G₂)
    (h := LooseOp.lopHom h) (k := LooseOp.lopHom k) (congrArg LooseOp.lopHom sq)).unlop

/-- Vertically composing `G₁.unit` with `cellOfCommSq G₁ G₂ sq` factors through `G₂.unit`. -/
@[simp] theorem unit_vcomp_cellOfCommSq {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    vcomp G₁.unit (cellOfCommSq G₁ G₂ sq) sq (Category.id_comp h) =
      vcomp (unitCell h) G₂.unit rfl (Category.comp_id h) :=
  congrArg LooseOp.Cell.unlop (Companion.unit_vcomp_cellOfCommSq
    ((Companion.looseOpEquivConjoint f₁).symm G₁) ((Companion.looseOpEquivConjoint f₂).symm G₂)
    (h := LooseOp.lopHom h) (k := LooseOp.lopHom k) (congrArg LooseOp.lopHom sq))

/-- Vertically composing `cellOfCommSq G₁ G₂ sq` with `G₂.counit` factors through `G₁.counit`. -/
@[simp] theorem cellOfCommSq_vcomp_counit {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    vcomp (cellOfCommSq G₁ G₂ sq) G₂.counit (Category.comp_id k) sq.symm =
      vcomp G₁.counit (unitCell k) (Category.id_comp k) rfl :=
  congrArg LooseOp.Cell.unlop (Companion.cellOfCommSq_vcomp_counit
    ((Companion.looseOpEquivConjoint f₁).symm G₁) ((Companion.looseOpEquivConjoint f₂).symm G₂)
    (h := LooseOp.lopHom h) (k := LooseOp.lopHom k) (congrArg LooseOp.lopHom sq))

/-- Uniqueness of `cellOfCommSq` from its unit compatibility law. -/
theorem eq_cellOfCommSq_of_unit {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) (α : Cell G₁.loose G₂.loose k h)
    (hv : vcomp G₁.unit α sq (Category.id_comp h) =
      vcomp (unitCell h) G₂.unit rfl (Category.comp_id h)) :
    α = cellOfCommSq G₁ G₂ sq :=
  IsOpcartesianCell.vcomp_ext G₁.unit sq (Category.id_comp h)
    (hv.trans (unit_vcomp_cellOfCommSq G₁ G₂ sq).symm)

/-- Uniqueness of `cellOfCommSq` from its counit compatibility law. -/
theorem eq_cellOfCommSq_of_counit {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) (α : Cell G₁.loose G₂.loose k h)
    (hc : vcomp α G₂.counit (Category.comp_id k) sq.symm =
      vcomp G₁.counit (unitCell k) (Category.id_comp k) rfl) :
    α = cellOfCommSq G₁ G₂ sq :=
  IsCartesianCell.vcomp_ext G₂.counit (Category.comp_id k) sq.symm
    (hc.trans (cellOfCommSq_vcomp_counit G₁ G₂ sq).symm)

private theorem unlop_uniqueUpToIso_hom {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    (((Companion.looseOpEquivConjoint f).symm G₁).uniqueUpToIso
      ((Companion.looseOpEquivConjoint f).symm G₂)).hom.unlop =
      (G₁.uniqueUpToIso G₂).hom :=
  Conjoint.eq_uniqueUpToIso_hom_of_unit G₁ G₂ _
    (congrArg LooseOp.Cell.unlop
      (((Companion.looseOpEquivConjoint f).symm G₁).unit_vcomp_uniqueUpToIso_hom
        ((Companion.looseOpEquivConjoint f).symm G₂)))

/-- On an identity commutative square, `cellOfCommSq` is the forward cell of the canonical
comparison isomorphism. -/
@[simp] theorem cellOfCommSq_id {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f)
    (sq : f ≫ 𝟙 b = 𝟙 a ≫ f := by simp) :
    cellOfCommSq G₁ G₂ sq = (G₁.uniqueUpToIso G₂).hom := by
  have h := congrArg LooseOp.Cell.unlop (Companion.cellOfCommSq_id
    ((Companion.looseOpEquivConjoint f).symm G₁) ((Companion.looseOpEquivConjoint f).symm G₂)
    (congrArg LooseOp.lopHom sq))
  exact h.trans (unlop_uniqueUpToIso_hom G₁ G₂)

/-- Vertical composition of `cellOfCommSq` along vertically pasted commutative squares. -/
theorem cellOfCommSq_vcomp {a₁ b₁ a₂ b₂ a₃ b₃ : D}
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {f₃ : a₃ ⟶ b₃}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) (G₃ : Conjoint f₃)
    {h₁ : a₁ ⟶ a₂} {k₁ : b₁ ⟶ b₂} {h₂ : a₂ ⟶ a₃} {k₂ : b₂ ⟶ b₃}
    {h : a₁ ⟶ a₃} {k : b₁ ⟶ b₃} (hh : h₁ ≫ h₂ = h) (hk : k₁ ≫ k₂ = k)
    (sq₁ : f₁ ≫ k₁ = h₁ ≫ f₂) (sq₂ : f₂ ≫ k₂ = h₂ ≫ f₃) :
    vcomp (cellOfCommSq G₁ G₂ sq₁) (cellOfCommSq G₂ G₃ sq₂) hk hh =
      cellOfCommSq G₁ G₃ (by rw [← hk, ← Category.assoc, sq₁, Category.assoc, sq₂,
        ← Category.assoc, hh]) :=
  congrArg LooseOp.Cell.unlop (Companion.cellOfCommSq_vcomp
    ((Companion.looseOpEquivConjoint f₁).symm G₁)
    ((Companion.looseOpEquivConjoint f₂).symm G₂)
    ((Companion.looseOpEquivConjoint f₃).symm G₃)
    (h₁ := LooseOp.lopHom h₁) (k₁ := LooseOp.lopHom k₁)
    (h₂ := LooseOp.lopHom h₂) (k₂ := LooseOp.lopHom k₂)
    (h := LooseOp.lopHom h) (k := LooseOp.lopHom k)
    (congrArg LooseOp.lopHom hh) (congrArg LooseOp.lopHom hk)
    (congrArg LooseOp.lopHom sq₁) (congrArg LooseOp.lopHom sq₂))

/-- Horizontal composition of `cellOfCommSq` along horizontally pasted commutative squares. -/
theorem cellOfCommSq_hcomp {a₁ b₁ c₁ a₂ b₂ c₂ : D}
    {f₁ : a₁ ⟶ b₁} {g₁ : b₁ ⟶ c₁} {f₂ : a₂ ⟶ b₂} {g₂ : b₂ ⟶ c₂}
    (G₁ : Conjoint f₁) (H₁ : Conjoint g₁) (G₂ : Conjoint f₂) (H₂ : Conjoint g₂)
    {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂} {l : c₁ ⟶ c₂}
    (sq₁ : f₁ ≫ k = h ≫ f₂) (sq₂ : g₁ ≫ l = k ≫ g₂) :
    hcomp (cellOfCommSq H₁ H₂ sq₂) (cellOfCommSq G₁ G₂ sq₁) =
      cellOfCommSq (G₁.comp H₁) (G₂.comp H₂)
        (by rw [Category.assoc, sq₂, ← Category.assoc, sq₁, Category.assoc]) := by
  have hh := congrArg LooseOp.Cell.unlop (Companion.cellOfCommSq_hcomp
    ((Companion.looseOpEquivConjoint f₁).symm G₁) ((Companion.looseOpEquivConjoint g₁).symm H₁)
    ((Companion.looseOpEquivConjoint f₂).symm G₂) ((Companion.looseOpEquivConjoint g₂).symm H₂)
    (h := LooseOp.lopHom h) (k := LooseOp.lopHom k) (l := LooseOp.lopHom l)
    (congrArg LooseOp.lopHom sq₁) (congrArg LooseOp.lopHom sq₂))
  rw [LooseOp.unlop_hcomp] at hh
  refine hh.trans (eq_cellOfCommSq_of_unit (G₁.comp H₁) (G₂.comp H₂) _ _ ?_)
  exact congrArg LooseOp.Cell.unlop (Companion.unit_vcomp_cellOfCommSq
    (((Companion.looseOpEquivConjoint f₁).symm G₁).comp
      ((Companion.looseOpEquivConjoint g₁).symm H₁))
    (((Companion.looseOpEquivConjoint f₂).symm G₂).comp
      ((Companion.looseOpEquivConjoint g₂).symm H₂))
    (h := LooseOp.lopHom h) (k := LooseOp.lopHom l)
    (congrArg LooseOp.lopHom
      (by rw [Category.assoc, sq₂, ← Category.assoc, sq₁, Category.assoc] :
        (f₁ ≫ g₁) ≫ l = h ≫ (f₂ ≫ g₂))))

private theorem unlop_uniqueUpToIso_hom_of_eq {a b : D} {f : a ⟶ b}
    {C₁ C₂ : Companion (LooseOp.lopHom f)} {G₁ G₂ : Conjoint f}
    (h₁ : C₁ = (Companion.looseOpEquivConjoint f).symm G₁)
    (h₂ : C₂ = (Companion.looseOpEquivConjoint f).symm G₂) :
    HEq (C₁.uniqueUpToIso C₂).hom.unlop (G₁.uniqueUpToIso G₂).hom := by
  subst h₁ h₂
  exact heq_of_eq (unlop_uniqueUpToIso_hom G₁ G₂)

private theorem looseOpEquivConjoint_symm_cast {a b : D} {f g : a ⟶ b} (G : Conjoint f)
    (h : f = g) :
    ((Companion.looseOpEquivConjoint f).symm G).cast (congrArg LooseOp.lopHom h) =
      (Companion.looseOpEquivConjoint g).symm (G.cast h) := by
  subst h
  simp

/-- Sliding `cellOfCommSq G₁ G₂ sq` along conjoints `H : Conjoint h` and `K : Conjoint k`
yields the forward cell of the canonical comparison isomorphism
`((G₁.comp K).cast sq).uniqueUpToIso (H.comp G₂)`. -/
theorem slide_cellOfCommSq_eq_uniqueUpToIso_hom {a₁ b₁ a₂ b₂ : D}
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) (H : Conjoint h) (K : Conjoint k)
    (sq : f₁ ≫ k = h ≫ f₂) :
    vcomp (rightUnitorInv (K.loose ⊙ G₁.loose))
        (hcomp
          (vcomp (hcomp K.counit (cellOfCommSq G₁ G₂ sq)) (leftUnitor G₂.loose)
            (Category.comp_id _) (Category.comp_id h))
          H.unit)
        (Category.id_comp _) (Category.id_comp _) =
      (((G₁.comp K).cast sq).uniqueUpToIso (H.comp G₂)).hom := by
  have hsq : LooseOp.lopHom f₁ ≫ LooseOp.lopHom k = LooseOp.lopHom h ≫ LooseOp.lopHom f₂ :=
    congrArg LooseOp.lopHom sq
  have hslide := congrArg LooseOp.Cell.unlop (Companion.slide_cellOfCommSq_eq_uniqueUpToIso_hom
    ((Companion.looseOpEquivConjoint f₁).symm G₁) ((Companion.looseOpEquivConjoint f₂).symm G₂)
    ((Companion.looseOpEquivConjoint h).symm H) ((Companion.looseOpEquivConjoint k).symm K) hsq)
  rw [LooseOp.unlop_vcomp, LooseOp.unlop_leftUnitorInv, LooseOp.unlop_hcomp,
    LooseOp.unlop_vcomp, LooseOp.unlop_hcomp, LooseOp.unlop_rightUnitor,
    Companion.looseOpEquivConjoint_symm_unit, Companion.looseOpEquivConjoint_symm_counit]
    at hslide
  have hcomp : ((Companion.looseOpEquivConjoint f₁).symm G₁).comp
      ((Companion.looseOpEquivConjoint k).symm K) =
      (Companion.looseOpEquivConjoint (f₁ ≫ k)).symm (G₁.comp K) :=
    Companion.ext_of_unit rfl HEq.rfl
  refine hslide.trans (eq_of_heq (unlop_uniqueUpToIso_hom_of_eq (G₁ := (G₁.comp K).cast sq)
    (G₂ := H.comp G₂)
    ((congrArg (fun C => C.cast hsq) hcomp).trans (looseOpEquivConjoint_symm_cast (G₁.comp K) sq))
    (Companion.ext_of_unit rfl HEq.rfl)))

end

end Conjoint

end TauCeti
