/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp

/-!
# Canonical cells induced by commutative squares on companions and conjoints

A commutative tight square `f₁ ≫ k = h ≫ f₂` induces a canonical cell `Companion.cellOfCommSq`
between any companion `C₁ : Companion f₁` and companion `C₂ : Companion f₂`, and dually a
canonical cell `Conjoint.cellOfCommSq` between conjoints `G₁ : Conjoint f₁` and
`G₂ : Conjoint f₂`. Each cell is uniquely characterized by either its unit or counit compatibility
law, restricts to `uniqueUpToIso.hom` on identity squares, respects vertical composition of
squares, and slides along companions (or conjoints) for `h` and `k` to `uniqueUpToIso.hom`.

## Main declarations

* `TauCeti.Companion.cellOfCommSq` and `TauCeti.Conjoint.cellOfCommSq`: canonical cells induced by
  a commutative tight square `f₁ ≫ k = h ≫ f₂`, with `@[simp]` unit/counit laws, uniqueness
  (`eq_cellOfCommSq_of_unit`, `eq_cellOfCommSq_of_counit`), identity (`cellOfCommSq_id`), vertical
  pasting (`cellOfCommSq_vcomp`), and sliding compatibility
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
    α = cellOfCommSq C₁ C₂ sq := by
  refine C₁.eq_of_unit_vcomp_eq ?_
  calc vcomp C₁.unit α (Category.id_comp h) rfl
      = (vcomp C₁.unit α (Category.id_comp h) sq).cast rfl sq.symm := by rw [cast_vcomp]
    _ = (vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl).cast rfl sq.symm := by rw [hv]
    _ = (vcomp C₁.unit (cellOfCommSq C₁ C₂ sq) (Category.id_comp h) sq).cast rfl sq.symm := by
          rw [unit_vcomp_cellOfCommSq]
    _ = vcomp C₁.unit (cellOfCommSq C₁ C₂ sq) (Category.id_comp h) rfl := by rw [cast_vcomp]

/-- Uniqueness of `cellOfCommSq` from its counit compatibility law. -/
theorem eq_cellOfCommSq_of_counit {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (C₁ : Companion f₁) (C₂ : Companion f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) (α : Cell C₁.loose C₂.loose h k)
    (hc : vcomp α C₂.counit sq.symm (Category.comp_id k) =
      vcomp C₁.counit (unitCell k) rfl (Category.id_comp k)) :
    α = cellOfCommSq C₁ C₂ sq := by
  refine C₂.eq_of_vcomp_counit_eq ?_
  calc vcomp α C₂.counit rfl (Category.comp_id k)
      = (vcomp α C₂.counit sq.symm (Category.comp_id k)).cast sq rfl := by rw [cast_vcomp]
    _ = (vcomp C₁.counit (unitCell k) rfl (Category.id_comp k)).cast sq rfl := by rw [hc]
    _ = (vcomp (cellOfCommSq C₁ C₂ sq) C₂.counit sq.symm (Category.comp_id k)).cast sq rfl := by
          rw [cellOfCommSq_vcomp_counit]
    _ = vcomp (cellOfCommSq C₁ C₂ sq) C₂.counit rfl (Category.comp_id k) := by rw [cast_vcomp]

/-- On an identity commutative square, `cellOfCommSq` is the canonical comparison isomorphism. -/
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

/-- Sliding `cellOfCommSq C₁ C₂ sq` along companions `H : Companion h` and `K : Companion k`
yields the canonical isomorphism `((C₁.comp K).cast sq).uniqueUpToIso (H.comp C₂)`. -/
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
  refine Companion.eq_uniqueUpToIso_hom_of_unit ((C₁.comp K).cast sq) (H.comp C₂) _ ?_
  dsimp only [Companion.comp, Companion.cast]
  -- 1. Move `(C₁.comp K).unit` past `leftUnitorInv` and cancel `K.unit ≫ K.counit`.
  -- 2. Apply `unit_vcomp_cellOfCommSq` and `rightUnitorInv_naturality`.
  -- 3. Factor `H.unit` via interchange and unitor naturality.
  rw [PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.vcomp_assoc _ (leftUnitorInv (C₁.loose ⊙ K.loose)) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _),
    PseudoDoubleCategory.leftUnitorInv_naturality, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a₁)) _ _
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _),
    ← PseudoDoubleCategory.interchange (cellId (looseId a₁)) H.unit _ _
      (Category.id_comp _) (Category.id_comp h) (Category.comp_id _),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (cellOfCommSq C₁ C₂ sq) K.counit)
      (rightUnitor C₂.loose) (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.comp_id _),
    PseudoDoubleCategory.vcomp_assoc (vcomp C₁.unit (rightUnitorInv C₁.loose) _ _) _ _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := rfl)
      (hf₂₃ := Category.id_comp h) (hg₂₃ := Category.comp_id k),
    ← PseudoDoubleCategory.interchange (cellId C₁.loose) (cellOfCommSq C₁ C₂ sq)
      K.unit K.counit (Category.id_comp h) (Category.id_comp k) (Category.comp_id k),
    PseudoDoubleCategory.id_vcomp, K.unit_vcomp_counit,
    PseudoDoubleCategory.vcomp_assoc C₁.unit (rightUnitorInv C₁.loose) _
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
    unit_vcomp_cellOfCommSq, PseudoDoubleCategory.hcomp_cast_right,
    PseudoDoubleCategory.vcomp_cast_right, ← PseudoDoubleCategory.vcomp_id H.unit,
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
  vcomp (vcomp (rightUnitorInv G₁.loose)
      (hcomp (vcomp G₁.counit (unitCell k) (Category.id_comp k) sq)
        (vcomp (unitCell h) G₂.unit rfl (Category.comp_id h)))
      (Category.id_comp k) (Category.id_comp h))
    (leftUnitor G₂.loose) (Category.comp_id k) (Category.comp_id h)

/-- Vertically composing `G₁.unit` with `cellOfCommSq G₁ G₂ sq` factors through `G₂.unit`. -/
@[simp] theorem unit_vcomp_cellOfCommSq {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    vcomp G₁.unit (cellOfCommSq G₁ G₂ sq) sq (Category.id_comp h) =
      vcomp (unitCell h) G₂.unit rfl (Category.comp_id h) := by
  -- Slide `G₁.unit` past `rightUnitorInv`, cancel `G₁.unit ≫ G₁.counit`, and reassociate unitors.
  unfold cellOfCommSq
  calc vcomp G₁.unit (vcomp (vcomp (rightUnitorInv G₁.loose) _ _ _) (leftUnitor G₂.loose) _ _)
        sq (Category.id_comp h)
      = vcomp (vcomp (vcomp (rightUnitorInv (looseId a₁)) (hcomp G₁.unit (unitCell (𝟙 a₁)))
            (Category.id_comp _) (Category.id_comp _))
          (hcomp (vcomp G₁.counit (unitCell k) (Category.id_comp k) sq)
            (vcomp (unitCell h) G₂.unit rfl (Category.comp_id h)))
          sq (Category.id_comp h))
        (leftUnitor G₂.loose) (Category.comp_id (h ≫ f₂)) (Category.comp_id h) := by
          rw [← vcomp_vcomp_globular, ← vcomp_globular_vcomp,
            PseudoDoubleCategory.rightUnitorInv_naturality G₁.unit, globular_vcomp_vcomp]
    _ = vcomp (vcomp (rightUnitorInv (looseId a₁))
          (hcomp (vcomp (unitCell h) (unitCell f₂) rfl rfl)
            (vcomp (unitCell h) G₂.unit rfl (Category.comp_id h)))
          (Category.id_comp (h ≫ f₂)) (Category.id_comp h))
        (leftUnitor G₂.loose) (Category.comp_id (h ≫ f₂)) (Category.comp_id h) := by
          rw [PseudoDoubleCategory.unitCell_id, globular_vcomp_vcomp,
            ← PseudoDoubleCategory.interchange G₁.unit
              (vcomp G₁.counit (unitCell k) (Category.id_comp k) sq)
              (cellId (looseId a₁)) (vcomp (unitCell h) G₂.unit rfl (Category.comp_id h))
              sq (Category.id_comp (h ≫ f₂)) (Category.id_comp h),
            PseudoDoubleCategory.id_vcomp,
            ← PseudoDoubleCategory.vcomp_assoc G₁.unit G₁.counit (unitCell k)
              (hf₁₂ := Category.comp_id f₁) (hg₁₂ := Category.id_comp f₁)
              (hf₂₃ := Category.id_comp k) (hg₂₃ := sq),
            G₁.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp f₁ k sq,
            ← PseudoDoubleCategory.unitCell_comp h f₂ rfl]
    _ = vcomp (unitCell h)
          (vcomp (vcomp (rightUnitorInv (looseId a₂)) (hcomp (unitCell f₂) G₂.unit)
              (Category.id_comp f₂) (Category.id_comp (𝟙 a₂)))
            (leftUnitor G₂.loose) (Category.comp_id f₂) (Category.comp_id (𝟙 a₂)))
          rfl (Category.comp_id h) := by
          rw [PseudoDoubleCategory.interchange (unitCell h) (unitCell f₂) (unitCell h) G₂.unit
              rfl rfl (Category.comp_id h),
            ← globular_vcomp_vcomp, ← PseudoDoubleCategory.rightUnitorInv_naturality (unitCell h),
            PseudoDoubleCategory.vcomp_assoc (unitCell h) (rightUnitorInv (looseId a₂))
              (hcomp (unitCell f₂) G₂.unit)
              (hf₁₂ := Category.comp_id h) (hg₁₂ := Category.comp_id h)
              (hf₂₃ := Category.id_comp f₂) (hg₂₃ := Category.id_comp (𝟙 a₂))
              (hf := rfl) (hg := Category.comp_id h) (hf' := rfl) (hg' := Category.comp_id h),
            vcomp_vcomp_globular]
    _ = vcomp (unitCell h) G₂.unit rfl (Category.comp_id h) := by
          rw [← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
            leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

/-- Vertically composing `cellOfCommSq G₁ G₂ sq` with `G₂.counit` factors through `G₁.counit`. -/
@[simp] theorem cellOfCommSq_vcomp_counit {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    vcomp (cellOfCommSq G₁ G₂ sq) G₂.counit (Category.comp_id k) sq.symm =
      vcomp G₁.counit (unitCell k) (Category.id_comp k) rfl := by
  -- Slide `G₂.counit` past `leftUnitor`, cancel `G₂.unit ≫ G₂.counit`, and reassociate unitors.
  unfold cellOfCommSq
  calc vcomp (vcomp (vcomp (rightUnitorInv G₁.loose) _ _ _) (leftUnitor G₂.loose) _ _) G₂.counit
        (Category.comp_id k) sq.symm
      = vcomp (rightUnitorInv G₁.loose)
          (vcomp (hcomp (vcomp G₁.counit (unitCell k) (Category.id_comp k) sq)
              (vcomp (unitCell h) G₂.unit rfl (Category.comp_id h)))
            (vcomp (hcomp (unitCell (𝟙 b₂)) G₂.counit) (leftUnitor (looseId b₂))
              (Category.comp_id _) (Category.comp_id _))
            (Category.comp_id k) sq.symm)
          (Category.id_comp _) (Category.id_comp _) := by
          rw [vcomp_globular_vcomp, ← PseudoDoubleCategory.leftUnitor_naturality G₂.counit,
            globular_vcomp_vcomp]
    _ = vcomp (rightUnitorInv G₁.loose)
          (vcomp (hcomp (vcomp G₁.counit (unitCell k) (Category.id_comp k) sq)
              (vcomp (unitCell f₁) (unitCell k) sq rfl))
            (leftUnitor (looseId b₂)) (Category.comp_id k) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _) := by
          rw [← vcomp_vcomp_globular,
            ← PseudoDoubleCategory.interchange
              (vcomp G₁.counit (unitCell k) (Category.id_comp k) sq)
              (unitCell (𝟙 b₂)) (vcomp (unitCell h) G₂.unit rfl (Category.comp_id h)) G₂.counit
              (Category.comp_id k) (Category.comp_id (h ≫ f₂)) sq.symm,
            PseudoDoubleCategory.vcomp_assoc (unitCell h) G₂.unit G₂.counit
              (hf₁₂ := rfl) (hg₁₂ := Category.comp_id h)
              (hf₂₃ := Category.comp_id f₂) (hg₂₃ := Category.id_comp f₂),
            G₂.unit_vcomp_counit,
            ← PseudoDoubleCategory.cast_vcomp (unitCell h) (unitCell f₂) rfl rfl rfl sq.symm,
            PseudoDoubleCategory.unitCell_comp h f₂ rfl,
            ← PseudoDoubleCategory.unitCell_comp f₁ k sq,
            PseudoDoubleCategory.cast_vcomp (unitCell f₁) (unitCell k) sq sq rfl sq.symm,
            PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id]
    _ = vcomp G₁.counit
          (vcomp (rightUnitorInv (looseId b₁))
            (vcomp (hcomp (unitCell k) (unitCell k)) (leftUnitor (looseId b₂))
              (Category.comp_id k) (Category.comp_id k))
            (Category.id_comp k) (Category.id_comp k))
          (Category.id_comp k) rfl := by
          rw [PseudoDoubleCategory.interchange G₁.counit (unitCell k) (unitCell f₁) (unitCell k)
              (Category.id_comp k) sq rfl,
            ← globular_vcomp_vcomp, ← globular_vcomp_vcomp,
            ← PseudoDoubleCategory.rightUnitorInv_naturality G₁.counit,
            vcomp_globular_vcomp, vcomp_vcomp_globular, globular_vcomp_vcomp]
    _ = vcomp G₁.counit (unitCell k) (Category.id_comp k) rfl := by
          rw [← globular_vcomp_vcomp, ← PseudoDoubleCategory.rightUnitorInv_naturality (unitCell k),
            vcomp_vcomp_globular, ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
            PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id]

/-- Uniqueness of `cellOfCommSq` from its unit compatibility law. -/
theorem eq_cellOfCommSq_of_unit {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) (α : Cell G₁.loose G₂.loose k h)
    (hv : vcomp G₁.unit α sq (Category.id_comp h) =
      vcomp (unitCell h) G₂.unit rfl (Category.comp_id h)) :
    α = cellOfCommSq G₁ G₂ sq := by
  refine G₁.eq_of_unit_vcomp_eq ?_
  calc vcomp G₁.unit α rfl (Category.id_comp h)
      = (vcomp G₁.unit α sq (Category.id_comp h)).cast sq.symm rfl := by rw [cast_vcomp]
    _ = (vcomp (unitCell h) G₂.unit rfl (Category.comp_id h)).cast sq.symm rfl := by rw [hv]
    _ = (vcomp G₁.unit (cellOfCommSq G₁ G₂ sq) sq (Category.id_comp h)).cast sq.symm rfl := by
          rw [unit_vcomp_cellOfCommSq]
    _ = vcomp G₁.unit (cellOfCommSq G₁ G₂ sq) rfl (Category.id_comp h) := by rw [cast_vcomp]

/-- Uniqueness of `cellOfCommSq` from its counit compatibility law. -/
theorem eq_cellOfCommSq_of_counit {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) (α : Cell G₁.loose G₂.loose k h)
    (hc : vcomp α G₂.counit (Category.comp_id k) sq.symm =
      vcomp G₁.counit (unitCell k) (Category.id_comp k) rfl) :
    α = cellOfCommSq G₁ G₂ sq := by
  refine G₂.eq_of_vcomp_counit_eq ?_
  calc vcomp α G₂.counit (Category.comp_id k) rfl
      = (vcomp α G₂.counit (Category.comp_id k) sq.symm).cast rfl sq := by rw [cast_vcomp]
    _ = (vcomp G₁.counit (unitCell k) (Category.id_comp k) rfl).cast rfl sq := by rw [hc]
    _ = (vcomp (cellOfCommSq G₁ G₂ sq) G₂.counit (Category.comp_id k) sq.symm).cast rfl sq := by
          rw [cellOfCommSq_vcomp_counit]
    _ = vcomp (cellOfCommSq G₁ G₂ sq) G₂.counit (Category.comp_id k) rfl := by rw [cast_vcomp]

/-- On an identity commutative square, `cellOfCommSq` is the canonical comparison isomorphism. -/
@[simp] theorem cellOfCommSq_id {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f)
    (sq : f ≫ 𝟙 b = 𝟙 a ≫ f := by simp) :
    cellOfCommSq G₁ G₂ sq = (G₁.uniqueUpToIso G₂).hom := by
  refine (eq_cellOfCommSq_of_unit G₁ G₂ sq (G₁.uniqueUpToIso G₂).hom (eq_of_heq ?_)).symm
  refine (PseudoDoubleCategory.vcomp_heq_vcomp G₁.unit (G₁.uniqueUpToIso G₂).hom
    sq (Category.id_comp (𝟙 a)) (Category.comp_id f) (Category.comp_id (𝟙 a))).trans ?_
  rw [G₁.unit_vcomp_uniqueUpToIso_hom G₂]
  refine (heq_of_eq (by
    rw [PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp] :
      G₂.unit = vcomp (unitCell (𝟙 a)) G₂.unit
        (Category.id_comp f) (Category.comp_id (𝟙 a)))).trans ?_
  exact PseudoDoubleCategory.vcomp_heq_vcomp (unitCell (𝟙 a)) G₂.unit
    (Category.id_comp f) (Category.comp_id (𝟙 a)) rfl (Category.comp_id (𝟙 a))

/-- Vertical composition of `cellOfCommSq` along vertically pasted commutative squares. -/
theorem cellOfCommSq_vcomp {a₁ b₁ a₂ b₂ a₃ b₃ : D}
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {f₃ : a₃ ⟶ b₃}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) (G₃ : Conjoint f₃)
    {h₁ : a₁ ⟶ a₂} {k₁ : b₁ ⟶ b₂} {h₂ : a₂ ⟶ a₃} {k₂ : b₂ ⟶ b₃}
    {h : a₁ ⟶ a₃} {k : b₁ ⟶ b₃} (hh : h₁ ≫ h₂ = h) (hk : k₁ ≫ k₂ = k)
    (sq₁ : f₁ ≫ k₁ = h₁ ≫ f₂) (sq₂ : f₂ ≫ k₂ = h₂ ≫ f₃) :
    vcomp (cellOfCommSq G₁ G₂ sq₁) (cellOfCommSq G₂ G₃ sq₂) hk hh =
      cellOfCommSq G₁ G₃ (by rw [← hk, ← Category.assoc, sq₁, Category.assoc, sq₂,
        ← Category.assoc, hh]) := by
  refine eq_cellOfCommSq_of_unit G₁ G₃ _ _ ?_
  calc vcomp G₁.unit (vcomp (cellOfCommSq G₁ G₂ sq₁) (cellOfCommSq G₂ G₃ sq₂) hk hh)
        _ (Category.id_comp h)
      = vcomp (vcomp G₁.unit (cellOfCommSq G₁ G₂ sq₁) sq₁ (Category.id_comp h₁))
          (cellOfCommSq G₂ G₃ sq₂) (by rw [Category.assoc, sq₂, ← Category.assoc, hh]) hh :=
          (PseudoDoubleCategory.vcomp_assoc G₁.unit (cellOfCommSq G₁ G₂ sq₁)
            (cellOfCommSq G₂ G₃ sq₂) _ _ hk hh _ _ _ _).symm
    _ = vcomp (unitCell h₁) (vcomp G₂.unit (cellOfCommSq G₂ G₃ sq₂) sq₂ (Category.id_comp h₂))
          (by rw [← Category.assoc, hh]) hh := by
          rw [unit_vcomp_cellOfCommSq,
            PseudoDoubleCategory.vcomp_assoc (unitCell h₁) G₂.unit (cellOfCommSq G₂ G₃ sq₂)
              (hf₁₂ := rfl) (hg₁₂ := Category.comp_id h₁)
              (hf₂₃ := sq₂) (hg₂₃ := Category.id_comp h₂)
              (hf' := by rw [← Category.assoc, hh]) (hg' := hh)
              (hf := by rw [Category.assoc, sq₂, ← Category.assoc, hh]) (hg := hh)]
    _ = vcomp (unitCell h) G₃.unit rfl (Category.comp_id h) := by
          rw [unit_vcomp_cellOfCommSq,
            ← PseudoDoubleCategory.vcomp_assoc (unitCell h₁) (unitCell h₂) G₃.unit
              (hf₁₂ := hh) (hg₁₂ := hh) (hf₂₃ := rfl) (hg₂₃ := Category.comp_id h₂)
              (hf' := by rw [← Category.assoc, hh]) (hg' := hh)
              (hf := rfl) (hg := Category.comp_id h),
            PseudoDoubleCategory.unitCell_comp h₁ h₂ hh]

/-- Sliding `cellOfCommSq G₁ G₂ sq` along conjoints `H : Conjoint h` and `K : Conjoint k`
yields the canonical isomorphism `((G₁.comp K).cast sq).uniqueUpToIso (H.comp G₂)`. -/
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
  refine Conjoint.eq_uniqueUpToIso_hom_of_unit ((G₁.comp K).cast sq) (H.comp G₂) _ ?_
  dsimp only [Conjoint.comp, Conjoint.cast]
  -- 1. Move `(G₁.comp K).unit` past `rightUnitorInv` and cancel `K.unit ≫ K.counit`.
  -- 2. Apply `unit_vcomp_cellOfCommSq` and `leftUnitorInv_naturality`.
  -- 3. Factor `H.unit` via interchange and unitor naturality.
  rw [PseudoDoubleCategory.vcomp_cast_left,
    ← PseudoDoubleCategory.vcomp_assoc _ (rightUnitorInv (K.loose ⊙ G₁.loose)) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _),
    PseudoDoubleCategory.rightUnitorInv_naturality, PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a₁)) _ _
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _),
    ← PseudoDoubleCategory.interchange _ _ (cellId (looseId a₁)) H.unit
      (Category.comp_id _) (Category.id_comp h) (Category.id_comp _),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp K.counit (cellOfCommSq G₁ G₂ sq))
      (leftUnitor G₂.loose) (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.id_comp _),
    PseudoDoubleCategory.vcomp_assoc (vcomp G₁.unit (leftUnitorInv G₁.loose) _ _) _ _
      (hf₁₂ := rfl) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.comp_id k) (hg₂₃ := Category.id_comp h),
    ← PseudoDoubleCategory.interchange K.unit K.counit (cellId G₁.loose)
      (cellOfCommSq G₁ G₂ sq) (Category.comp_id k) (Category.id_comp k) (Category.id_comp h),
    PseudoDoubleCategory.id_vcomp, K.unit_vcomp_counit,
    PseudoDoubleCategory.vcomp_assoc G₁.unit (leftUnitorInv G₁.loose) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.id_comp k) (hg₂₃ := Category.id_comp h),
    ← PseudoDoubleCategory.leftUnitorInv_naturality (cellOfCommSq G₁ G₂ sq),
    PseudoDoubleCategory.vcomp_assoc G₁.unit _ (leftUnitor G₂.loose)
      (hf₂₃ := Category.comp_id k) (hg₂₃ := Category.comp_id h),
    PseudoDoubleCategory.vcomp_assoc (cellOfCommSq G₁ G₂ sq) (leftUnitorInv G₂.loose)
      (leftUnitor G₂.loose) (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _),
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.cast_vcomp G₁.unit (cellOfCommSq G₁ G₂ sq)
      sq (Category.id_comp h) sq.symm rfl,
    unit_vcomp_cellOfCommSq, PseudoDoubleCategory.hcomp_cast_left,
    PseudoDoubleCategory.vcomp_cast_right, ← PseudoDoubleCategory.vcomp_id H.unit,
    PseudoDoubleCategory.interchange (unitCell h) G₂.unit H.unit (cellId H.loose)
      rfl (Category.comp_id _) (Category.comp_id _),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a₁)) _ _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _),
    ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    ← PseudoDoubleCategory.leftUnitorInv_naturality H.unit, PseudoDoubleCategory.vcomp_id H.unit]

end

end Conjoint

end TauCeti
