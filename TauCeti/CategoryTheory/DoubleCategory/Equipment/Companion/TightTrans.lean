/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Comp
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Oplax

/-!
# Tight transformations and companion or conjoint preservation

This module develops commutative-square compatibility cells for companions and conjoints and
proves that lax and oplax tight transformations between normal double functors respect the
preserved companions and conjoints constructed in
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor`.

## Main declarations

* `TauCeti.Companion.cellOfCommSq` and `TauCeti.Conjoint.cellOfCommSq`: the canonical cell
  between companions (or conjoints) induced by a commutative tight square `f₁ ≫ k = h ≫ f₂`,
  uniquely characterized by either its unit or counit compatibility law and matching
  `uniqueUpToIso` when slid along companions (or conjoints) for `h` and `k`.
* `TauCeti.LaxTightTrans.appLoose_mapCompanion_eq_cellOfCommSq` and
  `TauCeti.LaxTightTrans.appLoose_mapConjoint_eq_cellOfCommSq`: for a lax tight transformation
  `τ : LaxTightTrans F G` between normal lax double functors, `τ.appLoose C.loose` equals the
  canonical cell associated to the naturality square of `τ` at `f`.
* `TauCeti.OplaxTightTrans.appLoose_mapCompanion_eq_cellOfCommSq` and
  `TauCeti.OplaxTightTrans.appLoose_mapConjoint_eq_cellOfCommSq`: the analogous compatibility laws
  for oplax tight transformations between normal oplax double functors.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6, after Example 6.4.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

/-! ### Cells induced by commutative squares on companions -/

namespace Companion

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]

private theorem eq_leftUnitorInv_hcomp_unit_vcomp {a b c d : D} {f : a ⟶ b} (C : Companion f)
    {m : Loose c d} {h : a ⟶ c} {k : b ⟶ d} (α : Cell C.loose m h k) :
    α = vcomp (vcomp (leftUnitorInv C.loose)
        (hcomp (vcomp C.unit α (Category.id_comp h) rfl)
          (vcomp C.counit (unitCell k) rfl (Category.id_comp k)))
        (Category.id_comp h) (Category.id_comp k))
      (rightUnitor m) (Category.comp_id h) (Category.comp_id k) := by
  calc α = vcomp (cellId C.loose) α (Category.id_comp h) (Category.id_comp k) :=
        (PseudoDoubleCategory.id_vcomp α).symm
    _ = vcomp (vcomp (vcomp (leftUnitorInv C.loose) (hcomp C.unit C.counit)
            (Category.id_comp _) (Category.id_comp _))
          (rightUnitor C.loose) (Category.id_comp _) (Category.id_comp _))
        α (Category.id_comp h) (Category.id_comp k) := by
          rw [C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor]
    _ = vcomp (vcomp (leftUnitorInv C.loose) (hcomp C.unit C.counit)
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (hcomp α (unitCell k)) (rightUnitor m)
          (Category.comp_id h) (Category.comp_id k))
        (Category.id_comp h) (Category.id_comp k) := by
          rw [PseudoDoubleCategory.vcomp_assoc _ _ α
              (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
            ← PseudoDoubleCategory.rightUnitor_naturality α]
    _ = vcomp (vcomp (leftUnitorInv C.loose)
          (hcomp (vcomp C.unit α (Category.id_comp h) rfl)
            (vcomp C.counit (unitCell k) rfl (Category.id_comp k)))
          (Category.id_comp h) (Category.id_comp k))
        (rightUnitor m) (Category.comp_id h) (Category.comp_id k) := by
          rw [← PseudoDoubleCategory.vcomp_assoc _ (hcomp α (unitCell k)) (rightUnitor m)
              (hf₁₂ := Category.id_comp h) (hg₁₂ := Category.id_comp k),
            PseudoDoubleCategory.vcomp_assoc (leftUnitorInv C.loose) _ _
              (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := Category.id_comp h) (hg₂₃ := Category.id_comp k),
            ← PseudoDoubleCategory.interchange C.unit α C.counit (unitCell k)
              (Category.id_comp h) rfl (Category.id_comp k)]

private theorem eq_leftUnitorInv_hcomp_vcomp_counit {a b c d : D} {f : c ⟶ d} (C : Companion f)
    {m : Loose a b} {h : a ⟶ c} {k : b ⟶ d} (α : Cell m C.loose h k) :
    α = vcomp (leftUnitorInv m)
      (vcomp (hcomp (vcomp (unitCell h) C.unit (Category.comp_id h) rfl)
          (vcomp α C.counit rfl (Category.comp_id k)))
        (rightUnitor C.loose) (Category.comp_id h) (Category.comp_id k))
      (Category.id_comp h) (Category.id_comp k) := by
  calc α = vcomp α (cellId C.loose) (Category.comp_id h) (Category.comp_id k) :=
        (PseudoDoubleCategory.vcomp_id α).symm
    _ = vcomp α (vcomp (vcomp (leftUnitorInv C.loose) (hcomp C.unit C.counit)
            (Category.id_comp _) (Category.id_comp _))
          (rightUnitor C.loose) (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id h) (Category.comp_id k) := by
          rw [C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor]
    _ = vcomp (vcomp (leftUnitorInv m) (hcomp (unitCell h) α)
          (Category.id_comp h) (Category.id_comp k))
        (vcomp (hcomp C.unit C.counit) (rightUnitor C.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id h) (Category.comp_id k) := by
          rw [← PseudoDoubleCategory.vcomp_assoc α _ (rightUnitor C.loose)
              (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _),
            ← PseudoDoubleCategory.vcomp_assoc α (leftUnitorInv C.loose)
              (hcomp C.unit C.counit) (hf₁₂ := Category.comp_id h) (hg₁₂ := Category.comp_id k),
            PseudoDoubleCategory.leftUnitorInv_naturality α,
            PseudoDoubleCategory.vcomp_assoc _ (hcomp C.unit C.counit) (rightUnitor C.loose)
              (hf₁₂ := Category.comp_id h) (hg₁₂ := Category.comp_id k)
              (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _)]
    _ = vcomp (leftUnitorInv m)
        (vcomp (hcomp (vcomp (unitCell h) C.unit (Category.comp_id h) rfl)
            (vcomp α C.counit rfl (Category.comp_id k)))
          (rightUnitor C.loose) (Category.comp_id h) (Category.comp_id k))
        (Category.id_comp h) (Category.id_comp k) := by
          rw [PseudoDoubleCategory.vcomp_assoc (leftUnitorInv m) _ _
              (hf₂₃ := Category.comp_id h) (hg₂₃ := Category.comp_id k),
            ← PseudoDoubleCategory.vcomp_assoc (hcomp (unitCell h) α) _ (rightUnitor C.loose)
              (hf₁₂ := Category.comp_id h) (hg₁₂ := Category.comp_id k),
            ← PseudoDoubleCategory.interchange (unitCell h) C.unit α C.counit
              (Category.comp_id h) rfl (Category.comp_id k)]

/-- Two cells out of the loose arrow of a companion are equal once their vertical composites with
`C.unit` coincide. -/
theorem eq_of_unit_vcomp_eq {a b c d : D} {f : a ⟶ b} {C : Companion f} {m : Loose c d}
    {h : a ⟶ c} {k : b ⟶ d} {α β : Cell C.loose m h k}
    (hv : vcomp C.unit α (Category.id_comp h) rfl = vcomp C.unit β (Category.id_comp h) rfl) :
    α = β := by
  rw [eq_leftUnitorInv_hcomp_unit_vcomp C α, eq_leftUnitorInv_hcomp_unit_vcomp C β, hv]

/-- Two cells into the loose arrow of a companion are equal once their vertical composites with
`C.counit` coincide. -/
theorem eq_of_vcomp_counit_eq {a b c d : D} {f : c ⟶ d} {C : Companion f} {m : Loose a b}
    {h : a ⟶ c} {k : b ⟶ d} {α β : Cell m C.loose h k}
    (hc : vcomp α C.counit rfl (Category.comp_id k) = vcomp β C.counit rfl (Category.comp_id k)) :
    α = β := by
  rw [eq_leftUnitorInv_hcomp_vcomp_counit C α, eq_leftUnitorInv_hcomp_vcomp_counit C β, hc]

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

@[simp] theorem unit_vcomp_cellOfCommSq {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (C₁ : Companion f₁) (C₂ : Companion f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    vcomp C₁.unit (cellOfCommSq C₁ C₂ sq) (Category.id_comp h) sq =
      vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl := by
  unfold cellOfCommSq
  rw [← PseudoDoubleCategory.vcomp_assoc C₁.unit _ (rightUnitor C₂.loose)
      (hf₁₂ := Category.id_comp h) (hg₁₂ := sq),
    ← PseudoDoubleCategory.vcomp_assoc C₁.unit (leftUnitorInv C₁.loose) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _),
    PseudoDoubleCategory.leftUnitorInv_naturality C₁.unit,
    PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a₁)) _ _
      (hf₂₃ := Category.id_comp h) (hg₂₃ := sq),
    PseudoDoubleCategory.unitCell_id,
    ← PseudoDoubleCategory.interchange (cellId (looseId a₁))
      (vcomp (unitCell h) C₂.unit (Category.comp_id h) rfl)
      C₁.unit (vcomp C₁.counit (unitCell k) sq (Category.id_comp k))
      (Category.id_comp h) (Category.id_comp (h ≫ f₂)) sq,
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc C₁.unit C₁.counit (unitCell k)
      (hf₁₂ := Category.id_comp f₁) (hg₁₂ := Category.comp_id f₁)
      (hf₂₃ := sq) (hg₂₃ := Category.id_comp k),
    C₁.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp f₁ k sq,
    ← PseudoDoubleCategory.unitCell_comp h f₂ rfl,
    PseudoDoubleCategory.interchange (unitCell h) C₂.unit (unitCell h) (unitCell f₂)
      (Category.comp_id h) rfl rfl,
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a₁)) _ _
      (hf₁₂ := Category.id_comp h) (hg₁₂ := Category.id_comp h),
    ← PseudoDoubleCategory.leftUnitorInv_naturality (unitCell h),
    PseudoDoubleCategory.vcomp_assoc (unitCell h) (leftUnitorInv (looseId a₂))
      (hcomp C₂.unit (unitCell f₂))
      (hf₁₂ := Category.comp_id h) (hg₁₂ := Category.comp_id h)
      (hf₂₃ := Category.id_comp (𝟙 a₂)) (hg₂₃ := Category.id_comp f₂)
      (hf := Category.comp_id h) (hg := rfl)
      (hf' := Category.comp_id h) (hg' := rfl),
    PseudoDoubleCategory.vcomp_assoc (unitCell h) _ (rightUnitor C₂.loose)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _),
    leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor]

@[simp] theorem cellOfCommSq_vcomp_counit {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (C₁ : Companion f₁) (C₂ : Companion f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    vcomp (cellOfCommSq C₁ C₂ sq) C₂.counit sq.symm (Category.comp_id k) =
      vcomp C₁.counit (unitCell k) rfl (Category.id_comp k) := by
  unfold cellOfCommSq
  rw [PseudoDoubleCategory.vcomp_assoc _ (rightUnitor C₂.loose) C₂.counit
      (hf₁₂ := Category.comp_id h) (hg₁₂ := Category.comp_id k)
      (hf₂₃ := Category.id_comp f₂) (hg₂₃ := Category.id_comp (𝟙 b₂))
      (hf := sq.symm) (hg := Category.comp_id k)
      (hf' := sq.symm) (hg' := Category.comp_id k),
    ← PseudoDoubleCategory.rightUnitor_naturality C₂.counit,
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp C₂.counit (unitCell (𝟙 b₂)))
      (rightUnitor (looseId b₂)) (hf₁₂ := sq.symm) (hg₁₂ := Category.comp_id k),
    PseudoDoubleCategory.vcomp_assoc (leftUnitorInv C₁.loose) _ _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := sq.symm) (hg₂₃ := Category.comp_id k),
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
    PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.interchange (unitCell f₁) (unitCell k) C₁.counit (unitCell k)
      rfl sq (Category.id_comp k),
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv C₁.loose) _ _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _),
    ← PseudoDoubleCategory.leftUnitorInv_naturality C₁.counit,
    PseudoDoubleCategory.vcomp_assoc C₁.counit (leftUnitorInv (looseId b₁)) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.id_comp k) (hg₂₃ := Category.id_comp k),
    ← PseudoDoubleCategory.leftUnitorInv_naturality (unitCell k),
    PseudoDoubleCategory.vcomp_assoc C₁.counit _ (rightUnitor (looseId b₂))
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _),
    PseudoDoubleCategory.vcomp_assoc (unitCell k) (leftUnitorInv (looseId b₂))
      (rightUnitor (looseId b₂)) (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
    ← leftUnitor_looseId_eq_rightUnitor_looseId,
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
  rw [PseudoDoubleCategory.vcomp_cast_left]
  rw [← PseudoDoubleCategory.vcomp_assoc _ (leftUnitorInv (C₁.loose ⊙ K.loose)) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _),
    PseudoDoubleCategory.leftUnitorInv_naturality,
    PseudoDoubleCategory.unitCell_id,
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
      (rightUnitor C₂.loose) (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
    PseudoDoubleCategory.rightUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.cast_vcomp C₁.unit (cellOfCommSq C₁ C₂ sq)
      (Category.id_comp h) sq rfl sq.symm,
    unit_vcomp_cellOfCommSq, PseudoDoubleCategory.hcomp_cast_right,
    PseudoDoubleCategory.vcomp_cast_right,
    ← PseudoDoubleCategory.vcomp_id H.unit,
    PseudoDoubleCategory.interchange H.unit (cellId H.loose)
      (unitCell h) C₂.unit (Category.comp_id _) (Category.comp_id _) rfl,
    ← PseudoDoubleCategory.vcomp_assoc (leftUnitorInv (looseId a₁)) _ _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _),
    leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    ← PseudoDoubleCategory.rightUnitorInv_naturality H.unit,
    PseudoDoubleCategory.vcomp_id H.unit]

end

end Companion

/-! ### Cells induced by commutative squares on conjoints -/

namespace Conjoint

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]

private theorem eq_rightUnitorInv_hcomp_unit_vcomp {a b c d : D} {f : a ⟶ b} (G : Conjoint f)
    {m : Loose d c} {k : b ⟶ d} {h : a ⟶ c} (α : Cell G.loose m k h) :
    α = vcomp (vcomp (rightUnitorInv G.loose)
        (hcomp (vcomp G.counit (unitCell k) (Category.id_comp k) rfl)
          (vcomp G.unit α rfl (Category.id_comp h)))
        (Category.id_comp k) (Category.id_comp h))
      (leftUnitor m) (Category.comp_id k) (Category.comp_id h) := by
  calc α = vcomp (cellId G.loose) α (Category.id_comp k) (Category.id_comp h) :=
        (PseudoDoubleCategory.id_vcomp α).symm
    _ = vcomp (vcomp (vcomp (rightUnitorInv G.loose) (hcomp G.counit G.unit)
            (Category.id_comp _) (Category.id_comp _))
          (leftUnitor G.loose) (Category.id_comp _) (Category.id_comp _))
        α (Category.id_comp k) (Category.id_comp h) := by
          rw [G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor]
    _ = vcomp (vcomp (rightUnitorInv G.loose) (hcomp G.counit G.unit)
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (hcomp (unitCell k) α) (leftUnitor m)
          (Category.comp_id k) (Category.comp_id h))
        (Category.id_comp k) (Category.id_comp h) := by
          rw [PseudoDoubleCategory.vcomp_assoc _ _ α
              (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
            ← PseudoDoubleCategory.leftUnitor_naturality α]
    _ = vcomp (vcomp (rightUnitorInv G.loose)
          (hcomp (vcomp G.counit (unitCell k) (Category.id_comp k) rfl)
            (vcomp G.unit α rfl (Category.id_comp h)))
          (Category.id_comp k) (Category.id_comp h))
        (leftUnitor m) (Category.comp_id k) (Category.comp_id h) := by
          rw [← PseudoDoubleCategory.vcomp_assoc _ (hcomp (unitCell k) α) (leftUnitor m)
              (hf₁₂ := Category.id_comp k) (hg₁₂ := Category.id_comp h),
            PseudoDoubleCategory.vcomp_assoc (rightUnitorInv G.loose) _ _
              (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
              (hf₂₃ := Category.id_comp k) (hg₂₃ := Category.id_comp h),
            ← PseudoDoubleCategory.interchange G.counit (unitCell k) G.unit α
              (Category.id_comp k) rfl (Category.id_comp h)]

private theorem eq_rightUnitorInv_hcomp_vcomp_counit {a b c d : D} {f : c ⟶ d} (G : Conjoint f)
    {m : Loose b a} {k : b ⟶ d} {h : a ⟶ c} (α : Cell m G.loose k h) :
    α = vcomp (rightUnitorInv m)
      (vcomp (hcomp (vcomp α G.counit (Category.comp_id k) rfl)
          (vcomp (unitCell h) G.unit rfl (Category.comp_id h)))
        (leftUnitor G.loose) (Category.comp_id k) (Category.comp_id h))
      (Category.id_comp k) (Category.id_comp h) := by
  calc α = vcomp α (cellId G.loose) (Category.comp_id k) (Category.comp_id h) :=
        (PseudoDoubleCategory.vcomp_id α).symm
    _ = vcomp α (vcomp (vcomp (rightUnitorInv G.loose) (hcomp G.counit G.unit)
            (Category.id_comp _) (Category.id_comp _))
          (leftUnitor G.loose) (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id k) (Category.comp_id h) := by
          rw [G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor]
    _ = vcomp (vcomp (rightUnitorInv m) (hcomp α (unitCell h))
          (Category.id_comp k) (Category.id_comp h))
        (vcomp (hcomp G.counit G.unit) (leftUnitor G.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id k) (Category.comp_id h) := by
          rw [← PseudoDoubleCategory.vcomp_assoc α _ (leftUnitor G.loose)
              (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _),
            ← PseudoDoubleCategory.vcomp_assoc α (rightUnitorInv G.loose)
              (hcomp G.counit G.unit) (hf₁₂ := Category.comp_id k) (hg₁₂ := Category.comp_id h),
            PseudoDoubleCategory.rightUnitorInv_naturality α,
            PseudoDoubleCategory.vcomp_assoc _ (hcomp G.counit G.unit) (leftUnitor G.loose)
              (hf₁₂ := Category.comp_id k) (hg₁₂ := Category.comp_id h)
              (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _)]
    _ = vcomp (rightUnitorInv m)
        (vcomp (hcomp (vcomp α G.counit (Category.comp_id k) rfl)
            (vcomp (unitCell h) G.unit rfl (Category.comp_id h)))
          (leftUnitor G.loose) (Category.comp_id k) (Category.comp_id h))
        (Category.id_comp k) (Category.id_comp h) := by
          rw [PseudoDoubleCategory.vcomp_assoc (rightUnitorInv m) _ _
              (hf₂₃ := Category.comp_id k) (hg₂₃ := Category.comp_id h),
            ← PseudoDoubleCategory.vcomp_assoc (hcomp α (unitCell h)) _ (leftUnitor G.loose)
              (hf₁₂ := Category.comp_id k) (hg₁₂ := Category.comp_id h),
            ← PseudoDoubleCategory.interchange α G.counit (unitCell h) G.unit
              (Category.comp_id k) rfl (Category.comp_id h)]

/-- Two cells out of the loose arrow of a conjoint are equal once their vertical composites with
`G.unit` coincide. -/
theorem eq_of_unit_vcomp_eq {a b c d : D} {f : a ⟶ b} {G : Conjoint f} {m : Loose d c}
    {k : b ⟶ d} {h : a ⟶ c} {α β : Cell G.loose m k h}
    (hv : vcomp G.unit α rfl (Category.id_comp h) = vcomp G.unit β rfl (Category.id_comp h)) :
    α = β := by
  rw [eq_rightUnitorInv_hcomp_unit_vcomp G α, eq_rightUnitorInv_hcomp_unit_vcomp G β, hv]

/-- Two cells into the loose arrow of a conjoint are equal once their vertical composites with
`G.counit` coincide. -/
theorem eq_of_vcomp_counit_eq {a b c d : D} {f : c ⟶ d} {G : Conjoint f} {m : Loose b a}
    {k : b ⟶ d} {h : a ⟶ c} {α β : Cell m G.loose k h}
    (hc : vcomp α G.counit (Category.comp_id k) rfl = vcomp β G.counit (Category.comp_id k) rfl) :
    α = β := by
  rw [eq_rightUnitorInv_hcomp_vcomp_counit G α, eq_rightUnitorInv_hcomp_vcomp_counit G β, hc]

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

@[simp] theorem unit_vcomp_cellOfCommSq {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    vcomp G₁.unit (cellOfCommSq G₁ G₂ sq) sq (Category.id_comp h) =
      vcomp (unitCell h) G₂.unit rfl (Category.comp_id h) := by
  unfold cellOfCommSq
  rw [← PseudoDoubleCategory.vcomp_assoc G₁.unit _ (leftUnitor G₂.loose)
      (hf₁₂ := sq) (hg₁₂ := Category.id_comp h),
    ← PseudoDoubleCategory.vcomp_assoc G₁.unit (rightUnitorInv G₁.loose) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _),
    PseudoDoubleCategory.rightUnitorInv_naturality G₁.unit,
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a₁)) _ _
      (hf₂₃ := sq) (hg₂₃ := Category.id_comp h),
    PseudoDoubleCategory.unitCell_id,
    ← PseudoDoubleCategory.interchange G₁.unit (vcomp G₁.counit (unitCell k)
        (Category.id_comp k) sq)
      (cellId (looseId a₁)) (vcomp (unitCell h) G₂.unit rfl (Category.comp_id h))
      sq (Category.id_comp (h ≫ f₂)) (Category.id_comp h),
    PseudoDoubleCategory.id_vcomp,
    ← PseudoDoubleCategory.vcomp_assoc G₁.unit G₁.counit (unitCell k)
      (hf₁₂ := Category.comp_id f₁) (hg₁₂ := Category.id_comp f₁)
      (hf₂₃ := Category.id_comp k) (hg₂₃ := sq),
    G₁.unit_vcomp_counit, PseudoDoubleCategory.unitCell_comp f₁ k sq,
    ← PseudoDoubleCategory.unitCell_comp h f₂ rfl,
    PseudoDoubleCategory.interchange (unitCell h) (unitCell f₂) (unitCell h) G₂.unit
      rfl rfl (Category.comp_id h),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a₁)) _ _
      (hf₁₂ := Category.id_comp h) (hg₁₂ := Category.id_comp h),
    ← PseudoDoubleCategory.rightUnitorInv_naturality (unitCell h),
    PseudoDoubleCategory.vcomp_assoc (unitCell h) (rightUnitorInv (looseId a₂))
      (hcomp (unitCell f₂) G₂.unit)
      (hf₁₂ := Category.comp_id h) (hg₁₂ := Category.comp_id h)
      (hf₂₃ := Category.id_comp f₂) (hg₂₃ := Category.id_comp (𝟙 a₂))
      (hf := rfl) (hg := Category.comp_id h)
      (hf' := rfl) (hg' := Category.comp_id h),
    PseudoDoubleCategory.vcomp_assoc (unitCell h) _ (leftUnitor G₂.loose)
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _),
    ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

@[simp] theorem cellOfCommSq_vcomp_counit {a₁ b₁ a₂ b₂ : D} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    (G₁ : Conjoint f₁) (G₂ : Conjoint f₂) {h : a₁ ⟶ a₂} {k : b₁ ⟶ b₂}
    (sq : f₁ ≫ k = h ≫ f₂) :
    vcomp (cellOfCommSq G₁ G₂ sq) G₂.counit (Category.comp_id k) sq.symm =
      vcomp G₁.counit (unitCell k) (Category.id_comp k) rfl := by
  unfold cellOfCommSq
  rw [PseudoDoubleCategory.vcomp_assoc _ (leftUnitor G₂.loose) G₂.counit
      (hf₁₂ := Category.comp_id k) (hg₁₂ := Category.comp_id h)
      (hf₂₃ := Category.id_comp (𝟙 b₂)) (hg₂₃ := Category.id_comp f₂)
      (hf := Category.comp_id k) (hg := sq.symm)
      (hf' := Category.comp_id k) (hg' := sq.symm),
    ← PseudoDoubleCategory.leftUnitor_naturality G₂.counit,
    ← PseudoDoubleCategory.vcomp_assoc _ (hcomp (unitCell (𝟙 b₂)) G₂.counit)
      (leftUnitor (looseId b₂)) (hf₁₂ := Category.comp_id k) (hg₁₂ := sq.symm),
    PseudoDoubleCategory.vcomp_assoc (rightUnitorInv G₁.loose) _ _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := Category.comp_id k) (hg₂₃ := sq.symm),
    ← PseudoDoubleCategory.interchange (vcomp G₁.counit (unitCell k) (Category.id_comp k) sq)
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
    PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id,
    PseudoDoubleCategory.interchange G₁.counit (unitCell k) (unitCell f₁) (unitCell k)
      (Category.id_comp k) sq rfl,
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv G₁.loose) _ _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _),
    ← PseudoDoubleCategory.rightUnitorInv_naturality G₁.counit,
    PseudoDoubleCategory.vcomp_assoc G₁.counit (rightUnitorInv (looseId b₁)) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _)
      (hf₂₃ := Category.id_comp k) (hg₂₃ := Category.id_comp k),
    ← PseudoDoubleCategory.rightUnitorInv_naturality (unitCell k),
    PseudoDoubleCategory.vcomp_assoc G₁.counit _ (leftUnitor (looseId b₂))
      (hf₂₃ := Category.comp_id _) (hg₂₃ := Category.comp_id _),
    PseudoDoubleCategory.vcomp_assoc (unitCell k) (rightUnitorInv (looseId b₂))
      (leftUnitor (looseId b₂)) (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
    ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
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
  rw [PseudoDoubleCategory.vcomp_cast_left]
  rw [← PseudoDoubleCategory.vcomp_assoc _ (rightUnitorInv (K.loose ⊙ G₁.loose)) _
      (hf₁₂ := Category.comp_id _) (hg₁₂ := Category.comp_id _),
    PseudoDoubleCategory.rightUnitorInv_naturality,
    PseudoDoubleCategory.unitCell_id,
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
      (leftUnitor G₂.loose) (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
    PseudoDoubleCategory.leftUnitorInv_vcomp, PseudoDoubleCategory.vcomp_id,
    ← PseudoDoubleCategory.cast_vcomp G₁.unit (cellOfCommSq G₁ G₂ sq)
      sq (Category.id_comp h) sq.symm rfl,
    unit_vcomp_cellOfCommSq, PseudoDoubleCategory.hcomp_cast_left,
    PseudoDoubleCategory.vcomp_cast_right,
    ← PseudoDoubleCategory.vcomp_id H.unit,
    PseudoDoubleCategory.interchange (unitCell h) G₂.unit H.unit (cellId H.loose)
      rfl (Category.comp_id _) (Category.comp_id _),
    ← PseudoDoubleCategory.vcomp_assoc (rightUnitorInv (looseId a₁)) _ _
      (hf₁₂ := Category.id_comp _) (hg₁₂ := Category.id_comp _),
    ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    ← PseudoDoubleCategory.leftUnitorInv_naturality H.unit,
    PseudoDoubleCategory.vcomp_id H.unit]

end

end Conjoint

/-! ### Compatibility of lax tight transformations -/

namespace LaxTightTrans

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {F G : LaxDoubleFunctor D E} [F.IsNormal] [G.IsNormal] (τ : LaxTightTrans F G)

/-- A lax tight transformation between normal lax double functors intertwines preserved companion
unit cells with the unit cell of `τ.app a`. -/
theorem unit_vcomp_appLoose_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f) =
      vcomp (unitCell (τ.app a)) (G.mapCompanion C).unit
        (Category.comp_id (τ.app a)) rfl := by
  dsimp only [LaxDoubleFunctor.mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C.unit) (τ.appLoose C.loose)
      (hf₁₂ := (Category.id_comp _).trans (F.map_id a)) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := τ.naturality (𝟙 a)) (hg₂₃ := τ.naturality f)
      (hf := Category.id_comp (τ.app a)) (hg := τ.naturality f)
      (hf' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a))))
      (hg' := Category.id_comp (τ.app a ≫ G.map f)),
    τ.naturality_cell C.unit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (τ.appLoose (looseId a)) (G.mapCell C.unit)
      (hf₁₂ := Category.id_comp (τ.app a)) (hg₁₂ := Category.id_comp (τ.app a))
      (hf₂₃ := rfl) (hg₂₃ := rfl)
      (hf := (congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a)))
      (hg := rfl) (hf' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a))))
      (hg' := Category.id_comp (τ.app a ≫ G.map f)),
    τ.mapUnit_compat a,
    PseudoDoubleCategory.vcomp_assoc (unitCell (τ.app a)) (G.mapUnit a) (G.mapCell C.unit)
      (Category.comp_id _) (Category.comp_id _)
      ((Category.id_comp _).trans (G.map_id a)) (Category.id_comp _)]

/-- A lax tight transformation between normal lax double functors intertwines preserved companion
counit cells with the unit cell of `τ.app b`. -/
theorem appLoose_mapCompanion_vcomp_counit {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (τ.appLoose C.loose) (G.mapCompanion C).counit
        (τ.naturality f).symm (Category.comp_id (τ.app b)) =
      vcomp (F.mapCompanion C).counit (unitCell (τ.app b)) rfl (Category.id_comp (τ.app b)) := by
  have hnat : vcomp (τ.appLoose C.loose) (G.mapCell C.counit) (τ.naturality f).symm
      ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b))) =
      vcomp (F.mapCell C.counit) (τ.appLoose (looseId b)) rfl ((τ.naturality (𝟙 b)).trans
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))) := by
    have hc := congrArg (Cell.cast · (τ.naturality f).symm
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b))))
      (τ.naturality_cell C.counit).symm
    simpa only [PseudoDoubleCategory.cast_vcomp] using hc
  have hinv := GlobularIso.inv_naturality (F.mapUnitIso b) (G.mapUnitIso b)
    (unitCell (τ.app b)) (τ.appLoose (looseId b))
    (by simpa only [LaxDoubleFunctor.mapUnitIso_hom] using (τ.mapUnit_compat b).symm)
  dsimp only [LaxDoubleFunctor.mapCompanion]
  rw [← PseudoDoubleCategory.vcomp_assoc (τ.appLoose C.loose) (G.mapCell C.counit)
      (G.mapUnitIso b).inv (hf₁₂ := (τ.naturality f).symm)
      (hg₁₂ := (congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))
      (hf₂₃ := Category.comp_id _) (hg₂₃ := (Category.comp_id _).trans (G.map_id b))
      (hf := Category.comp_id (F.map f ≫ τ.app b)) (hg := Category.comp_id (τ.app b))
      (hf' := (τ.naturality f).symm) (hg' := Category.comp_id (τ.app b)), hnat,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (τ.appLoose (looseId b))
      (G.mapUnitIso b).inv (hf₁₂ := rfl) (hg₁₂ := (τ.naturality (𝟙 b)).trans
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b))))
      (hf₂₃ := Category.comp_id (τ.app b)) (hg₂₃ := Category.comp_id (τ.app b)), hinv,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (F.mapUnitIso b).inv
      (unitCell (τ.app b)) (hf₁₂ := Category.comp_id _)
      (hg₁₂ := (Category.comp_id _).trans (F.map_id b))]

/-- For a lax tight transformation `τ : LaxTightTrans F G` between normal lax double functors,
`τ.appLoose C.loose` equals the canonical cell induced by the naturality square of `τ` at `f`. -/
theorem appLoose_mapCompanion_eq_cellOfCommSq {a b : D} {f : a ⟶ b} (C : Companion f) :
    τ.appLoose C.loose =
      Companion.cellOfCommSq (F.mapCompanion C) (G.mapCompanion C) (τ.naturality f) :=
  Companion.eq_cellOfCommSq_of_unit (F.mapCompanion C) (G.mapCompanion C) (τ.naturality f)
    (τ.appLoose C.loose) (τ.unit_vcomp_appLoose_mapCompanion C)

/-- Sliding `τ.appLoose C.loose` along companions `H : Companion (τ.app a)` and
`K : Companion (τ.app b)` gives `uniqueUpToIso.hom` for the naturality square `(F.map f, G.map f)`
of `τ`. -/
theorem slide_appLoose_mapCompanion_eq_uniqueUpToIso_hom {a b : D} {f : a ⟶ b} (C : Companion f)
    (H : Companion (τ.app a)) (K : Companion (τ.app b)) :
    vcomp (leftUnitorInv ((F.mapCompanion C).loose ⊙ K.loose))
        (PseudoDoubleCategoryStruct.hcomp H.unit
          (vcomp (PseudoDoubleCategoryStruct.hcomp (τ.appLoose C.loose) K.counit)
            (rightUnitor (G.mapCompanion C).loose) (Category.comp_id _) (Category.comp_id _)))
        (Category.id_comp _) (Category.id_comp _) =
      ((((F.mapCompanion C).comp K).cast (τ.naturality f)).uniqueUpToIso
        (H.comp (G.mapCompanion C))).hom := by
  rw [τ.appLoose_mapCompanion_eq_cellOfCommSq C]
  exact Companion.slide_cellOfCommSq_eq_uniqueUpToIso_hom (F.mapCompanion C) (G.mapCompanion C)
    H K (τ.naturality f)

/-- A lax tight transformation between normal lax double functors intertwines preserved conjoint
unit cells with the unit cell of `τ.app a`. -/
theorem unit_vcomp_appLoose_mapConjoint {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)) =
      vcomp (unitCell (τ.app a)) (G.mapConjoint C).unit
        rfl (Category.comp_id (τ.app a)) := by
  dsimp only [LaxDoubleFunctor.mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (F.mapCell C.unit) (τ.appLoose C.loose)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := (Category.id_comp _).trans (F.map_id a))
      (hf₂₃ := τ.naturality f) (hg₂₃ := τ.naturality (𝟙 a))
      (hf := τ.naturality f) (hg := Category.id_comp (τ.app a))
      (hf' := Category.id_comp (τ.app a ≫ G.map f))
      (hg' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a)))),
    τ.naturality_cell C.unit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnit a) (τ.appLoose (looseId a)) (G.mapCell C.unit)
      (hf₁₂ := Category.id_comp (τ.app a)) (hg₁₂ := Category.id_comp (τ.app a))
      (hf₂₃ := rfl) (hg₂₃ := rfl) (hf := rfl)
      (hg := (congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a)))
      (hf' := Category.id_comp (τ.app a ≫ G.map f)) (hg' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a)))),
    τ.mapUnit_compat a,
    PseudoDoubleCategory.vcomp_assoc (unitCell (τ.app a)) (G.mapUnit a) (G.mapCell C.unit)
      (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _) ((Category.id_comp _).trans (G.map_id a))]

/-- A lax tight transformation between normal lax double functors intertwines preserved conjoint
counit cells with the unit cell of `τ.app b`. -/
theorem appLoose_mapConjoint_vcomp_counit {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (τ.appLoose C.loose) (G.mapConjoint C).counit
        (Category.comp_id (τ.app b)) (τ.naturality f).symm =
      vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
        (Category.id_comp (τ.app b)) rfl := by
  have hnat : vcomp (τ.appLoose C.loose) (G.mapCell C.counit)
      ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))
      (τ.naturality f).symm =
      vcomp (F.mapCell C.counit) (τ.appLoose (looseId b)) ((τ.naturality (𝟙 b)).trans
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))) rfl := by
    have hc := congrArg (Cell.cast ·
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))
        (τ.naturality f).symm) (τ.naturality_cell C.counit).symm
    simpa only [PseudoDoubleCategory.cast_vcomp] using hc
  have hinv := GlobularIso.inv_naturality (F.mapUnitIso b) (G.mapUnitIso b)
    (unitCell (τ.app b)) (τ.appLoose (looseId b))
    (by simpa only [LaxDoubleFunctor.mapUnitIso_hom] using (τ.mapUnit_compat b).symm)
  dsimp only [LaxDoubleFunctor.mapConjoint]
  rw [← PseudoDoubleCategory.vcomp_assoc (τ.appLoose C.loose) (G.mapCell C.counit)
      (G.mapUnitIso b).inv
      (hf₁₂ := (congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))
      (hg₁₂ := (τ.naturality f).symm)
      (hf₂₃ := (Category.comp_id _).trans (G.map_id b)) (hg₂₃ := Category.comp_id _)
      (hf := Category.comp_id (τ.app b)) (hg := Category.comp_id (F.map f ≫ τ.app b))
      (hf' := Category.comp_id (τ.app b)) (hg' := (τ.naturality f).symm), hnat,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (τ.appLoose (looseId b))
      (G.mapUnitIso b).inv (hf₁₂ := (τ.naturality (𝟙 b)).trans
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b))))
      (hg₁₂ := rfl) (hf₂₃ := Category.comp_id (τ.app b)) (hg₂₃ := Category.comp_id (τ.app b)),
    hinv, ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (F.mapUnitIso b).inv
      (unitCell (τ.app b)) (hf₁₂ := (Category.comp_id _).trans (F.map_id b))
      (hg₁₂ := Category.comp_id _)]

/-- For a lax tight transformation `τ : LaxTightTrans F G` between normal lax double functors,
`τ.appLoose C.loose` equals the canonical conjoint cell induced by the naturality square of `τ`
at `f`. -/
theorem appLoose_mapConjoint_eq_cellOfCommSq {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    τ.appLoose C.loose =
      Conjoint.cellOfCommSq (F.mapConjoint C) (G.mapConjoint C) (τ.naturality f) :=
  Conjoint.eq_cellOfCommSq_of_unit (F.mapConjoint C) (G.mapConjoint C) (τ.naturality f)
    (τ.appLoose C.loose) (τ.unit_vcomp_appLoose_mapConjoint C)

/-- Sliding `τ.appLoose C.loose` along conjoints `H : Conjoint (τ.app a)` and
`K : Conjoint (τ.app b)` gives `uniqueUpToIso.hom` for the naturality square `(F.map f, G.map f)`
of `τ`. -/
theorem slide_appLoose_mapConjoint_eq_uniqueUpToIso_hom {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (H : Conjoint (τ.app a)) (K : Conjoint (τ.app b)) :
    vcomp (rightUnitorInv (K.loose ⊙ (F.mapConjoint C).loose))
        (PseudoDoubleCategoryStruct.hcomp
          (vcomp (PseudoDoubleCategoryStruct.hcomp K.counit (τ.appLoose C.loose))
            (leftUnitor (G.mapConjoint C).loose) (Category.comp_id _) (Category.comp_id _))
          H.unit)
        (Category.id_comp _) (Category.id_comp _) =
      ((((F.mapConjoint C).comp K).cast (τ.naturality f)).uniqueUpToIso
        (H.comp (G.mapConjoint C))).hom := by
  rw [τ.appLoose_mapConjoint_eq_cellOfCommSq C]
  exact Conjoint.slide_cellOfCommSq_eq_uniqueUpToIso_hom (F.mapConjoint C) (G.mapConjoint C)
    H K (τ.naturality f)

end

end LaxTightTrans

/-! ### Compatibility of oplax tight transformations -/

namespace OplaxTightTrans

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {F G : OplaxDoubleFunctor D E} [F.IsNormal] [G.IsNormal] (τ : OplaxTightTrans F G)

/-- An oplax tight transformation between normal oplax double functors intertwines preserved
companion unit cells with the unit cell of `τ.app a`. -/
theorem unit_vcomp_appLoose_mapCompanion {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (F.mapCompanion C).unit (τ.appLoose C.loose)
        (Category.id_comp (τ.app a)) (τ.naturality f) =
      vcomp (unitCell (τ.app a)) (G.mapCompanion C).unit
        (Category.comp_id (τ.app a)) rfl := by
  have hinv := GlobularIso.inv_naturality (F.mapUnitIso a) (G.mapUnitIso a)
    (τ.appLoose (looseId a)) (unitCell (τ.app a))
    (by simpa only [OplaxDoubleFunctor.mapUnitIso_hom] using τ.mapUnit_compat a)
  dsimp only [OplaxDoubleFunctor.mapCompanion]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C.unit) (τ.appLoose C.loose)
      (hf₁₂ := (Category.id_comp _).trans (F.map_id a)) (hg₁₂ := Category.id_comp _)
      (hf₂₃ := τ.naturality (𝟙 a)) (hg₂₃ := τ.naturality f)
      (hf := Category.id_comp (τ.app a)) (hg := τ.naturality f)
      (hf' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a))))
      (hg' := Category.id_comp (τ.app a ≫ G.map f)),
    τ.naturality_cell C.unit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (τ.appLoose (looseId a))
      (G.mapCell C.unit)
      (hf₁₂ := Category.id_comp (τ.app a)) (hg₁₂ := Category.id_comp (τ.app a))
      (hf₂₃ := rfl) (hg₂₃ := rfl)
      (hf := (congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a))) (hg := rfl)
      (hf' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a))))
      (hg' := Category.id_comp (τ.app a ≫ G.map f)),
    ← hinv,
    PseudoDoubleCategory.vcomp_assoc (unitCell (τ.app a)) (G.mapUnitIso a).inv (G.mapCell C.unit)
      (Category.comp_id _) (Category.comp_id _)
      ((Category.id_comp _).trans (G.map_id a)) (Category.id_comp _)]

/-- An oplax tight transformation between normal oplax double functors intertwines preserved
companion counit cells with the unit cell of `τ.app b`. -/
theorem appLoose_mapCompanion_vcomp_counit {a b : D} {f : a ⟶ b} (C : Companion f) :
    vcomp (τ.appLoose C.loose) (G.mapCompanion C).counit
        (τ.naturality f).symm (Category.comp_id (τ.app b)) =
      vcomp (F.mapCompanion C).counit (unitCell (τ.app b))
        rfl (Category.id_comp (τ.app b)) := by
  have hnat : vcomp (τ.appLoose C.loose) (G.mapCell C.counit) (τ.naturality f).symm
      ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b))) =
      vcomp (F.mapCell C.counit) (τ.appLoose (looseId b)) rfl ((τ.naturality (𝟙 b)).trans
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))) := by
    have hc := congrArg (Cell.cast · (τ.naturality f).symm
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b))))
      (τ.naturality_cell C.counit).symm
    simpa only [PseudoDoubleCategory.cast_vcomp] using hc
  dsimp only [OplaxDoubleFunctor.mapCompanion]
  rw [← PseudoDoubleCategory.vcomp_assoc (τ.appLoose C.loose) (G.mapCell C.counit) (G.mapUnit b)
      (hf₁₂ := (τ.naturality f).symm)
      (hg₁₂ := (congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))
      (hf₂₃ := Category.comp_id _) (hg₂₃ := (Category.comp_id _).trans (G.map_id b))
      (hf := Category.comp_id (F.map f ≫ τ.app b)) (hg := Category.comp_id (τ.app b))
      (hf' := (τ.naturality f).symm) (hg' := Category.comp_id (τ.app b)), hnat,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (τ.appLoose (looseId b)) (G.mapUnit b)
      (hf₁₂ := rfl) (hg₁₂ := (τ.naturality (𝟙 b)).trans
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b))))
      (hf₂₃ := Category.comp_id (τ.app b)) (hg₂₃ := Category.comp_id (τ.app b)),
    τ.mapUnit_compat b, ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (F.mapUnit b)
      (unitCell (τ.app b)) (hf₁₂ := Category.comp_id _)
      (hg₁₂ := (Category.comp_id _).trans (F.map_id b))]

/-- For an oplax tight transformation `τ : OplaxTightTrans F G` between normal oplax double
functors, `τ.appLoose C.loose` equals the canonical cell induced by the naturality square of `τ`
at `f`. -/
theorem appLoose_mapCompanion_eq_cellOfCommSq {a b : D} {f : a ⟶ b} (C : Companion f) :
    τ.appLoose C.loose =
      Companion.cellOfCommSq (F.mapCompanion C) (G.mapCompanion C) (τ.naturality f) :=
  Companion.eq_cellOfCommSq_of_unit (F.mapCompanion C) (G.mapCompanion C) (τ.naturality f)
    (τ.appLoose C.loose) (τ.unit_vcomp_appLoose_mapCompanion C)

/-- Sliding `τ.appLoose C.loose` along companions `H : Companion (τ.app a)` and
`K : Companion (τ.app b)` gives `uniqueUpToIso.hom` for the naturality square `(F.map f, G.map f)`
of `τ`. -/
theorem slide_appLoose_mapCompanion_eq_uniqueUpToIso_hom {a b : D} {f : a ⟶ b} (C : Companion f)
    (H : Companion (τ.app a)) (K : Companion (τ.app b)) :
    vcomp (leftUnitorInv ((F.mapCompanion C).loose ⊙ K.loose))
        (PseudoDoubleCategoryStruct.hcomp H.unit
          (vcomp (PseudoDoubleCategoryStruct.hcomp (τ.appLoose C.loose) K.counit)
            (rightUnitor (G.mapCompanion C).loose)
            (Category.comp_id _) (Category.comp_id _)))
        (Category.id_comp _) (Category.id_comp _) =
      ((((F.mapCompanion C).comp K).cast (τ.naturality f)).uniqueUpToIso
        (H.comp (G.mapCompanion C))).hom := by
  rw [τ.appLoose_mapCompanion_eq_cellOfCommSq C]
  exact Companion.slide_cellOfCommSq_eq_uniqueUpToIso_hom (F.mapCompanion C) (G.mapCompanion C)
    H K (τ.naturality f)

/-- An oplax tight transformation between normal oplax double functors intertwines preserved
conjoint unit cells with the unit cell of `τ.app a`. -/
theorem unit_vcomp_appLoose_mapConjoint {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (F.mapConjoint C).unit (τ.appLoose C.loose)
        (τ.naturality f) (Category.id_comp (τ.app a)) =
      vcomp (unitCell (τ.app a)) (G.mapConjoint C).unit
        rfl (Category.comp_id (τ.app a)) := by
  have hinv := GlobularIso.inv_naturality (F.mapUnitIso a) (G.mapUnitIso a)
    (τ.appLoose (looseId a)) (unitCell (τ.app a))
    (by simpa only [OplaxDoubleFunctor.mapUnitIso_hom] using τ.mapUnit_compat a)
  dsimp only [OplaxDoubleFunctor.mapConjoint]
  rw [PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (F.mapCell C.unit) (τ.appLoose C.loose)
      (hf₁₂ := Category.id_comp _) (hg₁₂ := (Category.id_comp _).trans (F.map_id a))
      (hf₂₃ := τ.naturality f) (hg₂₃ := τ.naturality (𝟙 a))
      (hf := τ.naturality f) (hg := Category.id_comp (τ.app a))
      (hf' := Category.id_comp (τ.app a ≫ G.map f))
      (hg' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a)))),
    τ.naturality_cell C.unit,
    ← PseudoDoubleCategory.vcomp_assoc (F.mapUnitIso a).inv (τ.appLoose (looseId a))
      (G.mapCell C.unit)
      (hf₁₂ := Category.id_comp (τ.app a)) (hg₁₂ := Category.id_comp (τ.app a))
      (hf₂₃ := rfl) (hg₂₃ := rfl) (hf := rfl)
      (hg := (congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a)))
      (hf' := Category.id_comp (τ.app a ≫ G.map f)) (hg' := (Category.id_comp _).trans
        ((congrArg (τ.app a ≫ ·) (G.map_id a)).trans (Category.comp_id (τ.app a)))),
    ← hinv,
    PseudoDoubleCategory.vcomp_assoc (unitCell (τ.app a)) (G.mapUnitIso a).inv (G.mapCell C.unit)
      (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _) ((Category.id_comp _).trans (G.map_id a))]

/-- An oplax tight transformation between normal oplax double functors intertwines preserved
conjoint counit cells with the unit cell of `τ.app b`. -/
theorem appLoose_mapConjoint_vcomp_counit {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    vcomp (τ.appLoose C.loose) (G.mapConjoint C).counit
        (Category.comp_id (τ.app b)) (τ.naturality f).symm =
      vcomp (F.mapConjoint C).counit (unitCell (τ.app b))
        (Category.id_comp (τ.app b)) rfl := by
  have hnat : vcomp (τ.appLoose C.loose) (G.mapCell C.counit)
      ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))
      (τ.naturality f).symm =
      vcomp (F.mapCell C.counit) (τ.appLoose (looseId b)) ((τ.naturality (𝟙 b)).trans
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))) rfl := by
    have hc := congrArg (Cell.cast ·
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))
        (τ.naturality f).symm) (τ.naturality_cell C.counit).symm
    simpa only [PseudoDoubleCategory.cast_vcomp] using hc
  dsimp only [OplaxDoubleFunctor.mapConjoint]
  rw [← PseudoDoubleCategory.vcomp_assoc (τ.appLoose C.loose) (G.mapCell C.counit) (G.mapUnit b)
      (hf₁₂ := (congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b)))
      (hg₁₂ := (τ.naturality f).symm)
      (hf₂₃ := (Category.comp_id _).trans (G.map_id b)) (hg₂₃ := Category.comp_id _)
      (hf := Category.comp_id (τ.app b)) (hg := Category.comp_id (F.map f ≫ τ.app b))
      (hf' := Category.comp_id (τ.app b)) (hg' := (τ.naturality f).symm), hnat,
    PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (τ.appLoose (looseId b)) (G.mapUnit b)
      (hf₁₂ := (τ.naturality (𝟙 b)).trans
        ((congrArg (τ.app b ≫ ·) (G.map_id b)).trans (Category.comp_id (τ.app b))))
      (hg₁₂ := rfl) (hf₂₃ := Category.comp_id (τ.app b)) (hg₂₃ := Category.comp_id (τ.app b)),
    τ.mapUnit_compat b, ← PseudoDoubleCategory.vcomp_assoc (F.mapCell C.counit) (F.mapUnit b)
      (unitCell (τ.app b)) (hf₁₂ := (Category.comp_id _).trans (F.map_id b))
      (hg₁₂ := Category.comp_id _)]

/-- For an oplax tight transformation `τ : OplaxTightTrans F G` between normal oplax double
functors, `τ.appLoose C.loose` equals the canonical conjoint cell induced by the naturality square
of `τ` at `f`. -/
theorem appLoose_mapConjoint_eq_cellOfCommSq {a b : D} {f : a ⟶ b} (C : Conjoint f) :
    τ.appLoose C.loose =
      Conjoint.cellOfCommSq (F.mapConjoint C) (G.mapConjoint C) (τ.naturality f) :=
  Conjoint.eq_cellOfCommSq_of_unit (F.mapConjoint C) (G.mapConjoint C) (τ.naturality f)
    (τ.appLoose C.loose) (τ.unit_vcomp_appLoose_mapConjoint C)

/-- Sliding `τ.appLoose C.loose` along conjoints `H : Conjoint (τ.app a)` and
`K : Conjoint (τ.app b)` gives `uniqueUpToIso.hom` for the naturality square `(F.map f, G.map f)`
of `τ`. -/
theorem slide_appLoose_mapConjoint_eq_uniqueUpToIso_hom {a b : D} {f : a ⟶ b} (C : Conjoint f)
    (H : Conjoint (τ.app a)) (K : Conjoint (τ.app b)) :
    vcomp (rightUnitorInv (K.loose ⊙ (F.mapConjoint C).loose))
        (PseudoDoubleCategoryStruct.hcomp
          (vcomp (PseudoDoubleCategoryStruct.hcomp K.counit (τ.appLoose C.loose))
            (leftUnitor (G.mapConjoint C).loose) (Category.comp_id _) (Category.comp_id _))
          H.unit)
        (Category.id_comp _) (Category.id_comp _) =
      ((((F.mapConjoint C).comp K).cast (τ.naturality f)).uniqueUpToIso
        (H.comp (G.mapConjoint C))).hom := by
  rw [τ.appLoose_mapConjoint_eq_cellOfCommSq C]
  exact Conjoint.slide_cellOfCommSq_eq_uniqueUpToIso_hom (F.mapConjoint C) (G.mapConjoint C)
    H K (τ.naturality f)

end

end OplaxTightTrans

end TauCeti
