/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.BeckChevalley
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Sliding.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Square comparison cells and the loose-composite Beck–Chevalley formula

A commuting square `s : CommSq h f p u` (`h ≫ p = f ≫ u`) of tight arrows in a pseudo double
category `D` with chosen conjoints `f^*`, `p^*` and companions `h_!`, `u_!` determines a canonical
globular cell
```text
commSqComparison : f^* ⊙ h_! ⇒ u_! ⊙ p^*.
```
This file constructs `TauCeti.commSqComparison` directly from the universal cells of one-sided
restriction and extension (without requiring an equipment), and proves its equivalent
characterizations:

* left one-sided pasting
  (`TauCeti.ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell`),
* right one-sided pasting
  (`TauCeti.ofCompanionRight_cell_vcomp_commSqComparison_vcomp_ofConjointRight_cell`),
* symmetric four-cell pasting (`TauCeti.hcomp_unit_vcomp_commSqComparison_vcomp_hcomp_counit`),
* identification with `Restriction.beckChevalley` (`TauCeti.commSqComparison_eq_beckChevalley`),
* compatibility with `TauCeti.slideConjointEquiv` and `Bicategory.mateEquiv`
  (`TauCeti.commSqComparison_eq_mateEquiv`).

Conjugating by the canonical five-factor rebracketing isomorphism `TauCeti.fiveFactorReassoc`, we
prove that the Beck–Chevalley comparison `∐_{f,g} ((h, k)^* m) ⇒ (u, v)^* (∐_{p,q} m)` for a pair
of commuting squares `s`, `t` equals the loose composite of `commSqComparison s`, `cellId m`, and
`commSqComparison t.flip` (`TauCeti.Restriction.beckChevalley_ofCompanionConjoint_eq` and
`TauCeti.IsEquipment.beckChevalley_eq_hcomp`). In particular, it is invertible whenever both square
comparison cells are invertible.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Theorem 4.1 and §5.
* M. Lambert, *Quantification in double-categorical database schemas*,
  [arXiv:2608.00913v2](https://arxiv.org/abs/2608.00913v2), Discussion 5.4.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open CategoryTheory.Category (id_comp comp_id)
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

/-! ### Helper factorizations of unit and counit pastings -/

section UnitCounitHelpers

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

private theorem isIsoCell_inv {a b : D} {m n : Loose a b} (e : GlobularIso m n) :
    IsIsoCell e.inv := by
  rw [← CellIso.symm_hom]
  exact e.symm.isIsoCell

private theorem hcomp_unit_eq_unit_vcomp_ofConjointLeft {a' a x' : D}
    {h : a' ⟶ a} {f : a' ⟶ x'} (F' : Conjoint f) (H : Companion h) :
    vcomp (leftUnitorInv (looseId a')) (hcomp F'.unit H.unit) (id_comp f) (id_comp h) =
      vcomp H.unit (Extension.ofConjointLeft F' H.loose).cell (id_comp f) (comp_id h) := by
  have hcore : vcomp (leftUnitorInv (looseId a')) (hcomp F'.unit H.unit) (id_comp f) (id_comp h) =
        vcomp H.unit (vcomp (leftUnitorInv H.loose) (hcomp F'.unit (cellId H.loose))
            (id_comp f) (id_comp (𝟙 a)))
          (id_comp f) (comp_id h) := by
    rw [← vcomp_assoc H.unit (leftUnitorInv H.loose)
        (hcomp F'.unit (cellId H.loose)) (f₁₂ := 𝟙 a') (g₁₂ := h)
        (f₂₃ := f) (g₂₃ := 𝟙 a),
      leftUnitorInv_naturality H.unit, vcomp_assoc (leftUnitorInv (looseId a'))
        (hcomp (unitCell (𝟙 a')) H.unit) (hcomp F'.unit (cellId H.loose))
        (f₂₃ := f) (g₂₃ := h),
      unitCell_id, ← interchange (hf := id_comp f) (hg := id_comp (𝟙 a')) (hh := comp_id h),
      id_vcomp, vcomp_id]
  exact hcore.trans (congrArg (vcomp H.unit · (id_comp f) (comp_id h))
      (Extension.ofConjointLeft_cell F' H.loose).symm)

private theorem hcomp_counit_eq_ofCompanionLeft_vcomp_counit {a x' x : D}
    {u : x' ⟶ x} {p : a ⟶ x} (U : Companion u) (P' : Conjoint p) :
    vcomp (hcomp U.counit P'.counit) (leftUnitor (looseId x)) (comp_id u) (comp_id p) =
      vcomp (Restriction.ofCompanionLeft U P'.loose).cell P'.counit (comp_id u) (id_comp p) := by
  dsimp only [Restriction.ofCompanionLeft]
  rw [vcomp_assoc (hcomp U.counit (cellId P'.loose)) (leftUnitor P'.loose)
      P'.counit (f₁₂ := u) (g₁₂ := 𝟙 a) (f₂₃ := 𝟙 x) (g₂₃ := p),
    ← leftUnitor_naturality P'.counit, ← vcomp_assoc (hcomp U.counit (cellId P'.loose))
      (hcomp (unitCell (𝟙 x)) P'.counit) (leftUnitor (looseId x))
      (f₁₂ := u) (g₁₂ := p),
    unitCell_id, ← interchange (hf := comp_id u) (hg := comp_id (𝟙 x)) (hh := id_comp p),
    vcomp_id, id_vcomp]

private theorem hcomp_unit_eq_unit_vcomp_ofCompanionRight {a' a x' : D}
    {h : a' ⟶ a} {f : a' ⟶ x'} (F' : Conjoint f) (H : Companion h) :
    vcomp (leftUnitorInv (looseId a')) (hcomp F'.unit H.unit) (id_comp f) (id_comp h) =
      vcomp F'.unit (Extension.ofCompanionRight F'.loose H).cell (comp_id f) (id_comp h) := by
  have hcore : vcomp (leftUnitorInv (looseId a')) (hcomp F'.unit H.unit) (id_comp f) (id_comp h) =
        vcomp F'.unit (vcomp (rightUnitorInv F'.loose) (hcomp (cellId F'.loose) H.unit)
            (id_comp (𝟙 x')) (id_comp h))
          (comp_id f) (id_comp h) := by
    rw [← vcomp_assoc F'.unit (rightUnitorInv F'.loose)
        (hcomp (cellId F'.loose) H.unit) (f₁₂ := f) (g₁₂ := 𝟙 a')
        (f₂₃ := 𝟙 x') (g₂₃ := h),
      rightUnitorInv_naturality F'.unit, vcomp_assoc (rightUnitorInv (looseId a'))
        (hcomp F'.unit (unitCell (𝟙 a'))) (hcomp (cellId F'.loose) H.unit)
        (f₂₃ := f) (g₂₃ := h),
      unitCell_id, ← interchange (hf := comp_id f) (hg := id_comp (𝟙 a')) (hh := id_comp h),
      vcomp_id, id_vcomp, leftUnitorInv_looseId_eq_rightUnitorInv_looseId]
  exact hcore.trans (congrArg (vcomp F'.unit · (comp_id f) (id_comp h))
      (Extension.ofCompanionRight_cell F'.loose H).symm)

private theorem hcomp_counit_eq_ofConjointRight_vcomp_counit {a x' x : D}
    {u : x' ⟶ x} {p : a ⟶ x} (U : Companion u) (P' : Conjoint p) :
    vcomp (hcomp U.counit P'.counit) (leftUnitor (looseId x)) (comp_id u) (comp_id p) =
      vcomp (Restriction.ofConjointRight U.loose P').cell U.counit (id_comp u) (comp_id p) := by
  have hcore : vcomp (hcomp U.counit P'.counit) (leftUnitor (looseId x)) (comp_id u) (comp_id p) =
        vcomp (vcomp (hcomp (cellId U.loose) P'.counit) (rightUnitor U.loose)
            (comp_id (𝟙 x')) (comp_id p))
          U.counit (id_comp u) (comp_id p) := by
    rw [vcomp_assoc (hcomp (cellId U.loose) P'.counit) (rightUnitor U.loose)
        U.counit (f₁₂ := 𝟙 x') (g₁₂ := p) (f₂₃ := u) (g₂₃ := 𝟙 x),
      ← rightUnitor_naturality U.counit, ← vcomp_assoc (hcomp (cellId U.loose) P'.counit)
        (hcomp U.counit (unitCell (𝟙 x))) (rightUnitor (looseId x))
        (f₁₂ := u) (g₁₂ := p),
      unitCell_id, ← interchange (hf := id_comp u) (hg := comp_id (𝟙 x)) (hh := comp_id p),
      id_vcomp, vcomp_id, leftUnitor_looseId_eq_rightUnitor_looseId]
  exact hcore.trans (congrArg (vcomp · U.counit (id_comp u) (comp_id p))
      (Restriction.ofConjointRight_cell U.loose P').symm)

end UnitCounitHelpers

/-! ### Square comparison cells (choice-free) -/

section CommSqComparison

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
  {a' a x' x : D} {h : a' ⟶ a} {f : a' ⟶ x'} {p : a ⟶ x} {u : x' ⟶ x}

/-- The canonical comparison cell `f^* ⊙ h_! ⇒ u_! ⊙ p^*` associated to a commuting square
`s : CommSq h f p u` (`h ≫ p = f ≫ u`) and chosen conjoints `F'`, `P'` and companions `H`, `U`. -/
def commSqComparison (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose) :=
  (Restriction.ofCompanionLeft U P'.loose).lift ((Extension.ofConjointLeft F' H.loose).desc
      (vcomp H.counit P'.unit s.w (id_comp (𝟙 a)))
      rfl (id_comp (𝟙 a)))
    (id_comp u) (id_comp (𝟙 a))

/-- Left one-sided pasting characterization of `commSqComparison`. -/
theorem ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) :
    vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp (commSqComparison F' H U P' s) (Restriction.ofCompanionLeft U P'.loose).cell
          (id_comp u) (id_comp (𝟙 a)))
        rfl (id_comp (𝟙 a)) =
      vcomp H.counit P'.unit s.w (id_comp (𝟙 a)) :=
  (congrArg (vcomp (Extension.ofConjointLeft F' H.loose).cell · rfl (id_comp (𝟙 a)))
      ((Restriction.ofCompanionLeft U P'.loose).lift_vcomp _ (id_comp u) (id_comp (𝟙 a)))).trans
    ((Extension.ofConjointLeft F' H.loose).vcomp_desc _ rfl (id_comp (𝟙 a)))

/-- The left one-sided pasting equation uniquely determines `commSqComparison`. -/
theorem commSqComparison_unique_left
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) (β : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose))
    (hβ : vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp β (Restriction.ofCompanionLeft U P'.loose).cell (id_comp u) (id_comp (𝟙 a)))
        rfl (id_comp (𝟙 a)) =
      vcomp H.counit P'.unit s.w (id_comp (𝟙 a))) :
    β = commSqComparison F' H U P' s := by
  apply IsCartesianCell.vcomp_ext (Restriction.ofCompanionLeft U P'.loose).cell
    (id_comp u) (id_comp (𝟙 a))
  apply IsOpcartesianCell.vcomp_ext (Extension.ofConjointLeft F' H.loose).cell rfl (id_comp (𝟙 a))
  exact hβ.trans
    (ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell F' H U P' s).symm

private theorem symmetric_pasting_eq_left
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) (β : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose)) :
    vcomp (vcomp (leftUnitorInv (looseId a')) (hcomp F'.unit H.unit) (id_comp f) (id_comp h))
      (vcomp β (vcomp (hcomp U.counit P'.counit) (leftUnitor (looseId x)) (comp_id u) (comp_id p))
        (id_comp u) (id_comp p))
      s.w.symm rfl =
    vcomp H.unit (vcomp (vcomp (Extension.ofConjointLeft F' H.loose).cell
          (vcomp β (Restriction.ofCompanionLeft U P'.loose).cell (id_comp u) (id_comp (𝟙 a)))
          rfl (id_comp (𝟙 a)))
        P'.counit (comp_id (f ≫ u)) (id_comp p))
      (by rw [id_comp, ← s.w]) rfl := by
  rw [hcomp_unit_eq_unit_vcomp_ofConjointLeft, hcomp_counit_eq_ofCompanionLeft_vcomp_counit]
  have h1 : vcomp (vcomp H.unit (Extension.ofConjointLeft F' H.loose).cell (id_comp f) (comp_id h))
        (vcomp β (vcomp (Restriction.ofCompanionLeft U P'.loose).cell P'.counit
            (comp_id u) (id_comp p))
          (id_comp u) (id_comp p))
        s.w.symm rfl =
      vcomp H.unit (vcomp (Extension.ofConjointLeft F' H.loose).cell (vcomp β
            (vcomp (Restriction.ofCompanionLeft U P'.loose).cell P'.counit (comp_id u) (id_comp p))
            (id_comp u) (id_comp p))
          rfl (id_comp p))
        (by rw [id_comp, ← s.w]) rfl :=
    vcomp_assoc H.unit (Extension.ofConjointLeft F' H.loose).cell _
      (id_comp f) (comp_id h) rfl (id_comp p)
      s.w.symm rfl (by rw [id_comp, ← s.w]) rfl
  refine h1.trans (congrArg (vcomp H.unit · _ rfl) ?_)
  let eL : Cell H.loose (F'.loose ⊙ H.loose) f (𝟙 a) :=
    (Extension.ofConjointLeft F' H.loose).cell
  let rL : Cell (U.loose ⊙ P'.loose) P'.loose u (𝟙 a) :=
    (Restriction.ofCompanionLeft U P'.loose).cell
  change vcomp eL (vcomp β (vcomp rL P'.counit (comp_id u) (id_comp p))
        (id_comp u) (id_comp p)) rfl (id_comp p) =
      vcomp (vcomp eL (vcomp β rL (id_comp u) (id_comp (𝟙 a)))
        rfl (id_comp (𝟙 a))) P'.counit (comp_id (f ≫ u)) (id_comp p)
  rw [vcomp_assoc_globular_left β rL P'.counit (comp_id u) (id_comp p) (id_comp u) (id_comp p)]
  exact (vcomp_assoc eL (vcomp β rL (id_comp u) (id_comp (𝟙 a))) P'.counit
    rfl (id_comp (𝟙 a)) (comp_id u) (id_comp p)
    (comp_id (f ≫ u)) (id_comp p) rfl (id_comp p)).symm

private theorem symmetric_pasting_eq_right
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) (β : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose)) :
    vcomp (vcomp (leftUnitorInv (looseId a')) (hcomp F'.unit H.unit) (id_comp f) (id_comp h))
      (vcomp β (vcomp (hcomp U.counit P'.counit) (leftUnitor (looseId x)) (comp_id u) (comp_id p))
        (id_comp u) (id_comp p))
      s.w.symm rfl =
    vcomp F'.unit (vcomp (vcomp (Extension.ofCompanionRight F'.loose H).cell
          (vcomp β (Restriction.ofConjointRight U.loose P').cell (id_comp (𝟙 x')) (id_comp p))
          (id_comp (𝟙 x')) rfl)
        U.counit (id_comp u) (comp_id (h ≫ p)))
      s.w.symm (by rw [id_comp]) := by
  rw [hcomp_unit_eq_unit_vcomp_ofCompanionRight, hcomp_counit_eq_ofConjointRight_vcomp_counit]
  have h1 := vcomp_assoc F'.unit (Extension.ofCompanionRight F'.loose H).cell (vcomp β
      (vcomp (Restriction.ofConjointRight U.loose P').cell U.counit (id_comp u) (comp_id p))
      (id_comp u) (id_comp p))
    (comp_id f) (id_comp h) (id_comp u) rfl
    s.w.symm rfl s.w.symm (by rw [id_comp])
  refine h1.trans (congrArg (vcomp F'.unit · s.w.symm (by rw [id_comp])) ?_)
  let eR : Cell F'.loose (F'.loose ⊙ H.loose) (𝟙 x') h :=
    (Extension.ofCompanionRight F'.loose H).cell
  let rR : Cell (U.loose ⊙ P'.loose) U.loose (𝟙 x') p :=
    (Restriction.ofConjointRight U.loose P').cell
  change vcomp eR (vcomp β (vcomp rR U.counit (id_comp u) (comp_id p))
        (id_comp u) (id_comp p)) (id_comp u) rfl =
      vcomp (vcomp eR (vcomp β rR (id_comp (𝟙 x')) (id_comp p))
        (id_comp (𝟙 x')) rfl) U.counit (id_comp u) (comp_id (h ≫ p))
  rw [vcomp_assoc_globular_left β rR U.counit (id_comp u) (comp_id p) (id_comp u) (id_comp p)]
  exact (vcomp_assoc eR (vcomp β rR (id_comp (𝟙 x')) (id_comp p)) U.counit
    (id_comp (𝟙 x')) rfl (id_comp u) (comp_id p)
    (id_comp u) (comp_id (h ≫ p)) (id_comp u) rfl).symm

private theorem unit_vcomp_counit_vcomp_unit_vcomp_counit_left
    (H : Companion h) (P' : Conjoint p) (s : CommSq h f p u) :
    vcomp H.unit (vcomp (vcomp H.counit P'.unit s.w (id_comp (𝟙 a))) P'.counit
          (comp_id (f ≫ u)) (id_comp p))
        (by rw [id_comp, ← s.w]) rfl =
      unitCell (h ≫ p) := by
  rw [vcomp_assoc H.counit P'.unit P'.counit s.w (id_comp (𝟙 a)) (comp_id p) (id_comp p)
      (comp_id (f ≫ u)) (id_comp p) s.w (id_comp p),
    P'.unit_vcomp_counit, ← vcomp_assoc H.unit H.counit (unitCell p)
      (id_comp h) (comp_id h) s.w (id_comp p)
      rfl rfl (by rw [id_comp, ← s.w]) rfl,
    H.unit_vcomp_counit, unitCell_comp h p rfl]

private theorem unit_vcomp_counit_vcomp_unit_vcomp_counit_right
    (F' : Conjoint f) (U : Companion u) (s : CommSq h f p u) :
    vcomp F'.unit (vcomp (vcomp F'.counit U.unit (id_comp (𝟙 x')) s.w.symm) U.counit
          (id_comp u) (comp_id (h ≫ p)))
        s.w.symm (by rw [id_comp]) =
      unitCell (h ≫ p) := by
  rw [vcomp_assoc F'.counit U.unit U.counit (id_comp (𝟙 x')) s.w.symm (id_comp u) (comp_id u)
      (id_comp u) (comp_id (h ≫ p)) (id_comp u) s.w.symm,
    U.unit_vcomp_counit, ← vcomp_assoc F'.unit F'.counit (unitCell u)
      (comp_id f) (id_comp f) (id_comp u) s.w.symm
      s.w.symm s.w.symm s.w.symm (by rw [id_comp]),
    F'.unit_vcomp_counit, unitCell_comp f u s.w.symm]

/-- Symmetric four-cell unit/counit pasting characterization of `commSqComparison`. -/
theorem hcomp_unit_vcomp_commSqComparison_vcomp_hcomp_counit
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) :
    vcomp (vcomp (leftUnitorInv (looseId a')) (hcomp F'.unit H.unit) (id_comp f) (id_comp h))
      (vcomp (commSqComparison F' H U P' s)
        (vcomp (hcomp U.counit P'.counit) (leftUnitor (looseId x)) (comp_id u) (comp_id p))
        (id_comp u) (id_comp p))
      s.w.symm rfl = unitCell (h ≫ p) := by
  rw [symmetric_pasting_eq_left F' H U P' s,
    ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell,
    unit_vcomp_counit_vcomp_unit_vcomp_counit_left H P' s]

/-- The symmetric four-cell pasting equation uniquely determines `commSqComparison`. -/
theorem commSqComparison_unique
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) (β : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose))
    (hβ : vcomp (vcomp (leftUnitorInv (looseId a')) (hcomp F'.unit H.unit) (id_comp f) (id_comp h))
        (vcomp β (vcomp (hcomp U.counit P'.counit) (leftUnitor (looseId x)) (comp_id u) (comp_id p))
          (id_comp u) (id_comp p))
        s.w.symm rfl =
      unitCell (h ≫ p)) :
    β = commSqComparison F' H U P' s := by
  apply commSqComparison_unique_left
  apply IsCartesianCell.vcomp_ext P'.counit (comp_id (f ≫ u)) (id_comp p)
  apply IsOpcartesianCell.vcomp_ext H.unit (by rw [id_comp, ← s.w]) rfl
  rw [← symmetric_pasting_eq_left F' H U P' s, hβ,
    unit_vcomp_counit_vcomp_unit_vcomp_counit_left H P' s]

/-- Right one-sided pasting characterization of `commSqComparison`. -/
theorem ofCompanionRight_cell_vcomp_commSqComparison_vcomp_ofConjointRight_cell
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) :
    vcomp (Extension.ofCompanionRight F'.loose H).cell
        (vcomp (commSqComparison F' H U P' s) (Restriction.ofConjointRight U.loose P').cell
          (id_comp (𝟙 x')) (id_comp p))
        (id_comp (𝟙 x')) rfl =
      vcomp F'.counit U.unit (id_comp (𝟙 x')) s.w.symm := by
  apply IsCartesianCell.vcomp_ext U.counit (id_comp u) (comp_id (h ≫ p))
  apply IsOpcartesianCell.vcomp_ext F'.unit s.w.symm (by rw [id_comp])
  rw [← symmetric_pasting_eq_right F' H U P' s,
    hcomp_unit_vcomp_commSqComparison_vcomp_hcomp_counit,
    unit_vcomp_counit_vcomp_unit_vcomp_counit_right F' U s]

/-- The right one-sided pasting equation uniquely determines `commSqComparison`. -/
theorem commSqComparison_unique_right
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) (β : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose))
    (hβ : vcomp (Extension.ofCompanionRight F'.loose H).cell
        (vcomp β (Restriction.ofConjointRight U.loose P').cell (id_comp (𝟙 x')) (id_comp p))
        (id_comp (𝟙 x')) rfl =
      vcomp F'.counit U.unit (id_comp (𝟙 x')) s.w.symm) :
    β = commSqComparison F' H U P' s := by
  apply commSqComparison_unique
  rw [symmetric_pasting_eq_right F' H U P' s, hβ,
    unit_vcomp_counit_vcomp_unit_vcomp_counit_right F' U s]

/-- `commSqComparison` is the general `Restriction.beckChevalley` comparison for the left
one-sided extension and restriction cells together with the companion and conjoint of `h`, `p`. -/
theorem commSqComparison_eq_beckChevalley
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) :
    commSqComparison F' H U P' s = (Restriction.ofCompanion H).beckChevalley
        (Extension.ofConjoint P')
        (Extension.ofConjointLeft F' H.loose)
        (Restriction.ofCompanionLeft U P'.loose)
        s ⟨by simp⟩ := by
  refine (commSqComparison_unique_left F' H U P' s _ ?_).symm
  have hbc := Restriction.cell_vcomp_beckChevalley_vcomp_cell
    (Restriction.ofCompanion H) (Extension.ofConjoint P')
    (Extension.ofConjointLeft F' H.loose) (Restriction.ofCompanionLeft U P'.loose)
    s ⟨by simp⟩
  rw [Restriction.ofCompanion_cell, Extension.ofConjoint_cell] at hbc
  have hcast : ∀ {f' : a' ⟶ x} {g' : a ⟶ a} (hf : h ≫ p = f') (hg : 𝟙 a ≫ 𝟙 a = g'),
      vcomp (Extension.ofConjointLeft F' H.loose).cell
        (vcomp ((Restriction.ofCompanion H).beckChevalley
            (Extension.ofConjoint P') (Extension.ofConjointLeft F' H.loose)
            (Restriction.ofCompanionLeft U P'.loose) s ⟨by simp⟩)
          (Restriction.ofCompanionLeft U P'.loose).cell
          (id_comp u) (id_comp (𝟙 a)))
        (s.w.symm.trans hf) hg =
      vcomp H.counit P'.unit hf hg := by
    intro f' g' hf hg; cases hf; cases hg; exact hbc
  exact hcast s.w (id_comp (𝟙 a))

/-- Changing the chosen companions and conjoints conjugates `commSqComparison` by their canonical
comparison isomorphisms. -/
theorem commSqComparison_congr
    (F₁' F₂' : Conjoint f) (H₁ H₂ : Companion h) (U₁ U₂ : Companion u) (P₁' P₂' : Conjoint p)
    (s : CommSq h f p u) :
    commSqComparison F₂' H₂ U₂ P₂' s =
      Globular.comp (hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom)
        (Globular.comp (commSqComparison F₁' H₁ U₁ P₁' s)
          (hcomp (U₁.uniqueUpToIso U₂).hom (P₁'.uniqueUpToIso P₂').hom)) := by
  symm
  apply commSqComparison_unique
  have hunit : vcomp (vcomp (leftUnitorInv (looseId a')) (hcomp F₂'.unit H₂.unit)
          (id_comp f) (id_comp h))
        (hcomp (F₂'.uniqueUpToIso F₁').hom (H₂.uniqueUpToIso H₁).hom)
        (comp_id f) (comp_id h) =
      vcomp (leftUnitorInv (looseId a')) (hcomp F₁'.unit H₁.unit) (id_comp f) (id_comp h) := by
    rw [vcomp_assoc (leftUnitorInv (looseId a')) (hcomp F₂'.unit H₂.unit) _ (f₂₃ := f) (g₂₃ := h),
      ← interchange (hf := comp_id f) (hg := comp_id (𝟙 a')) (hh := comp_id h),
      Conjoint.unit_vcomp_uniqueUpToIso_hom, Companion.unit_vcomp_uniqueUpToIso_hom]
  have hcounit : vcomp (hcomp (U₁.uniqueUpToIso U₂).hom (P₁'.uniqueUpToIso P₂').hom)
        (vcomp (hcomp U₂.counit P₂'.counit) (leftUnitor (looseId x)) (comp_id u) (comp_id p))
        (id_comp u) (id_comp p) =
      vcomp (hcomp U₁.counit P₁'.counit) (leftUnitor (looseId x)) (comp_id u) (comp_id p) := by
    rw [← vcomp_assoc _ (hcomp U₂.counit P₂'.counit) (leftUnitor (looseId x)) (f₁₂ := u) (g₁₂ := p),
      ← interchange (hf := id_comp u) (hg := id_comp (𝟙 x)) (hh := id_comp p),
      Companion.uniqueUpToIso_hom_vcomp_counit, Conjoint.uniqueUpToIso_hom_vcomp_counit]
  rw [Globular.comp_def, Globular.comp_def, vcomp_assoc_right_globular_left _ _ _
      (id_comp _) (id_comp _) (id_comp u) (id_comp p),
    vcomp_assoc_right_globular_left _ _ _ (id_comp _) (id_comp _) (id_comp u) (id_comp p), hcounit,
    vcomp_assoc_globular_middle _ _ _ (id_comp u) (id_comp p) s.w.symm rfl,
    hunit, hcomp_unit_vcomp_commSqComparison_vcomp_hcomp_counit]

/-- For a square whose vertical arrows are identities with the canonical `Conjoint.id` choices
and equal horizontal companions `H`, `commSqComparison` is the unitor composite
`leftUnitor H.loose` followed by `rightUnitorInv H.loose`. -/
@[simp]
theorem commSqComparison_id_vert {a b : D} {h : a ⟶ b} (H : Companion h) :
    commSqComparison (Conjoint.id a) H H (Conjoint.id b) ⟨by simp⟩ =
      Globular.comp (leftUnitor H.loose) (rightUnitorInv H.loose) := by
  refine (commSqComparison_unique_left (Conjoint.id a) H H (Conjoint.id b) ⟨by simp⟩ _ ?_).symm
  have hright : vcomp (rightUnitorInv H.loose)
          (vcomp (hcomp H.counit (cellId (looseId b))) (leftUnitor (looseId b))
            (comp_id h) (comp_id (𝟙 b)))
          (id_comp h) (id_comp (𝟙 b)) = H.counit := by
    rw [leftUnitor_looseId_eq_rightUnitor_looseId, ← unitCell_id b, rightUnitor_naturality H.counit,
      ← vcomp_assoc (rightUnitorInv H.loose) (rightUnitor H.loose) H.counit
        (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
      rightUnitorInv_vcomp, id_vcomp]
  have hcore : vcomp (vcomp (leftUnitorInv H.loose) (hcomp (cellId (looseId a)) (cellId H.loose))
          (id_comp (𝟙 a)) (id_comp (𝟙 b)))
        (vcomp (Globular.comp (leftUnitor H.loose) (rightUnitorInv H.loose))
          (vcomp (hcomp H.counit (cellId (looseId b))) (leftUnitor (looseId b))
            (comp_id h) (comp_id (𝟙 b)))
          (id_comp h) (id_comp (𝟙 b)))
        rfl (id_comp (𝟙 b)) =
      vcomp H.counit (cellId (looseId b)) (by simp) (id_comp (𝟙 b)) := by
    rw [hcomp_cellId, vcomp_id, Globular.comp_def, vcomp_assoc_right_globular_left
        (leftUnitor H.loose) (rightUnitorInv H.loose) _
        (id_comp _) (id_comp _) (id_comp h) (id_comp (𝟙 b)),
      hright, vcomp_assoc_globular_middle (leftUnitorInv H.loose) (leftUnitor H.loose)
        H.counit (id_comp h) (id_comp (𝟙 b)) rfl (id_comp (𝟙 b)),
      leftUnitorInv_vcomp]
    apply eq_of_heq
    exact (vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl
        rfl (id_comp (𝟙 b)) (id_comp h) (id_comp (𝟙 b))).trans
      ((heq_of_eq (id_vcomp H.counit)).trans ((heq_of_eq (vcomp_id H.counit).symm).trans
          (vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl
            (comp_id h) (comp_id (𝟙 b)) (by simp) (id_comp (𝟙 b)))))
  have he := Extension.ofConjointLeft_cell (Conjoint.id a) H.loose
  have hr := Restriction.ofCompanionLeft_cell H (Conjoint.id b).loose
  rw [Conjoint.id_unit] at he
  exact (congrArg₂ (fun x y => vcomp x (vcomp _ y _ _) rfl (id_comp (𝟙 b))) he hr).trans
    (hcore.trans (congrArg (vcomp H.counit · _ _) (Conjoint.id_unit b).symm))

/-- For a square whose horizontal arrows are identities with the canonical `Companion.id` choices
and equal vertical conjoints `F'`, `commSqComparison` is the unitor composite
`rightUnitor F'.loose` followed by `leftUnitorInv F'.loose`. -/
@[simp]
theorem commSqComparison_id_horiz {a c : D} {f : a ⟶ c} (F' : Conjoint f) :
    commSqComparison F' (Companion.id a) (Companion.id c) F' ⟨by simp⟩ =
      Globular.comp (rightUnitor F'.loose) (leftUnitorInv F'.loose) := by
  refine (commSqComparison_unique_right F' (Companion.id a) (Companion.id c) F' ⟨by simp⟩ _ ?_).symm
  have hright : vcomp (leftUnitorInv F'.loose)
          (vcomp (hcomp (cellId (looseId c)) F'.counit) (rightUnitor (looseId c))
            (comp_id (𝟙 c)) (comp_id f))
          (id_comp (𝟙 c)) (id_comp f) = F'.counit := by
    rw [← leftUnitor_looseId_eq_rightUnitor_looseId, ← unitCell_id c,
      leftUnitor_naturality F'.counit,
      ← vcomp_assoc (leftUnitorInv F'.loose) (leftUnitor F'.loose) F'.counit
        (f₁₂ := 𝟙 c) (g₁₂ := 𝟙 a),
      leftUnitorInv_vcomp, id_vcomp]
  have hcore : vcomp (vcomp (rightUnitorInv F'.loose) (hcomp (cellId F'.loose) (cellId (looseId a)))
          (id_comp (𝟙 c)) (id_comp (𝟙 a)))
        (vcomp (Globular.comp (rightUnitor F'.loose) (leftUnitorInv F'.loose))
          (vcomp (hcomp (cellId (looseId c)) F'.counit) (rightUnitor (looseId c))
            (comp_id (𝟙 c)) (comp_id f))
          (id_comp (𝟙 c)) (id_comp f))
        (id_comp (𝟙 c)) rfl =
      vcomp F'.counit (cellId (looseId c)) (id_comp (𝟙 c)) (by simp) := by
    rw [hcomp_cellId, vcomp_id, Globular.comp_def, vcomp_assoc_right_globular_left
        (rightUnitor F'.loose) (leftUnitorInv F'.loose) _
        (id_comp _) (id_comp _) (id_comp (𝟙 c)) (id_comp f),
      hright, vcomp_assoc_globular_middle (rightUnitorInv F'.loose) (rightUnitor F'.loose) F'.counit
        (id_comp (𝟙 c)) (id_comp f) (id_comp (𝟙 c)) rfl,
      rightUnitorInv_vcomp]
    apply eq_of_heq
    exact (vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl
        (id_comp (𝟙 c)) rfl (id_comp (𝟙 c)) (id_comp f)).trans
      ((heq_of_eq (id_vcomp F'.counit)).trans ((heq_of_eq (vcomp_id F'.counit).symm).trans
          (vcomp_heq_of_heq rfl rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl
            (comp_id (𝟙 c)) (comp_id f) (id_comp (𝟙 c)) (by simp))))
  have he := Extension.ofCompanionRight_cell F'.loose (Companion.id a)
  have hr := Restriction.ofConjointRight_cell (Companion.id c).loose F'
  rw [Companion.id_unit] at he
  exact (congrArg₂ (fun x y => vcomp x (vcomp _ y _ _) (id_comp (𝟙 c)) rfl) he hr).trans
    (hcore.trans (congrArg (vcomp F'.counit · _ _) (Companion.id_unit c).symm))

/-- Passing to the loose opposite maps `commSqComparison` for the flipped square back to
`commSqComparison` for the original square. -/
theorem LooseOp.unlop_commSqComparison
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) :
    (commSqComparison ((Conjoint.looseOpEquivCompanion h).symm H)
      ((Companion.looseOpEquivConjoint f).symm F')
      ((Companion.looseOpEquivConjoint p).symm P')
      ((Conjoint.looseOpEquivCompanion u).symm U)
      (CommSq.mk (f := LooseOp.lopHom f) (g := LooseOp.lopHom h)
        (h := LooseOp.lopHom u) (i := LooseOp.lopHom p)
        (by
          apply LooseOp.hom_ext
          simpa only [LooseOp.hom_comp, LooseOp.hom_lopHom] using s.w.symm))).unlop =
      commSqComparison F' H U P' s := by
  apply commSqComparison_unique
  let s' : CommSq (LooseOp.lopHom f) (LooseOp.lopHom h) (LooseOp.lopHom u) (LooseOp.lopHom p) :=
    ⟨by apply LooseOp.hom_ext; simpa only [LooseOp.hom_comp, LooseOp.hom_lopHom] using s.w.symm⟩
  have hunlop := congrArg LooseOp.Cell.unlop (hcomp_unit_vcomp_commSqComparison_vcomp_hcomp_counit
      ((Conjoint.looseOpEquivCompanion h).symm H) ((Companion.looseOpEquivConjoint f).symm F')
      ((Companion.looseOpEquivConjoint p).symm P') ((Conjoint.looseOpEquivCompanion u).symm U) s')
  simp only [LooseOp.unlop_vcomp, LooseOp.unlop_hcomp, LooseOp.unlop_leftUnitor,
    LooseOp.unlop_leftUnitorInv, LooseOp.unlop_unitCell,
    Companion.looseOpEquivConjoint_symm_unit, Companion.looseOpEquivConjoint_symm_counit,
    Conjoint.looseOpEquivCompanion_symm_unit, Conjoint.looseOpEquivCompanion_symm_counit] at hunlop
  let γ : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose) :=
    (commSqComparison ((Conjoint.looseOpEquivCompanion h).symm H)
      ((Companion.looseOpEquivConjoint f).symm F') ((Companion.looseOpEquivConjoint p).symm P')
      ((Conjoint.looseOpEquivCompanion u).symm U) s').unlop
  have hcast : ∀ {l : a' ⟶ x} (hl : (LooseOp.lopHom f ≫ LooseOp.lopHom u).hom = l),
      vcomp (vcomp (rightUnitorInv (looseId a')) (hcomp F'.unit H.unit) (id_comp f) (id_comp h))
        (vcomp γ (vcomp (hcomp U.counit P'.counit) (rightUnitor (looseId x))
            (comp_id u) (comp_id p))
          (id_comp u) (id_comp p))
        ((LooseOp.hom_comp (LooseOp.lopHom f) (LooseOp.lopHom u)).symm.trans hl)
        (s.w.trans ((LooseOp.hom_comp (LooseOp.lopHom f) (LooseOp.lopHom u)).symm.trans hl)) =
      unitCell l := by
    intro l hl; cases hl; exact hunlop
  have h' := hcast ((LooseOp.hom_comp (LooseOp.lopHom f) (LooseOp.lopHom u)).trans s.w.symm)
  rwa [← leftUnitorInv_looseId_eq_rightUnitorInv_looseId (a := a'),
    ← leftUnitor_looseId_eq_rightUnitor_looseId (a := x)] at h'

/-! ### Sliding and mate characterizations of `commSqComparison` -/

/-- Any cell `α : Cell H.loose U.loose f p` compatible with the companion counits slides under
`slideConjointEquiv F' P'` to `commSqComparison F' H U P' s`. -/
theorem slideConjointEquiv_eq_commSqComparison_of_counit
    (F' : Conjoint f) (H : Companion h) (U : Companion u) (P' : Conjoint p)
    (s : CommSq h f p u) (α : Cell H.loose U.loose f p)
    (hα : vcomp α U.counit rfl (comp_id p) = vcomp H.counit (unitCell p) s.w (id_comp p)) :
    slideConjointEquiv F' P' α = commSqComparison F' H U P' s := by
  apply commSqComparison_unique_left
  apply IsCartesianCell.vcomp_ext P'.counit (comp_id (f ≫ u)) (id_comp p)
  let eL : Cell H.loose (F'.loose ⊙ H.loose) f (𝟙 a) :=
    (Extension.ofConjointLeft F' H.loose).cell
  let rL : Cell (U.loose ⊙ P'.loose) P'.loose u (𝟙 a) :=
    (Restriction.ofCompanionLeft U P'.loose).cell
  let β : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose) := slideConjointEquiv F' P' α
  change vcomp (vcomp eL (vcomp β rL (id_comp u) (id_comp (𝟙 a)))
        rfl (id_comp (𝟙 a))) P'.counit (comp_id (f ≫ u)) (id_comp p) =
      vcomp (vcomp H.counit P'.unit s.w (id_comp (𝟙 a))) P'.counit (comp_id (f ≫ u)) (id_comp p)
  let rR : Cell (U.loose ⊙ P'.loose) U.loose (𝟙 x') p :=
    (Restriction.ofConjointRight U.loose P').cell
  rw [vcomp_assoc H.counit P'.unit P'.counit s.w (id_comp (𝟙 a)) (comp_id p) (id_comp p)
      (comp_id (f ≫ u)) (id_comp p) s.w (id_comp p),
    P'.unit_vcomp_counit, vcomp_assoc eL (vcomp β rL (id_comp u) (id_comp (𝟙 a)))
      P'.counit rfl (id_comp (𝟙 a)) (comp_id u) (id_comp p)
      (comp_id (f ≫ u)) (id_comp p) rfl (id_comp p),
    vcomp_assoc_right_globular_left β rL P'.counit
      (id_comp u) (id_comp (𝟙 a)) (comp_id u) (id_comp p),
    show vcomp rL P'.counit (comp_id u) (id_comp p) = vcomp rR U.counit (id_comp u) (comp_id p) from
      (hcomp_counit_eq_ofCompanionLeft_vcomp_counit U P').symm.trans
        (hcomp_counit_eq_ofConjointRight_vcomp_counit U P'),
    vcomp_assoc_globular_left β rR U.counit (id_comp u) (comp_id p) (id_comp u) (id_comp p),
    ← vcomp_assoc eL (vcomp β rR (id_comp (𝟙 x')) (id_comp p))
      U.counit (comp_id f) (id_comp p) (id_comp u)
      (comp_id p) rfl (comp_id p) rfl (id_comp p)]
  have hsym : vcomp eL (vcomp β rR (id_comp (𝟙 x')) (id_comp p)) (comp_id f) (id_comp p) = α := by
    rw [vcomp_assoc_globular_middle eL β rR (id_comp (𝟙 x')) (id_comp p) (comp_id f) (id_comp p)]
    dsimp only [eL, β, rR]
    exact (slideConjointEquiv_symm_apply F' P' ((slideConjointEquiv F' P') α)).symm.trans
      ((slideConjointEquiv F' P').symm_apply_apply α)
  rw [hsym, hα]

private theorem hcomp_unit_vcomp_ofCompanionLeft_counit (H : Companion h) (P : Companion p) :
    vcomp (hcomp (cellId H.loose) P.unit)
        (vcomp (hcomp H.counit (cellId P.loose)) (leftUnitor P.loose) (comp_id h) (comp_id (𝟙 x)))
        (id_comp h) (comp_id p) =
      vcomp (hcomp H.counit (cellId (looseId a))) (vcomp (leftUnitor (looseId a)) P.unit
          (id_comp (𝟙 a)) (id_comp p))
        (comp_id h) (id_comp p) := by
  rw [← vcomp_assoc (hcomp (cellId H.loose) P.unit)
      (hcomp H.counit (cellId P.loose)) (leftUnitor P.loose)
      (id_comp h) (comp_id p) (comp_id h) (comp_id (𝟙 x))
      (comp_id h) (comp_id p) (id_comp h) (comp_id p),
    ← interchange (hf := id_comp h) (hg := id_comp (𝟙 a)) (hh := comp_id p), id_vcomp, vcomp_id]
  nth_rw 1 [← vcomp_id H.counit, ← id_vcomp P.unit]
  rw [interchange (hf := comp_id h) (hg := id_comp (𝟙 a)) (hh := id_comp p),
    vcomp_assoc_right_globular_right (hcomp H.counit (cellId (looseId a)))
      (hcomp (cellId (looseId a)) P.unit) (leftUnitor P.loose)
      (comp_id h) (id_comp p) (comp_id h) (comp_id p),
    ← unitCell_id a, leftUnitor_naturality P.unit]

private theorem ofCompanionRight_vcomp_comp_counit
    (H : Companion h) (P : Companion p) (s : CommSq h f p u) :
    vcomp (Extension.ofCompanionRight H.loose P).cell ((H.comp P).cast s.w).counit
        (id_comp (f ≫ u)) (comp_id p) =
      vcomp H.counit (unitCell p) s.w (id_comp p) := by
  let eR : Cell H.loose (H.loose ⊙ P.loose) (𝟙 a') p :=
    (Extension.ofCompanionRight H.loose P).cell
  have hcast : ∀ {f' : a' ⟶ x} (hf : h ≫ p = f'),
      vcomp eR ((H.comp P).counit.cast hf rfl) (id_comp f') (comp_id p) =
      vcomp eR (H.comp P).counit (by rw [id_comp, ← hf]) (comp_id p) := by
    intro f' hf; cases hf; exact congrArg (vcomp eR · _ _) (Cell.cast_rfl _)
  change vcomp eR ((H.comp P).cast s.w).counit (id_comp (f ≫ u)) (comp_id p) = _
  rw [Companion.cast_counit, hcast s.w, Companion.comp_counit]
  have heR : eR = vcomp (rightUnitorInv H.loose) (hcomp (cellId H.loose) P.unit)
      (id_comp (𝟙 a')) (id_comp p) := Extension.ofCompanionRight_cell H.loose P
  rw [heR, vcomp_assoc_right_globular_left (rightUnitorInv H.loose)
      (hcomp (cellId H.loose) P.unit) _
      (id_comp (𝟙 a')) (id_comp p) _ (comp_id p),
    ← vcomp_assoc (hcomp (cellId H.loose) P.unit)
      (vcomp (hcomp H.counit (cellId P.loose)) (leftUnitor P.loose) (comp_id h) (comp_id (𝟙 x)))
      P.counit (id_comp h) (comp_id p) rfl (comp_id (𝟙 x))
      s.w (comp_id p) (by rw [id_comp, s.w]) (comp_id p),
    hcomp_unit_vcomp_ofCompanionLeft_counit H P,
    vcomp_assoc (hcomp H.counit (cellId (looseId a))) _ P.counit
      (comp_id h) (id_comp p) (id_comp p) (comp_id p)
      s.w (comp_id p) s.w (id_comp p),
    vcomp_assoc_right_globular_left (leftUnitor (looseId a)) P.unit P.counit
      (id_comp (𝟙 a)) (id_comp p) (id_comp p) (comp_id p),
    P.unit_vcomp_counit, ← vcomp_assoc (hcomp H.counit (cellId (looseId a)))
      (leftUnitor (looseId a)) (unitCell p) (f₁₂ := h) (g₁₂ := 𝟙 a) (hf := s.w) (hf' := s.w),
    leftUnitor_looseId_eq_rightUnitor_looseId, ← unitCell_id a, rightUnitor_naturality H.counit,
    vcomp_assoc_globular_left (rightUnitorInv H.loose)
      (vcomp (rightUnitor H.loose) H.counit (id_comp h) (id_comp (𝟙 a)))
      (unitCell p) s.w (id_comp p) (id_comp (f ≫ u)) (id_comp p),
    vcomp_assoc_globular_left (rightUnitorInv H.loose) (rightUnitor H.loose)
      H.counit (id_comp h) (id_comp (𝟙 a))
      (id_comp h) (id_comp (𝟙 a)),
    rightUnitorInv_vcomp, id_vcomp]

/-- When `f` and `p` also carry companions `F` and `P`, `commSqComparison` is the bicategorical
mate of the unique comparison isomorphism `((H.comp P).cast s.w).uniqueUpToIso (F.comp U)` under
the companion–conjoint adjunctions `F.adjunction F'` and `P.adjunction P'`. -/
theorem commSqComparison_eq_mateEquiv
    (F : Companion f) (F' : Conjoint f) (H : Companion h) (U : Companion u)
    (P : Companion p) (P' : Conjoint p) (s : CommSq h f p u) :
    commSqComparison F' H U P' s = Bicategory.mateEquiv (F.adjunction F') (P.adjunction P')
        (((H.comp P).cast s.w).uniqueUpToIso (F.comp U)).hom := by
  let β : Globular (H.loose ⊙ P.loose) (F.loose ⊙ U.loose) :=
    (((H.comp P).cast s.w).uniqueUpToIso (F.comp U)).hom
  let α : Cell H.loose U.loose f p := (slideCompanionEquiv F P).symm β
  have hmate :
      Bicategory.mateEquiv (F.adjunction F') (P.adjunction P') β = slideConjointEquiv F' P' α := by
    rw [slideConjointEquiv_eq_mateEquiv F F' P P' α, (slideCompanionEquiv F P).apply_symm_apply]
  rw [hmate]
  symm
  apply slideConjointEquiv_eq_commSqComparison_of_counit F' H U P' s α
  have hc : vcomp β (vcomp (Restriction.ofCompanionLeft F U.loose).cell U.counit
          rfl (id_comp (𝟙 x)))
        (id_comp (f ≫ u)) (id_comp (𝟙 x)) =
      ((H.comp P).cast s.w).counit :=
    Companion.uniqueUpToIso_hom_vcomp_counit ((H.comp P).cast s.w) (F.comp U)
  dsimp only [α]
  rw [slideCompanionEquiv_symm_apply]
  let eR : Cell H.loose (H.loose ⊙ P.loose) (𝟙 a') p :=
    (Extension.ofCompanionRight H.loose P).cell
  let rL : Cell (F.loose ⊙ U.loose) U.loose f (𝟙 x) :=
    (Restriction.ofCompanionLeft F U.loose).cell
  change vcomp (vcomp (vcomp eR β (id_comp (𝟙 a')) (comp_id p)) rL (id_comp f) (comp_id p))
      U.counit rfl (comp_id p) = _
  rw [vcomp_assoc (vcomp eR β (id_comp (𝟙 a')) (comp_id p)) rL U.counit
      (id_comp f) (comp_id p) rfl (id_comp (𝟙 x))
      rfl (comp_id p) (id_comp (f ≫ u)) (comp_id p),
    vcomp_assoc_right_globular_middle eR β (vcomp rL U.counit rfl (id_comp (𝟙 x)))
      (id_comp (𝟙 a')) (comp_id p)
      (id_comp (f ≫ u)) (comp_id p),
    hc]
  exact ofCompanionRight_vcomp_comp_counit H P s

end CommSqComparison

/-! ### Five-factor rebracketing isomorphism -/

section FiveFactorReassoc

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The canonical globular isomorphism rebracketing a five-fold loose composite from
`(a₁ ⊙ ((a₂ ⊙ a₃) ⊙ a₄)) ⊙ a₅` to `((a₁ ⊙ a₂) ⊙ a₃) ⊙ (a₄ ⊙ a₅)`. -/
def fiveFactorReassoc {x' a' a b b' y' : D}
    (a₁ : Loose x' a') (a₂ : Loose a' a) (a₃ : Loose a b) (a₄ : Loose b b') (a₅ : Loose b' y') :
    GlobularIso ((a₁ ⊙ ((a₂ ⊙ a₃) ⊙ a₄)) ⊙ a₅) (((a₁ ⊙ a₂) ⊙ a₃) ⊙ (a₄ ⊙ a₅)) :=
  let s₁ := CellIso.hcomp (associatorIso a₁ (a₂ ⊙ a₃) a₄).symm (CellIso.refl a₅)
  let s₂ := CellIso.hcomp (CellIso.hcomp (associatorIso a₁ a₂ a₃).symm (CellIso.refl a₄))
    (CellIso.refl a₅)
  let s₃ := associatorIso ((a₁ ⊙ a₂) ⊙ a₃) a₄ a₅
  (s₁.trans s₂ (Iso.refl_trans _) (Iso.refl_trans _)).trans s₃ (Iso.refl_trans _) (Iso.refl_trans _)

theorem fiveFactorReassoc_hom {x' a' a b b' y' : D}
    (a₁ : Loose x' a') (a₂ : Loose a' a) (a₃ : Loose a b) (a₄ : Loose b b') (a₅ : Loose b' y') :
    (fiveFactorReassoc a₁ a₂ a₃ a₄ a₅).hom = Globular.comp (Globular.comp
          (hcomp (associatorInv a₁ (a₂ ⊙ a₃) a₄) (cellId a₅))
          (hcomp (hcomp (associatorInv a₁ a₂ a₃) (cellId a₄)) (cellId a₅)))
        (associator ((a₁ ⊙ a₂) ⊙ a₃) a₄ a₅) := by
  simp only [fiveFactorReassoc, GlobularIso.trans_hom, CellIso.hcomp_hom,
    CellIso.symm_hom, CellIso.refl_hom, associatorIso_hom, associatorIso_inv]

theorem fiveFactorReassoc_inv {x' a' a b b' y' : D}
    (a₁ : Loose x' a') (a₂ : Loose a' a) (a₃ : Loose a b) (a₄ : Loose b b') (a₅ : Loose b' y') :
    (fiveFactorReassoc a₁ a₂ a₃ a₄ a₅).inv = Globular.comp (associatorInv ((a₁ ⊙ a₂) ⊙ a₃) a₄ a₅)
        (Globular.comp (hcomp (hcomp (associator a₁ a₂ a₃) (cellId a₄)) (cellId a₅))
          (hcomp (associator a₁ (a₂ ⊙ a₃) a₄) (cellId a₅))) := by
  simp only [fiveFactorReassoc, GlobularIso.trans_inv, CellIso.hcomp_inv,
    CellIso.symm_inv, CellIso.refl_inv, associatorIso_hom, associatorIso_inv]

private theorem fiveFactorReassoc_naturality_assocInv
    {x' a' a b b' y' x₁' a₁' a₁ b₁ b₁' y₁' : D}
    {m₁ : Loose x' a'} {m₂ : Loose a' a} {m₃ : Loose a b} {m₄ : Loose b b'} {m₅ : Loose b' y'}
    {n₁ : Loose x₁' a₁'} {n₂ : Loose a₁' a₁} {n₃ : Loose a₁ b₁} {n₄ : Loose b₁ b₁'}
    {n₅ : Loose b₁' y₁'}
    {f₀ : x' ⟶ x₁'} {f₁ : a' ⟶ a₁'} {f₂ : a ⟶ a₁} {f₃ : b ⟶ b₁} {f₄ : b' ⟶ b₁'} {f₅ : y' ⟶ y₁'}
    (α₁ : Cell m₁ n₁ f₀ f₁) (α₂ : Cell m₂ n₂ f₁ f₂) (α₃ : Cell m₃ n₃ f₂ f₃)
    (α₄ : Cell m₄ n₄ f₃ f₄) (α₅ : Cell m₅ n₅ f₄ f₅) :
    vcomp (hcomp (hcomp α₁ (hcomp (hcomp α₂ α₃) α₄)) α₅)
        (vcomp (hcomp (associatorInv n₁ (n₂ ⊙ n₃) n₄) (cellId n₅))
          (hcomp (hcomp (associatorInv n₁ n₂ n₃) (cellId n₄)) (cellId n₅))
          (id_comp _) (id_comp _))
        (comp_id f₀) (comp_id f₅) =
      vcomp (vcomp (hcomp (associatorInv m₁ (m₂ ⊙ m₃) m₄) (cellId m₅))
          (hcomp (hcomp (associatorInv m₁ m₂ m₃) (cellId m₄)) (cellId m₅))
          (id_comp _) (id_comp _))
        (hcomp (hcomp (hcomp (hcomp α₁ α₂) α₃) α₄) α₅)
        (id_comp f₀) (id_comp f₅) := by
  have h1 : vcomp (hcomp (hcomp α₁ (hcomp (hcomp α₂ α₃) α₄)) α₅)
          (hcomp (associatorInv n₁ (n₂ ⊙ n₃) n₄) (cellId n₅))
          (comp_id f₀) (comp_id f₅) =
        vcomp (hcomp (associatorInv m₁ (m₂ ⊙ m₃) m₄) (cellId m₅))
          (hcomp (hcomp (hcomp α₁ (hcomp α₂ α₃)) α₄) α₅)
          (id_comp f₀) (id_comp f₅) := by
    rw [← interchange (hf := comp_id f₀) (hg := comp_id f₄) (hh := comp_id f₅),
      ← interchange (hf := id_comp f₀) (hg := id_comp f₄) (hh := id_comp f₅),
      vcomp_id, id_vcomp, associatorInv_naturality]
  have h2 : vcomp (hcomp (hcomp (hcomp α₁ (hcomp α₂ α₃)) α₄) α₅)
          (hcomp (hcomp (associatorInv n₁ n₂ n₃) (cellId n₄)) (cellId n₅))
          (comp_id f₀) (comp_id f₅) =
        vcomp (hcomp (hcomp (associatorInv m₁ m₂ m₃) (cellId m₄)) (cellId m₅))
          (hcomp (hcomp (hcomp (hcomp α₁ α₂) α₃) α₄) α₅)
          (id_comp f₀) (id_comp f₅) := by
    rw [← interchange (hf := comp_id f₀) (hg := comp_id f₄) (hh := comp_id f₅),
      ← interchange (hf := id_comp f₀) (hg := id_comp f₄) (hh := id_comp f₅),
      ← interchange (hf := comp_id f₀) (hg := comp_id f₃) (hh := comp_id f₄),
      ← interchange (hf := id_comp f₀) (hg := id_comp f₃) (hh := id_comp f₄),
      vcomp_id, id_vcomp, vcomp_id, id_vcomp, associatorInv_naturality]
  rw [← vcomp_assoc _ _ _ (f₁₂ := f₀) (g₁₂ := f₅), h1,
    vcomp_assoc _ _ _ (f₂₃ := f₀) (g₂₃ := f₅), h2, vcomp_assoc_globular_left _ _ _
      (id_comp _) (id_comp _) (id_comp f₀) (id_comp f₅)]

/-- Naturality of `fiveFactorReassoc.hom` against five arbitrary cells with matching frames. -/
theorem fiveFactorReassoc_naturality
    {x' a' a b b' y' x₁' a₁' a₁ b₁ b₁' y₁' : D}
    {m₁ : Loose x' a'} {m₂ : Loose a' a} {m₃ : Loose a b} {m₄ : Loose b b'} {m₅ : Loose b' y'}
    {n₁ : Loose x₁' a₁'} {n₂ : Loose a₁' a₁} {n₃ : Loose a₁ b₁} {n₄ : Loose b₁ b₁'}
    {n₅ : Loose b₁' y₁'}
    {f₀ : x' ⟶ x₁'} {f₁ : a' ⟶ a₁'} {f₂ : a ⟶ a₁} {f₃ : b ⟶ b₁} {f₄ : b' ⟶ b₁'} {f₅ : y' ⟶ y₁'}
    (α₁ : Cell m₁ n₁ f₀ f₁) (α₂ : Cell m₂ n₂ f₁ f₂) (α₃ : Cell m₃ n₃ f₂ f₃)
    (α₄ : Cell m₄ n₄ f₃ f₄) (α₅ : Cell m₅ n₅ f₄ f₅) :
    vcomp (hcomp (hcomp α₁ (hcomp (hcomp α₂ α₃) α₄)) α₅)
        (fiveFactorReassoc n₁ n₂ n₃ n₄ n₅).hom (comp_id f₀) (comp_id f₅) =
      vcomp (fiveFactorReassoc m₁ m₂ m₃ m₄ m₅).hom (hcomp (hcomp (hcomp α₁ α₂) α₃) (hcomp α₄ α₅))
        (id_comp f₀) (id_comp f₅) := by
  rw [fiveFactorReassoc_hom, fiveFactorReassoc_hom]
  simp only [Globular.comp_def]
  rw [← vcomp_assoc _ _ (associator ((n₁ ⊙ n₂) ⊙ n₃) n₄ n₅) (f₁₂ := f₀) (g₁₂ := f₅),
    fiveFactorReassoc_naturality_assocInv α₁ α₂ α₃ α₄ α₅, vcomp_assoc_right_globular_left _ _ _
      (id_comp _) (id_comp _) (comp_id f₀) (comp_id f₅),
    associator_naturality, vcomp_assoc_globular_left _ _ _
      (id_comp _) (id_comp _) (id_comp f₀) (id_comp f₅)]

/-- Naturality of `fiveFactorReassoc.inv` against five arbitrary cells with matching frames. -/
theorem fiveFactorReassoc_inv_naturality
    {x' a' a b b' y' x₁' a₁' a₁ b₁ b₁' y₁' : D}
    {m₁ : Loose x' a'} {m₂ : Loose a' a} {m₃ : Loose a b} {m₄ : Loose b b'} {m₅ : Loose b' y'}
    {n₁ : Loose x₁' a₁'} {n₂ : Loose a₁' a₁} {n₃ : Loose a₁ b₁} {n₄ : Loose b₁ b₁'}
    {n₅ : Loose b₁' y₁'}
    {f₀ : x' ⟶ x₁'} {f₁ : a' ⟶ a₁'} {f₂ : a ⟶ a₁} {f₃ : b ⟶ b₁} {f₄ : b' ⟶ b₁'} {f₅ : y' ⟶ y₁'}
    (α₁ : Cell m₁ n₁ f₀ f₁) (α₂ : Cell m₂ n₂ f₁ f₂) (α₃ : Cell m₃ n₃ f₂ f₃)
    (α₄ : Cell m₄ n₄ f₃ f₄) (α₅ : Cell m₅ n₅ f₄ f₅) :
    vcomp (hcomp (hcomp (hcomp α₁ α₂) α₃) (hcomp α₄ α₅))
        (fiveFactorReassoc n₁ n₂ n₃ n₄ n₅).inv (comp_id f₀) (comp_id f₅) =
      vcomp (fiveFactorReassoc m₁ m₂ m₃ m₄ m₅).inv (hcomp (hcomp α₁ (hcomp (hcomp α₂ α₃) α₄)) α₅)
        (id_comp f₀) (id_comp f₅) :=
  GlobularIso.inv_naturality (fiveFactorReassoc m₁ m₂ m₃ m₄ m₅)
    (fiveFactorReassoc n₁ n₂ n₃ n₄ n₅) _ _
    (fiveFactorReassoc_naturality α₁ α₂ α₃ α₄ α₅)

private theorem unitor_vcomp_fiveFactorReassoc_hom {a' a b b' : D}
    (a₂ : Loose a' a) (a₃ : Loose a b) (a₄ : Loose b b') :
    vcomp (vcomp (leftUnitorInv ((a₂ ⊙ a₃) ⊙ a₄)) (rightUnitorInv (looseId a' ⊙ ((a₂ ⊙ a₃) ⊙ a₄)))
          (id_comp (𝟙 a')) (id_comp (𝟙 b')))
        (fiveFactorReassoc (looseId a') a₂ a₃ a₄ (looseId b')).hom
        (id_comp (𝟙 a')) (id_comp (𝟙 b')) =
      hcomp (hcomp (leftUnitorInv a₂) (cellId a₃)) (rightUnitorInv a₄) := by
  let a'' : LooseBicat D := ⟨a'⟩; let a0 : LooseBicat D := ⟨a⟩
  let b0 : LooseBicat D := ⟨b⟩; let b'' : LooseBicat D := ⟨b'⟩
  let a₂' : a'' ⟶ a0 := a₂; let a₃' : a0 ⟶ b0 := a₃; let a₄' : b0 ⟶ b'' := a₄
  have hbicat : ((λ_ ((a₂' ≫ a₃') ≫ a₄')).inv ≫ (ρ_ (𝟙 a'' ≫ ((a₂' ≫ a₃') ≫ a₄'))).inv) ≫
        ((((α_ (𝟙 a'') (a₂' ≫ a₃') a₄').inv ▷ 𝟙 b'') ≫ (((α_ (𝟙 a'') a₂' a₃').inv ▷ a₄') ▷ 𝟙 b'')) ≫
        (α_ ((𝟙 a'' ≫ a₂') ≫ a₃') a₄' (𝟙 b'')).hom) =
      ((λ_ a₂').inv ▷ a₃') ▷ a₄' ≫ ((𝟙 a'' ≫ a₂') ≫ a₃') ◁ (ρ_ a₄').inv := by
    bicategory
  rw [fiveFactorReassoc_hom]
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_inv, LooseBicat.rightUnitor_inv,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    a'', a0, b0, b'', a₂', a₃', a₄'] at hbicat ⊢
  refine hbicat.trans ?_
  rw [← interchange (hf := id_comp _) (hg := id_comp _) (hh := id_comp _), vcomp_id, id_vcomp]

private theorem fiveFactorReassoc_inv_vcomp_unitor {a' a b b' : D}
    (a₂ : Loose a' a) (a₃ : Loose a b) (a₄ : Loose b b') :
    vcomp (fiveFactorReassoc (looseId a') a₂ a₃ a₄ (looseId b')).inv
        (vcomp (rightUnitor (looseId a' ⊙ ((a₂ ⊙ a₃) ⊙ a₄))) (leftUnitor ((a₂ ⊙ a₃) ⊙ a₄))
          (id_comp (𝟙 a')) (id_comp (𝟙 b')))
        (id_comp (𝟙 a')) (id_comp (𝟙 b')) =
      hcomp (hcomp (leftUnitor a₂) (cellId a₃)) (rightUnitor a₄) := by
  let a'' : LooseBicat D := ⟨a'⟩; let a0 : LooseBicat D := ⟨a⟩
  let b0 : LooseBicat D := ⟨b⟩; let b'' : LooseBicat D := ⟨b'⟩
  let a₂' : a'' ⟶ a0 := a₂; let a₃' : a0 ⟶ b0 := a₃; let a₄' : b0 ⟶ b'' := a₄
  have hbicat :
      ((α_ ((𝟙 a'' ≫ a₂') ≫ a₃') a₄' (𝟙 b'')).inv ≫ ((((α_ (𝟙 a'') a₂' a₃').hom ▷ a₄') ▷ 𝟙 b'') ≫
          ((α_ (𝟙 a'') (a₂' ≫ a₃') a₄').hom ▷ 𝟙 b''))) ≫
        ((ρ_ (𝟙 a'' ≫ ((a₂' ≫ a₃') ≫ a₄'))).hom ≫ (λ_ ((a₂' ≫ a₃') ≫ a₄')).hom) =
      (((𝟙 a'' ≫ a₂') ≫ a₃') ◁ (ρ_ a₄').hom) ≫ (((λ_ a₂').hom ▷ a₃') ▷ a₄') := by
    bicategory
  rw [fiveFactorReassoc_inv]
  simp only [LooseBicat.hom_comp_def, LooseBicat.leftUnitor_hom, LooseBicat.rightUnitor_hom,
    LooseBicat.associator_hom, LooseBicat.associator_inv,
    LooseBicat.whiskerLeft_def, LooseBicat.whiskerRight_def,
    Globular.comp_def, Globular.whiskerLeft_def, Globular.whiskerRight_def,
    a'', a0, b0, b'', a₂', a₃', a₄'] at hbicat ⊢
  refine hbicat.trans ?_
  rw [← interchange (hf := id_comp _) (hg := id_comp _) (hh := id_comp _), id_vcomp, vcomp_id]

private theorem extendCell_vcomp_fiveFactorReassoc_hom {a' a b b' x' y' : D}
    {f : a' ⟶ x'} {g : b' ⟶ y'}
    (F' : Conjoint f) (H : Loose a' a) (m : Loose a b) (K' : Loose b b') (G : Companion g) :
    vcomp (Extension.ofConjointCompanion F' ((H ⊙ m) ⊙ K') G).cell
        (fiveFactorReassoc F'.loose H m K' G.loose).hom
        (comp_id f) (comp_id g) =
      hcomp (hcomp (Extension.ofConjointLeft F' H).cell (cellId m))
        (Extension.ofCompanionRight K' G).cell := by
  have hcore : vcomp (vcomp
            (vcomp (leftUnitorInv ((H ⊙ m) ⊙ K')) (rightUnitorInv (looseId a' ⊙ ((H ⊙ m) ⊙ K')))
              (id_comp (𝟙 a')) (id_comp (𝟙 b')))
            (hcomp (hcomp F'.unit (cellId ((H ⊙ m) ⊙ K'))) G.unit)
            (id_comp f) (id_comp g))
          (fiveFactorReassoc F'.loose H m K' G.loose).hom
          (comp_id f) (comp_id g) =
        hcomp (hcomp (vcomp (leftUnitorInv H) (hcomp F'.unit (cellId H))
            (id_comp f) (id_comp (𝟙 a))) (cellId m))
          (vcomp (rightUnitorInv K') (hcomp (cellId K') G.unit) (id_comp (𝟙 b)) (id_comp g)) := by
    rw [vcomp_assoc _ (hcomp (hcomp F'.unit (cellId ((H ⊙ m) ⊙ K'))) G.unit)
        (fiveFactorReassoc F'.loose H m K' G.loose).hom (f₂₃ := f) (g₂₃ := g),
      ← hcomp_cellId (H ⊙ m) K', ← hcomp_cellId H m,
      fiveFactorReassoc_naturality F'.unit (cellId H) (cellId m) (cellId K') G.unit, ← vcomp_assoc _
        (fiveFactorReassoc (looseId a') H m K' (looseId b')).hom _ (f₁₂ := 𝟙 a') (g₁₂ := 𝟙 b'),
      unitor_vcomp_fiveFactorReassoc_hom, ← interchange (hf := id_comp f) (hg := id_comp (𝟙 b))
        (hh := id_comp g),
      ← interchange (hf := id_comp f) (hg := id_comp (𝟙 a)) (hh := id_comp (𝟙 b)), id_vcomp]
  rw [← Extension.ofConjointLeft_cell F' H, ← Extension.ofCompanionRight_cell K' G] at hcore
  exact (congrArg (vcomp · (fiveFactorReassoc F'.loose H m K' G.loose).hom (comp_id f) (comp_id g))
    (Extension.ofConjointCompanion_cell_eq F' ((H ⊙ m) ⊙ K') G)).trans hcore

private theorem fiveFactorReassoc_inv_vcomp_restrictCell {a' a b b' x' y' : D}
    {u : x' ⟶ a'} {v : y' ⟶ b'}
    (U : Companion u) (P' : Loose a' a) (m : Loose a b) (Q : Loose b b') (V' : Conjoint v) :
    vcomp (fiveFactorReassoc U.loose P' m Q V'.loose).inv
        (Restriction.ofCompanionConjoint U ((P' ⊙ m) ⊙ Q) V').cell
        (id_comp u) (id_comp v) =
      hcomp (hcomp (Restriction.ofCompanionLeft U P').cell (cellId m))
        (Restriction.ofConjointRight Q V').cell := by
  have hcore : vcomp (fiveFactorReassoc U.loose P' m Q V'.loose).inv (vcomp
            (hcomp (hcomp U.counit (cellId ((P' ⊙ m) ⊙ Q))) V'.counit)
            (vcomp (rightUnitor (looseId a' ⊙ ((P' ⊙ m) ⊙ Q))) (leftUnitor ((P' ⊙ m) ⊙ Q))
              (id_comp (𝟙 a')) (id_comp (𝟙 b')))
            (comp_id u) (comp_id v))
          (id_comp u) (id_comp v) =
        hcomp (hcomp (vcomp (hcomp U.counit (cellId P')) (leftUnitor P')
            (comp_id u) (comp_id (𝟙 a))) (cellId m))
          (vcomp (hcomp (cellId Q) V'.counit) (rightUnitor Q) (comp_id (𝟙 b)) (comp_id v)) := by
    rw [← vcomp_assoc (fiveFactorReassoc U.loose P' m Q V'.loose).inv
        (hcomp (hcomp U.counit (cellId ((P' ⊙ m) ⊙ Q))) V'.counit) _ (f₁₂ := u) (g₁₂ := v),
      ← hcomp_cellId (P' ⊙ m) Q, ← hcomp_cellId P' m,
      ← fiveFactorReassoc_inv_naturality U.counit (cellId P') (cellId m) (cellId Q) V'.counit,
      vcomp_assoc _
        (fiveFactorReassoc (looseId a') P' m Q (looseId b')).inv _ (f₂₃ := 𝟙 a') (g₂₃ := 𝟙 b'),
      fiveFactorReassoc_inv_vcomp_unitor, ← interchange (hf := comp_id u) (hg := comp_id (𝟙 b))
        (hh := comp_id v),
      ← interchange (hf := comp_id u) (hg := comp_id (𝟙 a)) (hh := comp_id (𝟙 b)), vcomp_id]
  have hcell : (Restriction.ofCompanionConjoint U ((P' ⊙ m) ⊙ Q) V').cell =
        vcomp (hcomp (hcomp U.counit (cellId ((P' ⊙ m) ⊙ Q))) V'.counit)
          (vcomp (rightUnitor (looseId a' ⊙ ((P' ⊙ m) ⊙ Q))) (leftUnitor ((P' ⊙ m) ⊙ Q))
            (id_comp (𝟙 a')) (id_comp (𝟙 b')))
          (comp_id u) (comp_id v) := by
    rw [Restriction.ofCompanionConjoint_cell_eq,
      vcomp_assoc _ (rightUnitor _) (leftUnitor _) (f₂₃ := 𝟙 a') (g₂₃ := 𝟙 b')]
  rw [← Restriction.ofCompanionLeft_cell U P', ← Restriction.ofConjointRight_cell Q V'] at hcore
  exact (congrArg (vcomp (fiveFactorReassoc U.loose P' m Q V'.loose).inv ·
      (id_comp u) (id_comp v)) hcell).trans hcore

end FiveFactorReassoc

/-! ### Loose-composite formula for Beck–Chevalley comparisons -/

section BeckChevalleyLooseComp

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
  {a' b' a b x' y' x y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}

private theorem ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell
    (H : Companion h) (K' : Conjoint k) (P' : Conjoint p) (Q : Companion q) (m : Loose a b) :
    vcomp (Restriction.ofCompanionConjoint H m K').cell
        (Extension.ofConjointCompanion P' m Q).cell rfl rfl =
      vcomp (hcomp (hcomp H.counit (cellId m)) K'.counit)
        (hcomp (hcomp P'.unit (cellId m)) Q.unit) rfl rfl := by
  let r0 : Cell ((H.loose ⊙ m) ⊙ K'.loose) m h k :=
    (Restriction.ofCompanionConjoint H m K').cell
  let e0 : Cell m ((P'.loose ⊙ m) ⊙ Q.loose) p q :=
    (Extension.ofConjointCompanion P' m Q).cell
  have hr0 : r0 = vcomp (hcomp (hcomp H.counit (cellId m)) K'.counit)
      (vcomp (rightUnitor (looseId a ⊙ m)) (leftUnitor m) (id_comp (𝟙 a)) (id_comp (𝟙 b)))
      (comp_id h) (comp_id k) :=
    (Restriction.ofCompanionConjoint_cell_eq H m K').trans (vcomp_assoc_right_globular_right
        (hcomp (hcomp H.counit (cellId m)) K'.counit)
        (rightUnitor (looseId a ⊙ m)) (leftUnitor m)
        (comp_id h) (comp_id k) (comp_id h) (comp_id k))
  have he0 : e0 = vcomp (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
        (id_comp (𝟙 a)) (id_comp (𝟙 b)))
      (hcomp (hcomp P'.unit (cellId m)) Q.unit)
      (id_comp p) (id_comp q) :=
    Extension.ofConjointCompanion_cell_eq P' m Q
  change vcomp r0 e0 rfl rfl = _
  rw [hr0, he0, vcomp_assoc_right_globular_middle (hcomp (hcomp H.counit (cellId m)) K'.counit)
      (vcomp (rightUnitor (looseId a ⊙ m)) (leftUnitor m) (id_comp (𝟙 a)) (id_comp (𝟙 b))) _
      (comp_id h) (comp_id k) rfl rfl,
    vcomp_assoc_globular_left (vcomp (rightUnitor (looseId a ⊙ m)) (leftUnitor m)
        (id_comp (𝟙 a)) (id_comp (𝟙 b)))
      (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m)) (id_comp (𝟙 a)) (id_comp (𝟙 b)))
      (hcomp (hcomp P'.unit (cellId m)) Q.unit)
      (id_comp p) (id_comp q) (id_comp p) (id_comp q),
    vcomp_assoc_right_globular_left (rightUnitor (looseId a ⊙ m)) (leftUnitor m)
      (vcomp (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m)) (id_comp (𝟙 a)) (id_comp (𝟙 b)))
      (id_comp (𝟙 a)) (id_comp (𝟙 b))
      (id_comp (𝟙 a)) (id_comp (𝟙 b)),
    vcomp_assoc_globular_left (leftUnitor m) (leftUnitorInv m) (rightUnitorInv (looseId a ⊙ m))
      (id_comp (𝟙 a)) (id_comp (𝟙 b))
      (id_comp (𝟙 a)) (id_comp (𝟙 b)),
    leftUnitor_vcomp_inv, id_vcomp, rightUnitor_vcomp_inv, id_vcomp]

private theorem hcomp_three_pasting_eq
    (H : Companion h) (K' : Conjoint k) (P' : Conjoint p) (Q : Companion q)
    (F' : Conjoint f) (G : Companion g) (U : Companion u) (V' : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    vcomp (hcomp (hcomp (Extension.ofConjointLeft F' H.loose).cell (cellId m))
        (Extension.ofCompanionRight K'.loose G).cell)
      (vcomp (hcomp (hcomp (commSqComparison F' H U P' s) (cellId m))
          (commSqComparison K' G Q V' t.flip))
        (hcomp (hcomp (Restriction.ofCompanionLeft U P'.loose).cell (cellId m))
          (Restriction.ofConjointRight Q.loose V').cell)
        (id_comp u) (id_comp v))
      s.w.symm t.w.symm =
    vcomp (Restriction.ofCompanionConjoint H m K').cell
      (Extension.ofConjointCompanion P' m Q).cell rfl rfl := by
  refine Eq.trans ?_ (ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell H K' P' Q m).symm
  let eL : Cell H.loose (F'.loose ⊙ H.loose) f (𝟙 a) :=
    (Extension.ofConjointLeft F' H.loose).cell
  let eR : Cell K'.loose (K'.loose ⊙ G.loose) (𝟙 b) g :=
    (Extension.ofCompanionRight K'.loose G).cell
  let rL : Cell (U.loose ⊙ P'.loose) P'.loose u (𝟙 a) :=
    (Restriction.ofCompanionLeft U P'.loose).cell
  let rR : Cell (Q.loose ⊙ V'.loose) Q.loose (𝟙 b) v :=
    (Restriction.ofConjointRight Q.loose V').cell
  let βL : Globular (F'.loose ⊙ H.loose) (U.loose ⊙ P'.loose) := commSqComparison F' H U P' s
  let βR : Globular (K'.loose ⊙ G.loose) (Q.loose ⊙ V'.loose) := commSqComparison K' G Q V' t.flip
  change vcomp (hcomp (hcomp eL (cellId m)) eR)
      (vcomp (hcomp (hcomp βL (cellId m)) βR) (hcomp (hcomp rL (cellId m)) rR)
        (id_comp u) (id_comp v))
      s.w.symm t.w.symm = _
  have hL : ∀ {f' : a' ⟶ x} (hf : f ≫ u = f'), vcomp eL (vcomp βL rL (id_comp u) (id_comp (𝟙 a)))
        hf (id_comp (𝟙 a)) =
      vcomp H.counit P'.unit (s.w.trans hf) (id_comp (𝟙 a)) := by
    intro f' hf; cases hf
    exact ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell F' H U P' s
  have hR : ∀ {g' : b' ⟶ y} (hg : g ≫ v = g'), vcomp eR (vcomp βR rR (id_comp (𝟙 b)) (id_comp v))
        (id_comp (𝟙 b)) hg =
      vcomp K'.counit Q.unit (id_comp (𝟙 b)) (t.flip.w.symm.trans hg) := by
    intro g' hg; cases hg
    exact ofCompanionRight_cell_vcomp_commSqComparison_vcomp_ofConjointRight_cell K' G Q V' t.flip
  rw [← interchange (hf := id_comp u) (hg := id_comp (𝟙 b)) (hh := id_comp v),
    ← interchange (hf := id_comp u) (hg := id_comp (𝟙 a)) (hh := id_comp (𝟙 b)), id_vcomp,
    ← interchange (hf := s.w.symm) (hg := id_comp (𝟙 b)) (hh := t.w.symm),
    ← interchange (hf := s.w.symm) (hg := id_comp (𝟙 a)) (hh := id_comp (𝟙 b)), id_vcomp,
    hL s.w.symm, hR t.w.symm, ← interchange (hf := rfl) (hg := id_comp (𝟙 b)) (hh := rfl),
    ← interchange (hf := rfl) (hg := id_comp (𝟙 a)) (hh := id_comp (𝟙 b)), id_vcomp]

/-- Choice-free loose-composite formula: the Beck–Chevalley comparison for companions and
conjoints equals the loose composite of the two square comparison cells and `cellId m`,
conjugated by `fiveFactorReassoc`. -/
theorem Restriction.beckChevalley_ofCompanionConjoint_eq
    (H : Companion h) (K' : Conjoint k) (P' : Conjoint p) (Q : Companion q)
    (F' : Conjoint f) (G : Companion g) (U : Companion u) (V' : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    (Restriction.ofCompanionConjoint H m K').beckChevalley (Extension.ofConjointCompanion P' m Q)
        (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G)
        (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V') s t =
      Globular.comp (fiveFactorReassoc F'.loose H.loose m K'.loose G.loose).hom (Globular.comp
          (hcomp (hcomp (commSqComparison F' H U P' s) (cellId m))
            (commSqComparison K' G Q V' t.flip))
          (fiveFactorReassoc U.loose P'.loose m Q.loose V'.loose).inv) := by
  let A := (fiveFactorReassoc F'.loose H.loose m K'.loose G.loose).hom
  let B := hcomp (hcomp (commSqComparison F' H U P' s) (cellId m))
    (commSqComparison K' G Q V' t.flip)
  let C := (fiveFactorReassoc U.loose P'.loose m Q.loose V'.loose).inv
  let eCell : Cell ((H.loose ⊙ m) ⊙ K'.loose)
      ((F'.loose ⊙ ((H.loose ⊙ m) ⊙ K'.loose)) ⊙ G.loose) f g :=
    (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G).cell
  let rCell : Cell ((U.loose ⊙ ((P'.loose ⊙ m) ⊙ Q.loose)) ⊙ V'.loose)
      ((P'.loose ⊙ m) ⊙ Q.loose) u v :=
    (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V').cell
  let eL : Cell H.loose (F'.loose ⊙ H.loose) f (𝟙 a) :=
    (Extension.ofConjointLeft F' H.loose).cell
  let eR : Cell K'.loose (K'.loose ⊙ G.loose) (𝟙 b) g :=
    (Extension.ofCompanionRight K'.loose G).cell
  let rL : Cell (U.loose ⊙ P'.loose) P'.loose u (𝟙 a) :=
    (Restriction.ofCompanionLeft U P'.loose).cell
  let rR : Cell (Q.loose ⊙ V'.loose) Q.loose (𝟙 b) v :=
    (Restriction.ofConjointRight Q.loose V').cell
  have he : vcomp eCell A (comp_id f) (comp_id g) = hcomp (hcomp eL (cellId m)) eR :=
    extendCell_vcomp_fiveFactorReassoc_hom F' H.loose m K'.loose G
  have hr : vcomp C rCell (id_comp u) (id_comp v) = hcomp (hcomp rL (cellId m)) rR :=
    fiveFactorReassoc_inv_vcomp_restrictCell U P'.loose m Q.loose V'
  rw [Globular.comp_def, Globular.comp_def]
  refine (Restriction.beckChevalley_unique (Restriction.ofCompanionConjoint H m K')
    (Extension.ofConjointCompanion P' m Q)
    (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G)
    (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V') s t _ ?_).symm
  change vcomp eCell (vcomp (vcomp A (vcomp B C (id_comp (𝟙 x')) (id_comp (𝟙 y')))
        (id_comp (𝟙 x')) (id_comp (𝟙 y'))) rCell
      (id_comp u) (id_comp v)) s.w.symm t.w.symm = _
  rw [vcomp_assoc_right_globular_left A (vcomp B C (id_comp (𝟙 x')) (id_comp (𝟙 y'))) rCell
      (id_comp _) (id_comp _) (id_comp u) (id_comp v),
    vcomp_assoc_right_globular_left B C rCell (id_comp _) (id_comp _) (id_comp u) (id_comp v),
    hr, vcomp_assoc_globular_middle eCell A _ (id_comp u) (id_comp v) s.w.symm t.w.symm, he]
  exact hcomp_three_pasting_eq H K' P' Q F' G U V' s t m

/-- If both square comparison cells are invertible, then the choice-free Beck–Chevalley comparison
is invertible. -/
theorem Restriction.isIsoCell_beckChevalley_ofCompanionConjoint
    (H : Companion h) (K' : Conjoint k) (P' : Conjoint p) (Q : Companion q)
    (F' : Conjoint f) (G : Companion g) (U : Companion u) (V' : Conjoint v)
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b)
    [IsIsoCell (commSqComparison F' H U P' s)]
    [IsIsoCell (commSqComparison K' G Q V' t.flip)] :
    IsIsoCell ((Restriction.ofCompanionConjoint H m K').beckChevalley
        (Extension.ofConjointCompanion P' m Q)
        (Extension.ofConjointCompanion F' ((H.loose ⊙ m) ⊙ K'.loose) G)
        (Restriction.ofCompanionConjoint U ((P'.loose ⊙ m) ⊙ Q.loose) V') s t) := by
  rw [Restriction.beckChevalley_ofCompanionConjoint_eq]
  exact @Globular.isIsoCell_comp _ _ _ _ _ _ _ _ _ _ (CellIso.isIsoCell _)
    (@Globular.isIsoCell_comp _ _ _ _ _ _ _ _ _ _ inferInstance (isIsoCell_inv _))

end BeckChevalleyLooseComp

namespace IsEquipment

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D] [IsEquipment D]
  {a' b' a b x' y' x y : D}
  {h : a' ⟶ a} {k : b' ⟶ b} {f : a' ⟶ x'} {g : b' ⟶ y'}
  {p : a ⟶ x} {q : b ⟶ y} {u : x' ⟶ x} {v : y' ⟶ y}

/-- The canonical comparison cell `f^* ⊙ h_! ⇒ u_! ⊙ p^*` for a commuting square in an equipment,
using the chosen companions and conjoints. -/
noncomputable def commSqComparison (s : CommSq h f p u) :
    Globular ((Conjoint.choose f).loose ⊙ (Companion.choose h).loose)
      ((Companion.choose u).loose ⊙ (Conjoint.choose p).loose) :=
  TauCeti.commSqComparison (Conjoint.choose f) (Companion.choose h)
    (Companion.choose u) (Conjoint.choose p) s

theorem commSqComparison_def (s : CommSq h f p u) :
    commSqComparison s = TauCeti.commSqComparison (Conjoint.choose f) (Companion.choose h)
        (Companion.choose u) (Conjoint.choose p) s := (rfl)

/-- Left one-sided pasting characterization of `IsEquipment.commSqComparison`. -/
theorem ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell
    (s : CommSq h f p u) :
    vcomp (Extension.ofConjointLeft (Conjoint.choose f) (Companion.choose h).loose).cell
        (vcomp (commSqComparison s)
          (Restriction.ofCompanionLeft (Companion.choose u) (Conjoint.choose p).loose).cell
          (id_comp u) (id_comp (𝟙 a)))
        rfl (id_comp (𝟙 a)) =
      vcomp (Companion.choose h).counit (Conjoint.choose p).unit s.w (id_comp (𝟙 a)) :=
  TauCeti.ofConjointLeft_cell_vcomp_commSqComparison_vcomp_ofCompanionLeft_cell _ _ _ _ s

/-- Right one-sided pasting characterization of `IsEquipment.commSqComparison`. -/
theorem ofCompanionRight_cell_vcomp_commSqComparison_vcomp_ofConjointRight_cell
    (s : CommSq h f p u) :
    vcomp (Extension.ofCompanionRight (Conjoint.choose f).loose (Companion.choose h)).cell
        (vcomp (commSqComparison s)
          (Restriction.ofConjointRight (Companion.choose u).loose (Conjoint.choose p)).cell
          (id_comp (𝟙 x')) (id_comp p))
        (id_comp (𝟙 x')) rfl =
      vcomp (Conjoint.choose f).counit (Companion.choose u).unit (id_comp (𝟙 x')) s.w.symm :=
  TauCeti.ofCompanionRight_cell_vcomp_commSqComparison_vcomp_ofConjointRight_cell _ _ _ _ s

/-- Symmetric four-cell unit/counit pasting characterization of `IsEquipment.commSqComparison`. -/
theorem hcomp_unit_vcomp_commSqComparison_vcomp_hcomp_counit (s : CommSq h f p u) :
    vcomp (vcomp (leftUnitorInv (looseId a'))
          (hcomp (Conjoint.choose f).unit (Companion.choose h).unit)
          (id_comp f) (id_comp h))
        (vcomp (commSqComparison s)
          (vcomp (hcomp (Companion.choose u).counit (Conjoint.choose p).counit)
            (leftUnitor (looseId x)) (comp_id u) (comp_id p))
          (id_comp u) (id_comp p))
        s.w.symm rfl =
      unitCell (h ≫ p) :=
  TauCeti.hcomp_unit_vcomp_commSqComparison_vcomp_hcomp_counit _ _ _ _ s

/-- Uniqueness of `IsEquipment.commSqComparison` from the symmetric four-cell pasting equation. -/
theorem commSqComparison_unique (s : CommSq h f p u)
    (β : Globular ((Conjoint.choose f).loose ⊙ (Companion.choose h).loose)
      ((Companion.choose u).loose ⊙ (Conjoint.choose p).loose))
    (hβ : vcomp (vcomp (leftUnitorInv (looseId a'))
            (hcomp (Conjoint.choose f).unit (Companion.choose h).unit)
            (id_comp f) (id_comp h))
          (vcomp β (vcomp (hcomp (Companion.choose u).counit (Conjoint.choose p).counit)
              (leftUnitor (looseId x)) (comp_id u) (comp_id p))
            (id_comp u) (id_comp p))
          s.w.symm rfl =
        unitCell (h ≫ p)) :
    β = commSqComparison s :=
  TauCeti.commSqComparison_unique _ _ _ _ s β hβ

/-- `IsEquipment.commSqComparison` is the bicategorical mate of the canonical comparison
isomorphism between the composite chosen companions. -/
theorem commSqComparison_eq_mateEquiv (s : CommSq h f p u) :
    commSqComparison s = Bicategory.mateEquiv ((Companion.choose f).adjunction (Conjoint.choose f))
        ((Companion.choose p).adjunction (Conjoint.choose p))
        ((((Companion.choose h).comp (Companion.choose p)).cast s.w).uniqueUpToIso
          ((Companion.choose f).comp (Companion.choose u))).hom :=
  TauCeti.commSqComparison_eq_mateEquiv _ _ _ _ _ _ s

/-- Under the chosen formulas `restrict h m k = (h_! ⊙ m) ⊙ k^*` and
`extend f n g = (f^* ⊙ n) ⊙ g_!`, the Beck–Chevalley comparison `IsEquipment.beckChevalley s t m`
is the loose composite of `commSqComparison s`, `cellId m`, and `commSqComparison t.flip`,
conjugated by `fiveFactorReassoc`. -/
theorem beckChevalley_eq_hcomp (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b) :
    beckChevalley s t m = Globular.comp
        (fiveFactorReassoc (Conjoint.choose f).loose (Companion.choose h).loose m
          (Conjoint.choose k).loose (Companion.choose g).loose).hom
        (Globular.comp (hcomp (hcomp (commSqComparison s) (cellId m)) (commSqComparison t.flip))
          (fiveFactorReassoc (Companion.choose u).loose (Conjoint.choose p).loose m
            (Companion.choose q).loose (Conjoint.choose v).loose).inv) := by
  symm
  apply beckChevalley_unique
  rw [extendCell_eq_ofConjointCompanion f (restrict h m k) g,
    restrictCell_eq_ofCompanionConjoint u (extend p m q) v,
    restrictCell_eq_ofCompanionConjoint h m k, extendCell_eq_ofConjointCompanion p m q,
    commSqComparison_def s, commSqComparison_def t.flip,
    ← Restriction.beckChevalley_ofCompanionConjoint_eq
      (Companion.choose h) (Conjoint.choose k) (Conjoint.choose p) (Companion.choose q)
      (Conjoint.choose f) (Companion.choose g) (Companion.choose u) (Conjoint.choose v) s t m]
  exact Restriction.cell_vcomp_beckChevalley_vcomp_cell
    (Restriction.ofCompanionConjoint (Companion.choose h) m (Conjoint.choose k))
    (Extension.ofConjointCompanion (Conjoint.choose p) m (Companion.choose q))
    (Extension.ofConjointCompanion (Conjoint.choose f) (restrict h m k) (Companion.choose g))
    (Restriction.ofCompanionConjoint (Companion.choose u) (extend p m q) (Conjoint.choose v))
    s t

/-- If both square comparison cells are invertible cells, then `IsEquipment.beckChevalley s t m`
is an invertible cell. -/
theorem isIsoCell_beckChevalley_of_isIsoCell_commSqComparison
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b)
    [IsIsoCell (commSqComparison s)] [IsIsoCell (commSqComparison t.flip)] :
    IsIsoCell (beckChevalley s t m) := by
  rw [beckChevalley_eq_hcomp]
  exact @Globular.isIsoCell_comp _ _ _ _ _ _ _ _ _ _ (CellIso.isIsoCell _)
    (@Globular.isIsoCell_comp _ _ _ _ _ _ _ _ _ _ inferInstance (isIsoCell_inv _))

/-- If both square comparison cells are isomorphisms in `LooseHom`, then
`IsEquipment.beckChevalley s t m` is an isomorphism in `LooseHom`. -/
theorem isIso_beckChevalley_of_isIso_commSqComparison
    (s : CommSq h f p u) (t : CommSq k g q v) (m : Loose a b)
    [IsIso (C := LooseHom _ _) (commSqComparison s)]
    [IsIso (C := LooseHom _ _) (commSqComparison t.flip)] :
    IsIso (C := LooseHom _ _) (beckChevalley s t m) := by
  have : IsIsoCell (commSqComparison s) := (Globular.isIsoCell_iff_isIso _).mpr inferInstance
  have : IsIsoCell (commSqComparison t.flip) := (Globular.isIsoCell_iff_isIso _).mpr inferInstance
  exact (Globular.isIsoCell_iff_isIso _).mp
    (isIsoCell_beckChevalley_of_isIsoCell_commSqComparison s t m)

end IsEquipment

end TauCeti
