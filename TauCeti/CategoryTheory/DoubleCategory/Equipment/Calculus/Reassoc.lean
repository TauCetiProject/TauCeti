/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Associator

/-!
# Reassociation of restriction and extension cells

The five-arrow associator identifies restriction of a three-arrow composite with the loose
composite of a left restriction, the middle identity cell, and a right restriction. Tight
opposition gives the corresponding formula for extension cells. These identities express the
universal cells in coordinates adapted to horizontal pasting.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Corollary 4.13.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- The five-arrow associator identifies the two-sided restriction cell with the loose
composite of the two one-sided restriction cells and the middle identity. -/
@[simp]
theorem Restriction.reassocFiveIso_hom_vcomp_cell {a' a b c d d' : D}
    {f : a' ⟶ a} {g : d' ⟶ d} (F : Companion f) (G : Conjoint g)
    (l : Loose a b) (m : Loose b c) (r : Loose c d) :
    vcomp (reassocFiveIso F.loose l m r G.loose).hom
        (hcomp (hcomp (vcomp (hcomp F.counit (cellId l)) (leftUnitor l)
            (Category.comp_id f) (Category.comp_id (𝟙 b))) (cellId m))
          (vcomp (hcomp (cellId r) G.counit) (rightUnitor r)
            (Category.comp_id (𝟙 c)) (Category.comp_id g)))
        (Category.id_comp f) (Category.id_comp g) =
      (Restriction.ofCompanionConjoint F ((l ⊙ m) ⊙ r) G).cell := by
  have hn := (reassocFiveIso_naturality F.counit (cellId l) (cellId m) (cellId r) G.counit)
  simp only [hcomp_cellId] at hn
  rw [Restriction.ofCompanionConjoint_cell_eq]
  rw [← vcomp_id (cellId m), interchange (hf := Category.comp_id f)
      (hg := Category.comp_id (𝟙 b)) (hh := Category.comp_id (𝟙 c)),
    interchange (hf := Category.comp_id f) (hg := Category.comp_id (𝟙 c))
      (hh := Category.comp_id g)]
  rw [← globular_vcomp_vcomp, ← hn, vcomp_vcomp_globular,
    reassocFiveIso_hom_vcomp_unitors, vcomp_vcomp_globular]

/-- The inverse reassociation identifies the two-sided restriction cell with the three
strip restriction cells. -/
@[simp]
theorem Restriction.reassocFiveIso_inv_vcomp_cell {a' a b c d d' : D}
    {f : a' ⟶ a} {g : d' ⟶ d} (F : Companion f) (G : Conjoint g)
    (l : Loose a b) (m : Loose b c) (r : Loose c d) :
    vcomp (reassocFiveIso F.loose l m r G.loose).inv
        (Restriction.ofCompanionConjoint F ((l ⊙ m) ⊙ r) G).cell
        (Category.id_comp f) (Category.id_comp g) =
      hcomp (hcomp (vcomp (hcomp F.counit (cellId l)) (leftUnitor l)
            (Category.comp_id f) (Category.comp_id (𝟙 b))) (cellId m))
        (vcomp (hcomp (cellId r) G.counit) (rightUnitor r)
            (Category.comp_id (𝟙 c)) (Category.comp_id g)) := by
  rw [← Restriction.reassocFiveIso_hom_vcomp_cell F G l m r,
    ← globular_vcomp_vcomp]
  rw [CellIso.inv_hom_id, id_vcomp]

/-- Reassociation carries the two-sided extension cell to the three strip extension cells. -/
@[simp]
theorem Extension.cell_vcomp_reassocFiveIso_hom {a' a b c d d' : D}
    {f : a ⟶ a'} {g : d ⟶ d'} (F : Conjoint f) (G : Companion g)
    (l : Loose a b) (m : Loose b c) (r : Loose c d) :
    vcomp (Extension.ofConjointCompanion F ((l ⊙ m) ⊙ r) G).cell
        (reassocFiveIso F.loose l m r G.loose).hom
        (Category.comp_id f) (Category.comp_id g) =
      hcomp (hcomp (vcomp (leftUnitorInv l) (hcomp F.unit (cellId l))
            (Category.id_comp f) (Category.id_comp (𝟙 b))) (cellId m))
        (vcomp (rightUnitorInv r) (hcomp (cellId r) G.unit)
            (Category.id_comp (𝟙 c)) (Category.id_comp g)) := by
  rw [← Extension.ofConjointLeft_cell, ← Extension.ofCompanionRight_cell]
  have h := congrArg TightOp.Cell.unop
    (Restriction.reassocFiveIso_inv_vcomp_cell
      ((Companion.tightOpEquivConjoint f).symm F)
      ((Conjoint.tightOpEquivCompanion g).symm G)
      (TightOp.opLoose l) (TightOp.opLoose m) (TightOp.opLoose r))
  rw [← Restriction.ofCompanionLeft_cell, ← Restriction.ofConjointRight_cell] at h
  -- Normalize the bundled loose endpoints before transporting the tight composite.
  erw [TightOp.unop_vcomp] at h
  erw [TightOp.unop_hcomp, TightOp.unop_hcomp, TightOp.unop_cellId] at h
  erw [unop_reassocFiveIso_inv] at h
  -- The one-sided extension cells are defined by this tight-opposite transport.
  convert h using 1 <;> rfl

/-- The inverse reassociation carries the three strip extension cells to the two-sided cell. -/
@[simp]
theorem Extension.cell_vcomp_reassocFiveIso_inv {a' a b c d d' : D}
    {f : a ⟶ a'} {g : d ⟶ d'} (F : Conjoint f) (G : Companion g)
    (l : Loose a b) (m : Loose b c) (r : Loose c d) :
    vcomp
        (hcomp (hcomp (vcomp (leftUnitorInv l) (hcomp F.unit (cellId l))
            (Category.id_comp f) (Category.id_comp (𝟙 b))) (cellId m))
          (vcomp (rightUnitorInv r) (hcomp (cellId r) G.unit)
            (Category.id_comp (𝟙 c)) (Category.id_comp g)))
        (reassocFiveIso F.loose l m r G.loose).inv
        (Category.comp_id f) (Category.comp_id g) =
      (Extension.ofConjointCompanion F ((l ⊙ m) ⊙ r) G).cell := by
  rw [← Extension.cell_vcomp_reassocFiveIso_hom F G l m r]
  -- The extension's bundled loose projection reduces to the associator's domain.
  erw [vcomp_vcomp_globular, CellIso.hom_inv_id, vcomp_id]

/-- Pasting the two-sided restriction and extension cells cancels their unit padding,
leaving the loose composite of the binding counits followed by the binding units. -/
theorem Restriction.ofCompanionConjoint_cell_vcomp_ofConjointCompanion_cell
    {a' b' a b c d : D} {h : a' ⟶ a} {k : b' ⟶ b} {p : a ⟶ c} {q : b ⟶ d}
    (H : Companion h) (K : Conjoint k)
    (P : Conjoint p) (Q : Companion q) (m : Loose a b) :
    vcomp (m := (H.loose ⊙ m) ⊙ K.loose) (p := (P.loose ⊙ m) ⊙ Q.loose)
        (Restriction.ofCompanionConjoint H m K).cell
        (Extension.ofConjointCompanion P m Q).cell rfl rfl =
      vcomp (hcomp (hcomp H.counit (cellId m)) K.counit)
        (hcomp (hcomp P.unit (cellId m)) Q.unit) rfl rfl := by
  -- The restriction removes the unit padding and the extension inserts it again.
  rw [Restriction.ofCompanionConjoint_cell_eq, Extension.ofConjointCompanion_cell_eq]
  rw [PseudoDoubleCategory.vcomp_globular_vcomp _ _ _ rfl rfl]
  simp only [PseudoDoubleCategory.globular_vcomp_vcomp,
    PseudoDoubleCategory.vcomp_globular_vcomp]
  simp only [← PseudoDoubleCategory.globular_vcomp_vcomp,
    PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.rightUnitor_vcomp_inv,
    PseudoDoubleCategory.id_vcomp]

end TauCeti
