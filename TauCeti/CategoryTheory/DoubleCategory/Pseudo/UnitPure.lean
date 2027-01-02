/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Flat
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic

/-!
# Unit-pure pseudo double categories

A pseudo double category `D` is *unit-pure* when its loose-unit functor
`PseudoDoubleCategory.unit D : D ⥤ LooseArrow D` is full. Since a morphism
`(unit D).obj a ⟶ (unit D).obj b` is a cell `Cell (looseId a) (looseId b) f g`, this says that
every cell between loose identities has equal frames `f = g` and is the unit cell `unitCell f`
(`TauCeti.full_unit_iff`). We state unit-purity as the Mathlib property
`(PseudoDoubleCategory.unit D).Full`; it is equivalent to local discreteness of the tight
2-category (`TauCeti.TightBicat.isLocallyDiscrete_iff_full_unit`).

## Main declarations

* `TauCeti.eq_of_cell_looseId`, `TauCeti.cell_looseId_eq_unitCell` and the instances
  `TauCeti.subsingleton_cell_looseId`, `TauCeti.subsingleton_cell_looseId_comp_looseId`: cells
  between loose identities in a unit-pure double category.
* `TauCeti.full_unit_iff`, `TauCeti.full_unit_iff_of_isFlat`: elementary characterizations of
  unit-purity.

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Definition 4.3.7 and Remark 4.3.8.
* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)),
  Definition 4.3.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### Cells between loose identities -/

section Cells

variable [(PseudoDoubleCategory.unit D).Full]

/-- In a unit-pure pseudo double category, the two frames of a cell between loose identities are
equal. -/
theorem eq_of_cell_looseId {a b : D} {f g : a ⟶ b} (α : Cell (looseId a) (looseId b) f g) :
    f = g := by
  obtain ⟨h, hh⟩ := (PseudoDoubleCategory.unit D).map_surjective
    (⟨f, g, α⟩ : (PseudoDoubleCategory.unit D).obj a ⟶ (PseudoDoubleCategory.unit D).obj b)
  rw [PseudoDoubleCategory.unit_map] at hh
  obtain ⟨rfl, rfl, -⟩ := LooseArrow.Hom.mk.inj hh
  rfl

/-- In a unit-pure pseudo double category, the only cell between loose identities with both frames
`f` is the unit cell of `f`. -/
theorem cell_looseId_eq_unitCell {a b : D} {f : a ⟶ b} (α : Cell (looseId a) (looseId b) f f) :
    α = unitCell f := by
  obtain ⟨h, hh⟩ := (PseudoDoubleCategory.unit D).map_surjective
    (⟨f, f, α⟩ : (PseudoDoubleCategory.unit D).obj a ⟶ (PseudoDoubleCategory.unit D).obj b)
  rw [PseudoDoubleCategory.unit_map] at hh
  obtain ⟨rfl, -, hα⟩ := LooseArrow.Hom.mk.inj hh
  exact (eq_of_heq hα).symm

/-- In a unit-pure pseudo double category there is at most one cell between loose identities with
given frames. -/
instance subsingleton_cell_looseId {a b : D} {f g : a ⟶ b} :
    Subsingleton (Cell (looseId a) (looseId b) f g) where
  allEq α β := by
    obtain rfl := eq_of_cell_looseId α
    rw [cell_looseId_eq_unitCell α, cell_looseId_eq_unitCell β]

/-- In a unit-pure pseudo double category there is at most one cell from `looseId a ⊙ looseId a`
to a loose identity with given frames: precomposition with the invertible left unitor
`looseId a ⟶ looseId a ⊙ looseId a` is injective. -/
instance subsingleton_cell_looseId_comp_looseId {a b : D} {f g : a ⟶ b} :
    Subsingleton (Cell (looseId a ⊙ looseId a) (looseId b) f g) where
  allEq α β := by
    have key (γ : Cell (looseId a ⊙ looseId a) (looseId b) f g) :
        γ = vcomp (leftUnitor (looseId a))
          (vcomp (leftUnitorInv (looseId a)) γ (Category.id_comp f) (Category.id_comp g))
          (Category.id_comp f) (Category.id_comp g) := by
      rw [PseudoDoubleCategory.vcomp_assoc_globular_left,
        PseudoDoubleCategory.leftUnitor_vcomp_inv, PseudoDoubleCategory.id_vcomp]
    rw [key α, key β, Subsingleton.elim (vcomp (leftUnitorInv (looseId a)) α _ _)]

end Cells

/-- A pseudo double category is unit-pure iff every cell between loose identities has equal
frames and, when its frames are both `f`, is the unit cell of `f`. -/
theorem full_unit_iff :
    (PseudoDoubleCategory.unit D).Full ↔
      (∀ {a b : D} {f g : a ⟶ b}, Cell (looseId a) (looseId b) f g → f = g) ∧
        ∀ {a b : D} {f : a ⟶ b} (α : Cell (looseId a) (looseId b) f f), α = unitCell f := by
  refine ⟨fun _ => ⟨eq_of_cell_looseId, cell_looseId_eq_unitCell⟩, fun ⟨hfg, hα⟩ => ?_⟩
  refine ⟨fun {a b} φ => ?_⟩
  rcases φ with ⟨f, g, α⟩
  obtain rfl := hfg α
  exact ⟨f, LooseArrow.Hom.ext' rfl rfl (heq_of_eq (hα α).symm)⟩

/-- A flat pseudo double category is unit-pure iff every cell between loose identities has equal
frames. -/
theorem full_unit_iff_of_isFlat [IsFlat D] :
    (PseudoDoubleCategory.unit D).Full ↔
      ∀ {a b : D} {f g : a ⟶ b}, Cell (looseId a) (looseId b) f g → f = g :=
  full_unit_iff.trans ⟨fun h => h.1, fun h => ⟨h, fun _ => Subsingleton.elim _ _⟩⟩

end TauCeti
