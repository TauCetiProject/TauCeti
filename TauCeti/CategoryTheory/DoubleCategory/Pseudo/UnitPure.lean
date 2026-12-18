/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightBicat

/-!
# Unit-pure pseudo double categories

A pseudo double category `D` is *unit-pure* (`TauCeti.IsUnitPure D`) when every cell
`α : Cell (looseId a) (looseId b) f g` between loose identities has `f = g` and is the unit cell
`unitCell f`. Equivalently, the loose-unit functor `PseudoDoubleCategory.unit D : D ⥤ LooseArrow D`
is full (`TauCeti.isUnitPure_iff_full_unit`), or the tight 2-category `TightBicat D` is locally
discrete (`TauCeti.isUnitPure_iff_isLocallyDiscrete`). In the theory of cartesian equipments,
unit-purity is the hypothesis under which tabulators of `f_! ⊙ g^*` are pullbacks in the tight
category and inclusions are monomorphisms. The double categories of relations, spans and cospans are
unit-pure, while the double category of profunctors is not.

The characterisations through companions and conjoints are in
`TauCeti.CategoryTheory.DoubleCategory.Equipment.Proarrow.UnitPure`, and the tabulators of loose
identities in `TauCeti.CategoryTheory.DoubleCategory.Tabulator.UnitPure`.

## Main declarations

* `TauCeti.IsUnitPure`, `TauCeti.isUnitPure_iff_full_unit`,
  `TauCeti.isUnitPure_iff_isLocallyDiscrete`.

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Definition 4.3.7, Remark 4.3.8 and Examples 4.3.9, 4.3.10.
* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)),
  Definition 4.3.
* K. Hoshino and H. Nasu, *Double categories of relations relative to factorisation systems*,
  Applied Categorical Structures **33** (2025), no. 2
  ([arXiv:2310.19428](https://arxiv.org/abs/2310.19428)), Definition 4.1.1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section Struct

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A pseudo double category is *unit-pure* when every cell between loose identities is the unit
cell of a tight arrow: its two tight frames agree and it equals `unitCell` of their common value. -/
class IsUnitPure : Prop where
  /-- The tight frames of a cell between loose identities agree. -/
  eq_of_cell : ∀ {a b : D} {f g : a ⟶ b}, Cell (looseId a) (looseId b) f g → f = g
  /-- A cell between loose identities with equal frames `f` is `unitCell f`. -/
  eq_unitCell : ∀ {a b : D} {f : a ⟶ b} (α : Cell (looseId a) (looseId b) f f), α = unitCell f

variable {D}

/-- In a unit-pure pseudo double category, cells between loose identities with fixed frames form
a subsingleton. -/
instance IsUnitPure.instSubsingletonCell [IsUnitPure D] {a b : D} {f g : a ⟶ b} :
    Subsingleton (Cell (looseId a) (looseId b) f g) := by
  refine ⟨fun α β => ?_⟩
  obtain rfl := IsUnitPure.eq_of_cell α
  rw [IsUnitPure.eq_unitCell α, IsUnitPure.eq_unitCell β]

end Struct

section Pseudo

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- A pseudo double category is unit-pure iff its tight 2-category is locally discrete. -/
theorem isUnitPure_iff_isLocallyDiscrete :
    IsUnitPure D ↔ Bicategory.IsLocallyDiscrete (TightBicat D) := by
  refine ⟨fun _ _ _ =>
    { eq_of_hom := fun α => TightBicat.hom_ext (IsUnitPure.eq_of_cell α).symm
      subsingleton := fun _ _ => IsUnitPure.instSubsingletonCell },
    fun _ => ⟨fun {a b f g} α => ?_, fun {a b f} α => ?_⟩⟩
  -- A 2-cell `g' ⟶ f'` of `TightBicat D` is a cell between loose identities with frames `f, g`.
  · let f' : TightBicat.mk a ⟶ TightBicat.mk b := ⟨f⟩
    let g' : TightBicat.mk a ⟶ TightBicat.mk b := ⟨g⟩
    exact congrArg TightBicat.Hom.hom (IsDiscrete.eq_of_hom (X := g') (Y := f') α).symm
  · let f' : TightBicat.mk a ⟶ TightBicat.mk b := ⟨f⟩
    exact Subsingleton.elim (α := f' ⟶ f') α (unitCell f)

/-- A pseudo double category is unit-pure iff its loose-unit functor is full. -/
theorem isUnitPure_iff_full_unit : IsUnitPure D ↔ (PseudoDoubleCategory.unit D).Full :=
  isUnitPure_iff_isLocallyDiscrete.trans TightBicat.isLocallyDiscrete_iff_full_unit

/-- The loose-unit functor of a unit-pure pseudo double category is full. -/
instance IsUnitPure.full_unit [IsUnitPure D] : (PseudoDoubleCategory.unit D).Full :=
  isUnitPure_iff_full_unit.mp inferInstance

end Pseudo

end TauCeti
