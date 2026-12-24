/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.UnitPure
public import TauCeti.CategoryTheory.DoubleCategory.Tabulator.Strong

/-!
# Monomorphisms are inclusions in the presence of strong tabulators

In a unit-pure pseudo double category every inclusion is a monomorphism of the tight category
(`TauCeti.mono_of_isInclusion`). This file proves the converse when tabulators are strong.

Let `f : a ⟶ b` be a monomorphism and let `R` be a restriction of the loose identity on `b` along
`(f, f)`, such as the kernel `f_! ⊙ f^*` of `f` in an equipment. A cell
`Cell (looseId h) R.loose u v` composed with the cartesian cell of `R` is a cell between loose
identities with frames `u ≫ f` and `v ≫ f`; by unit-purity these are equal, so `u = v`, and the
cell is unique. Hence `R.loose` is tabulated by `a` itself with both legs the identity, its
tabulating cell being the factorization of the unit cell of `f` through `R`
(`TauCeti.Restriction.tabulatorOfMono`). This tabulator is strong exactly when `f` is an
inclusion (`TauCeti.Restriction.isStrong_tabulatorOfMono_iff`): both say that the globular cell
`looseId a ⟶ R.loose` it carries is invertible. Consequently, in a unit-pure equipment with strong
tabulators the inclusions are exactly the monomorphisms (`TauCeti.isInclusion_iff_mono`).

A pseudo double category is *functionally complete* (`TauCeti.IsFunctionallyComplete`) when it
has strong tabulators whose legs are jointly monic. The legs of a tabulator in a flat pseudo double
category are jointly monic (`TauCeti.Tabulator.jointlyMono₂_of_isFlat`), so a flat pseudo double
category with strong tabulators is functionally complete
(`TauCeti.IsFunctionallyComplete.of_isFlat`).

## Main declarations

* `TauCeti.Restriction.tabulatorOfMono`: the tabulator of a restriction of a loose identity along
  a monomorphism on both sides.
* `TauCeti.Restriction.isStrong_tabulatorOfMono_iff`: that tabulator is strong iff the
  monomorphism is an inclusion.
* `TauCeti.isInclusion_of_mono`, `TauCeti.isInclusion_iff_mono`: in a unit-pure equipment with
  strong tabulators, the inclusions are the monomorphisms.
* `TauCeti.IsFunctionallyComplete`, `TauCeti.IsFunctionallyComplete.of_isFlat`.

## References

* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)),
  Lemma 4.6 and Definition 4.8.
* K. Hoshino and H. Nasu, *Double categories of relations relative to factorisation systems*,
  Applied Categorical Structures **33** (2025), no. 2
  ([arXiv:2310.19428v3](https://arxiv.org/abs/2310.19428v3)), Lemma 4.1.4 and Corollary 4.1.5
  (arXiv numbering).
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

/-! ### Functionally complete pseudo double categories -/

/-- A pseudo double category is *functionally complete* when it has strong tabulators and the
legs of every tabulator are jointly monic. -/
class IsFunctionallyComplete (D : Type u) [Category.{v} D]
    [PseudoDoubleCategoryStruct.{u, v, w, x} D] : Prop extends HasStrongTabulators D where
  /-- The legs of every tabulator are jointly monic. -/
  jointlyMono₂ : ∀ {a b : D} {m : Loose a b} (T : Tabulator m), JointlyMono₂ T.left T.right

attribute [instance] IsFunctionallyComplete.jointlyMono₂

section Struct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- In a flat pseudo double category the legs of a tabulator are jointly monic. -/
instance Tabulator.jointlyMono₂_of_isFlat [IsFlat D] {a b : D} {m : Loose a b}
    (T : Tabulator m) : JointlyMono₂ T.left T.right :=
  ⟨fun _ _ _ hl hr => T.hom_ext_of_isFlat hl hr⟩

/-- A flat pseudo double category with strong tabulators is functionally complete. -/
theorem IsFunctionallyComplete.of_isFlat [IsFlat D] [HasStrongTabulators D] :
    IsFunctionallyComplete D where
  jointlyMono₂ _ := inferInstance

end Struct

section Pseudo

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### The tabulator of the kernel of a monomorphism -/

section Kernel

variable [(PseudoDoubleCategory.unit D).Full] {a b : D} {f : a ⟶ b} [Mono f]

namespace Restriction

variable (R : Restriction f (looseId b) f)

/-- In a unit-pure pseudo double category, a restriction `R` of the loose identity on `b` along a
monomorphism `f : a ⟶ b` on both sides is tabulated by `a` with both legs the identity. The
tabulating cell is the factorization of the unit cell of `f` through `R`. -/
-- Exposed so that the apex, the legs and the cell of `R.tabulatorOfMono` reduce to `a`, `𝟙 a` and
-- the factorization of `unitCell f`, which the statements of the `tabulatorOfMono_*` lemmas below
-- require.
@[expose]
def tabulatorOfMono : Tabulator R.loose where
  pt := a
  left := 𝟙 a
  right := 𝟙 a
  cell := R.lift (unitCell f) (Category.id_comp f) (Category.id_comp f)
  lift {_ u _} _ := u
  lift_left _ := Category.comp_id _
  lift_right θ := (Category.comp_id _).trans
    ((cancel_mono f).mp (eq_of_cell_looseId (vcomp θ R.cell rfl rfl)))
  unitCell_lift_vcomp _ := IsCartesianCell.vcomp_ext R.cell rfl rfl (Subsingleton.elim _ _)
  lift_unique _ u hl _ _ := (Category.comp_id u).symm.trans hl

@[simp]
theorem tabulatorOfMono_pt : R.tabulatorOfMono.pt = a := (rfl)

@[simp]
theorem tabulatorOfMono_left : R.tabulatorOfMono.left = 𝟙 a := (rfl)

@[simp]
theorem tabulatorOfMono_right : R.tabulatorOfMono.right = 𝟙 a := (rfl)

@[simp]
theorem tabulatorOfMono_cell :
    R.tabulatorOfMono.cell = R.lift (unitCell f) (Category.id_comp f) (Category.id_comp f) :=
  (rfl)

@[simp]
theorem tabulatorOfMono_lift {h : D} {u v : h ⟶ a} (θ : Cell (looseId h) R.loose u v) :
    R.tabulatorOfMono.lift θ = u := (rfl)

/-- In a unit-pure pseudo double category, for a monomorphism `f` and a restriction `R` of the
loose identity on its target along `(f, f)`, the tabulator `R.tabulatorOfMono` is strong iff `f`
is an inclusion. -/
theorem isStrong_tabulatorOfMono_iff : R.tabulatorOfMono.IsStrong ↔ IsInclusion f := by
  rw [Tabulator.isStrong_iff, isInclusion_iff_isCartesianCell_unitCell]
  -- The cell of `R.tabulatorOfMono` is the factorization of `unitCell f` through `R`
  -- (`tabulatorOfMono_cell`); it cannot be rewritten in place because its frames and apex are
  -- those of `R.tabulatorOfMono`, which are only definitionally `𝟙 a` and `a`.
  change IsOpcartesianCell (R.lift (unitCell f) (Category.id_comp f) (Category.id_comp f)) ↔ _
  rw [← isIsoCell_iff_isOpcartesianCell, isIsoCell_iff_isCartesianCell,
    ← IsCartesianCell.vcomp_iff_of_isCartesianCell _ R.cell (Category.id_comp f)
      (Category.id_comp f), R.lift_vcomp]

end Restriction

end Kernel

/-! ### Monomorphisms are inclusions -/

section Equipment

variable [(PseudoDoubleCategory.unit D).Full] [IsEquipment D] [HasStrongTabulators D]

/-- In a unit-pure equipment with strong tabulators every monomorphism of the tight category is an
inclusion. -/
theorem isInclusion_of_mono {a b : D} (f : a ⟶ b) [Mono f] : IsInclusion f :=
  (Restriction.isStrong_tabulatorOfMono_iff
    (Restriction.kernel (Companion.choose f) (Conjoint.choose f))).mp (Tabulator.isStrong _)

/-- In a unit-pure equipment with strong tabulators the inclusions are exactly the monomorphisms
of the tight category. -/
@[simp]
theorem isInclusion_iff_mono {a b : D} (f : a ⟶ b) : IsInclusion f ↔ Mono f :=
  ⟨fun _ => inferInstance, fun _ => isInclusion_of_mono f⟩

end Equipment

end Pseudo

end TauCeti
