/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.UnitPure
public import TauCeti.CategoryTheory.DoubleCategory.Tabulator.Pullback
public import TauCeti.CategoryTheory.DoubleCategory.Tabulator.Strong

/-!
# Monomorphisms are inclusions in the presence of strong tabulators

In a unit-pure pseudo double category every inclusion is a monomorphism of the tight category
(`TauCeti.mono_of_isInclusion`). This file proves the converse when tabulators are strong.

Let `f : a ⟶ b` be a monomorphism and let `R` be a restriction of the loose identity on `b` along
`(f, f)`, such as the kernel `f_! ⊙ f^*` of `f` in an equipment. The square with both legs `𝟙 a`
is a pullback of `(f, f)` (`CategoryTheory.IsKernelPair.id_of_mono`), so in a unit-pure pseudo
double category `R.loose` is tabulated by `a` itself with both legs the identity
(`TauCeti.Restriction.tabulatorOfIsPullback`), its tabulating cell being the factorization of the
unit cell of `f` through `R`. This tabulator is strong exactly when `f` is an inclusion
(`TauCeti.Restriction.isStrong_tabulatorOfIsPullback_id_iff`): both say that the globular cell
`looseId a ⟶ R.loose` it carries is invertible. Consequently, in a unit-pure equipment with strong
tabulators the inclusions are exactly the monomorphisms (`TauCeti.isInclusion_iff_mono`).

## Main declarations

* `TauCeti.Restriction.isStrong_tabulatorOfIsPullback_id_iff`: the tabulator of a restriction of
  a loose identity along a monomorphism on both sides, with both legs the identity, is strong iff
  the monomorphism is an inclusion.
* `TauCeti.isInclusion_of_mono`, `TauCeti.isInclusion_iff_mono`: in a unit-pure equipment with
  strong tabulators, the inclusions are the monomorphisms.

## References

* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)),
  Lemma 4.6.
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

section Pseudo

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### The tabulator of the kernel of a monomorphism -/

section Kernel

variable [(PseudoDoubleCategory.unit D).Full] {a b : D} {f : a ⟶ b}

namespace Restriction

variable (R : Restriction f (looseId b) f)

/-- In a unit-pure pseudo double category, for a restriction `R` of the loose identity on `b` along
`(f, f)`, the tabulator of `R.loose` with apex `a` and both legs `𝟙 a` given by the kernel pair
`sq` of a monomorphism `f` (see `CategoryTheory.IsKernelPair.id_of_mono`) is strong iff `f` is an
inclusion. -/
theorem isStrong_tabulatorOfIsPullback_id_iff (sq : IsKernelPair f (𝟙 a) (𝟙 a)) :
    (R.tabulatorOfIsPullback sq).IsStrong ↔ IsInclusion f := by
  rw [Tabulator.isStrong_iff, isInclusion_iff_isCartesianCell_unitCell]
  -- The cell of `R.tabulatorOfIsPullback sq` is the factorization of `unitCell (𝟙 a ≫ f)` through
  -- `R` (`tabulatorOfIsPullback_cell`); it cannot be rewritten in place because its frames and
  -- apex are those of `R.tabulatorOfIsPullback sq`, which are only definitionally `𝟙 a` and `a`.
  change IsOpcartesianCell (R.lift (unitCell (𝟙 a ≫ f)) rfl sq.w.symm) ↔ _
  rw [← isIsoCell_iff_isOpcartesianCell, isIsoCell_iff_isCartesianCell,
    ← IsCartesianCell.vcomp_iff_of_isCartesianCell _ R.cell rfl sq.w.symm, R.lift_vcomp,
    Category.id_comp]

end Restriction

end Kernel

/-! ### Monomorphisms are inclusions -/

section Equipment

variable [(PseudoDoubleCategory.unit D).Full] [IsEquipment D] [HasStrongTabulators D]

/-- In a unit-pure equipment with strong tabulators every monomorphism of the tight category is an
inclusion. -/
theorem isInclusion_of_mono {a b : D} (f : a ⟶ b) [Mono f] : IsInclusion f :=
  (Restriction.isStrong_tabulatorOfIsPullback_id_iff
    (Restriction.kernel (Companion.choose f) (Conjoint.choose f)) (IsKernelPair.id_of_mono f)).mp
    (Tabulator.isStrong _)

/-- In a unit-pure equipment with strong tabulators the inclusions are exactly the monomorphisms
of the tight category. -/
@[simp]
theorem isInclusion_iff_mono {a b : D} (f : a ⟶ b) : IsInclusion f ↔ Mono f :=
  ⟨fun _ => inferInstance, fun _ => isInclusion_of_mono f⟩

end Equipment

end Pseudo

end TauCeti
