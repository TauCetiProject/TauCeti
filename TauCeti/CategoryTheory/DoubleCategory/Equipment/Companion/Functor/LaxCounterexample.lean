/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Terminal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Non-normal lax double functor counterexample for companion preservation

This file constructs `LaxDoubleFunctor.boolMonoid`, a non-normal lax double functor from the
terminal pseudo double category `Discrete PUnit` to `MonoidalDouble (Type 0)` picking the boolean
AND monoid `(Bool, true, (&&))`, and proves that it fails to preserve the identity companion.
This shows that invertibility of the unit comparison cannot be dropped from
`LaxDoubleFunctor.mapCompanion`.

## Main declarations

* `TauCeti.LaxDoubleFunctor.boolMonoid`: the non-normal lax double functor picking the boolean AND
  monoid.
* `TauCeti.LaxDoubleFunctor.not_isNormal_boolMonoid`: proof that `boolMonoid` is not normal.
* `TauCeti.LaxDoubleFunctor.not_exists_companion_boolMonoid`: proof that `boolMonoid` does not
  preserve the identity companion.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §6, the paragraph after Example 6.4.
-/

public section

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

namespace LaxDoubleFunctor

/-- The non-normal lax double functor from the terminal pseudo double category to
`MonoidalDouble (Type 0)` picking the boolean AND monoid `(Bool, true, (&&))`. -/
@[expose] def boolMonoid :
    LaxDoubleFunctor.{0, 0, 0, 0, 0, 0, 1, 0}
      (Discrete PUnit.{1}) (MonoidalDouble.{0} (Type 0)) where
  obj _ := MonoidalDouble.star (Type 0)
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  mapLoose _ := Bool
  mapCell _ := 𝟙 (Bool : Type 0)
  mapCell_id _ := by simp [MonoidalDouble.cellId_def, Cell.cast_rfl]
  mapCell_vcomp _ _ _ _ := rfl
  mapUnit _ := TypeCat.ofHom fun (_ : PUnit) => true
  mapComp _ _ := TypeCat.ofHom fun p : Bool × Bool => p.1 && p.2
  mapUnit_naturality _ := rfl
  mapComp_naturality _ _ := by
    rw [MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def, MonoidalCategory.id_tensorHom_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  mapComp_assoc _ _ _ := by
    simp only [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl, Globular.comp_def,
      Globular.whiskerLeft_def, Globular.whiskerRight_def, MonoidalDouble.vcomp_def,
      MonoidalDouble.hcomp_def, MonoidalDouble.cellId_def, MonoidalDouble.associator_def]
    apply ConcreteCategory.ext_apply
    rintro ⟨⟨a, b⟩, c⟩
    -- `Bool ⊗ Bool` and `PUnit` reduce definitionally in `Type 0`'s cartesian monoidal structure.
    change ((a && b) && c) = (a && (b && c))
    exact Bool.and_assoc a b c
  mapUnit_left _ := by
    simp only [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl, Globular.comp_def,
      Globular.whiskerRight_def, MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def,
      MonoidalDouble.cellId_def, MonoidalDouble.leftUnitor_def]
    apply ConcreteCategory.ext_apply
    rintro ⟨p, b⟩
    -- `PUnit ⊗ Bool` and `leftUnitor` reduce definitionally in `Type 0`.
    change (true && b) = b
    simp
  mapUnit_right _ := by
    simp only [PrelaxDoubleFunctor.mapGlobular_def, Cell.cast_rfl, Globular.comp_def,
      Globular.whiskerLeft_def, MonoidalDouble.vcomp_def, MonoidalDouble.hcomp_def,
      MonoidalDouble.cellId_def, MonoidalDouble.rightUnitor_def]
    apply ConcreteCategory.ext_apply
    rintro ⟨b, p⟩
    -- `Bool ⊗ PUnit` and `rightUnitor` reduce definitionally in `Type 0`.
    change (b && true) = b
    simp

@[simp]
theorem boolMonoid_mapLoose {a b : Discrete PUnit.{1}} (m : Loose a b) :
    boolMonoid.mapLoose m = Bool := (rfl)

@[simp]
theorem boolMonoid_mapUnit (a : Discrete PUnit.{1}) :
    boolMonoid.mapUnit a = TypeCat.ofHom fun (_ : PUnit) => true := (rfl)

@[simp]
theorem boolMonoid_mapComp {a b c : Discrete PUnit.{1}} (m : Loose a b) (n : Loose b c) :
    boolMonoid.mapComp m n = TypeCat.ofHom fun p : Bool × Bool => p.1 && p.2 := (rfl)

/-- `LaxDoubleFunctor.boolMonoid` is not normal, since `fun _ : PUnit => true` is not a
bijection. -/
theorem not_isNormal_boolMonoid : ¬ boolMonoid.IsNormal := by
  intro h
  have : IsIsoCell (boolMonoid.mapUnit (Discrete.mk PUnit.unit)) :=
    IsNormal.isIsoCell_mapUnit (F := boolMonoid) (Discrete.mk PUnit.unit)
  have hinv := (IsIsoCell.toGlobularIso (boolMonoid.mapUnit (Discrete.mk PUnit.unit))).inv_hom_id
  rw [IsIsoCell.toGlobularIso_hom, MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def] at hinv
  -- `boolMonoid.mapLoose (looseId _)` is definitionally `Bool`, and `boolMonoid.mapUnit`
  -- evaluates definitionally to `true`.
  have heq := ConcreteCategory.congr_hom (C := Type 0) hinv
    (show boolMonoid.mapLoose (looseId (Discrete.mk PUnit.unit)) from false)
  change true = false at heq
  exact Bool.false_ne_true heq.symm

/-- `LaxDoubleFunctor.boolMonoid` does not preserve the companion `Companion.id` of the identity
arrow: `Bool` cannot carry a companion of `𝟙 (MonoidalDouble.star (Type 0))`. -/
theorem not_exists_companion_boolMonoid :
    ¬ ∃ C : Companion (boolMonoid.map (𝟙 (Discrete.mk PUnit.unit))),
      C.loose = boolMonoid.mapLoose (Companion.id (Discrete.mk PUnit.unit)).loose := by
  rintro ⟨C, hC⟩
  have hC' : C.loose = Bool := hC.trans (boolMonoid_mapLoose _)
  let e := C.uniqueUpToIso (Companion.id (MonoidalDouble.star (Type 0)))
  have hinv := e.hom_inv_id
  rw [MonoidalDouble.vcomp_def, MonoidalDouble.cellId_def] at hinv
  have h1 : ∀ x : C.loose, ConcreteCategory.hom (e.hom ≫ e.inv) x = x :=
    fun x => ConcreteCategory.congr_hom (C := Type 0) hinv x
  have : Subsingleton C.loose := ⟨fun x y => by
    have hxy : ConcreteCategory.hom e.hom x = ConcreteCategory.hom e.hom y := by
      have : Subsingleton (Companion.id (MonoidalDouble.star (Type 0))).loose := by
        rw [Companion.id_loose, MonoidalDouble.looseId_def]
        exact inferInstanceAs (Subsingleton PUnit)
      exact Subsingleton.elim _ _
    have hx := h1 x
    have hy := h1 y
    simp only [ConcreteCategory.comp_apply] at hx hy
    rw [← hx, ← hy]
    exact congrArg (ConcreteCategory.hom e.inv) hxy⟩
  have hsub : Subsingleton Bool := hC' ▸ inferInstance
  exact Bool.false_ne_true (Subsingleton.elim false true)

end LaxDoubleFunctor

end TauCeti
