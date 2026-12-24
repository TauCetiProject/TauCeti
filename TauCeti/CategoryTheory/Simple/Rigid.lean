/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Simple
public import TauCeti.CategoryTheory.Simple.Classes

/-!
# Duality on simple classes

In a rigid monoidal abelian category with additive tensor product the right dual of a simple
object is simple (`TauCeti.simple_rightDual`), so duality acts on the simple isomorphism classes:
`TauCeti.SimpleClasses.dual` sends the class of `X` to the class of `Xᘁ`. A pivotal structure makes
this action an involution (`TauCeti.SimpleClasses.dual_dual_of_pivotal`). In a finite semisimple
rigid category with simple tensor unit this action is an involution
(`TauCeti.SimpleClasses.dual_dual`, in `TauCeti/CategoryTheory/Semisimple/Rigid.lean`).

## Main declarations

* `TauCeti.SimpleClasses.dual`: the dual simple class;
* `TauCeti.SimpleClasses.dualReprIso`: its representative is isomorphic to the right dual of the
  representative;
* `TauCeti.SimpleClasses.dual_classOf` and `TauCeti.SimpleClasses.eq_dual_iff`: characterizations
  of the dual class;
* `TauCeti.SimpleClasses.hom_rightDual_eq_zero`: the unit object maps nontrivially to the right
  dual of a simple object only if its class is that of the unit.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.8
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C]

namespace SimpleClasses

/-- The **dual** of a simple class: the class of the right dual of its representative. -/
def dual (S : SimpleClasses C) : SimpleClasses C :=
  classOf S.reprᘁ

/-- The representative of the dual class is isomorphic to the right dual of the representative. -/
def dualReprIso (S : SimpleClasses C) : S.dual.repr ≅ S.reprᘁ :=
  classOfReprIso _

omit [MonoidalPreadditive C] in
/-- The dual of the class of a simple object is the class of its right dual. -/
@[simp]
theorem dual_classOf (X : C) [Simple X] : (classOf X).dual = classOf Xᘁ :=
  (classOf_eq_iff_nonempty_iso _ _).2 ⟨(classOfReprIso X).rightAdjointMate.symm⟩

omit [MonoidalPreadditive C] in
/-- A simple class is the dual of `S` exactly when its representative is isomorphic to the right
dual of the representative of `S`. -/
theorem eq_dual_iff (S T : SimpleClasses C) : T = S.dual ↔ Nonempty (T.repr ≅ S.reprᘁ) := by
  rw [eq_iff_nonempty_iso]
  exact ⟨fun ⟨e⟩ ↦ ⟨e ≪≫ dualReprIso S⟩, fun ⟨e⟩ ↦ ⟨e ≪≫ (dualReprIso S).symm⟩⟩

omit [MonoidalPreadditive C] in
/-- Right duality distinguishes simple classes: taking left mates recovers the originals. -/
theorem dual_injective : Function.Injective (dual (C := C)) := by
  intro S T h
  obtain ⟨e⟩ := (eq_dual_iff T S.dual).mp h
  -- The left dual of a right dual is the original object by `leftDual_rightDual`.
  exact (eq_iff_nonempty_iso _ _).mpr ⟨(e.symm ≪≫ S.dualReprIso).leftAdjointMate⟩

omit [MonoidalPreadditive C] in
/-- In a pivotal category, taking the dual twice preserves each simple class. -/
@[simp] theorem dual_dual_of_pivotal [PivotalCategory C] (S : SimpleClasses C) :
    S.dual.dual = S := by
  rw [eq_comm, eq_dual_iff, nonempty_iso_rightDual_comm]
  exact ⟨S.dualReprIso⟩

/-- There are no nonzero morphisms from a simple unit object to the right dual of a simple object
whose class is not that of the unit: by Frobenius reciprocity they correspond to morphisms from the
object to the unit, which vanish by Schur's lemma. -/
theorem hom_rightDual_eq_zero [Simple (𝟙_ C)] {X : C} [Simple X] (hX : classOf X ≠ classOf (𝟙_ C))
    (f : 𝟙_ C ⟶ Xᘁ) : f = 0 := by
  have hg : (ExactPairing.homUnitEquiv X Xᘁ).symm f = 0 := by
    by_contra h
    exact hX (classOf_eq_iff_exists_ne_zero.2 ⟨_, h⟩)
  rw [← (ExactPairing.homUnitEquiv X Xᘁ).apply_symm_apply f, hg,
    ExactPairing.homUnitEquiv_apply, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
    Limits.comp_zero]

end SimpleClasses

end TauCeti
