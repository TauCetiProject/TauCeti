/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.Retracts

/-!
# Presentability in categories of ind-objects

For a category `C` with morphisms in `Type v`, the ind-object `Ind.yoneda.obj X` represented by
an object `X : C` is finitely presentable: maps out of it commute with filtered colimits indexed
by categories in `Type v`. Indeed, by the Yoneda lemma such maps are the elements at `X` of the
underlying presheaf, and both the inclusion of ind-objects into presheaves and evaluation at `X`
preserve these colimits.

Concretely (`IsFinitelyPresentable.exists_hom_of_isColimit` and
`IsFinitelyPresentable.exists_eq_of_isColimit`), every map from `Ind.yoneda.obj X` to a filtered
colimit of ind-objects factors through a stage, and two such factorizations agree at a later
stage. Dually, maps from a cofiltered limit of pro-objects to a constant pro-object factor
through a stage; this is the basis of the double-limit formula for morphisms of pro-objects.

Representable ind-objects form an `ℵ₀`-filtered generator of `Ind C`
(`CategoryTheory.Ind.isCardinalFilteredGenerator_ofObj_yoneda`), so the finitely presentable
objects of `Ind C` are precisely the retracts of representable ind-objects
(`CategoryTheory.Ind.isFinitelyPresentable_iff`). When `C` is essentially small, `Ind C` is
finitely accessible (`CategoryTheory.Ind.instIsFinitelyAccessibleCategory`).

## References

* M. Kashiwara and P. Schapira, *Categories and Sheaves*, §6.1.
* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Math. Soc.
  Lecture Note Series 189, Cambridge Univ. Press (1994), Theorem 2.26 and Remark (1), pp. 83–84.
-/

public section

universe w v u

namespace CategoryTheory

open Limits Opposite Cardinal

attribute [local instance] fact_isRegular_aleph0

namespace ObjectProperty.IsCardinalFilteredGenerator

/-- An `ℵ₀`-filtered generator determines the finitely presentable objects as its retract
closure. -/
theorem isFinitelyPresentable_iff_retractClosure {C : Type u} [Category.{v} C]
    {P : ObjectProperty C} (h : P.IsCardinalFilteredGenerator (ℵ₀ : Cardinal.{w})) (X : C) :
    IsFinitelyPresentable.{w} X ↔ P.retractClosure X :=
  (congrFun h.isPresentable_eq_retractClosure X).to_iff

end ObjectProperty.IsCardinalFilteredGenerator

variable {C : Type u} [Category.{v} C]

namespace Ind

/-- The inclusion of ind-objects into presheaves preserves filtered colimits indexed by small
categories. -/
instance : PreservesFilteredColimitsOfSize.{v, v} (Ind.inclusion C) where
  preserves_filtered_colimits _ _ _ := inferInstance

/-- A representable ind-object is finitely presentable. -/
instance (X : C) : IsFinitelyPresentable.{v} (Ind.yoneda.obj X) := by
  -- Maps out of `Ind.yoneda.obj X` are the elements at `X` of the underlying presheaf.
  let e : coyoneda.obj (op (Ind.yoneda.obj X)) ≅
      Ind.inclusion C ⋙ (evaluation Cᵒᵖ (Type v)).obj (op X) :=
    NatIso.ofComponents (fun Z ↦ Equiv.toIso
      ((Ind.inclusion.fullyFaithful.homEquiv.trans
        ((Ind.yonedaCompInclusion.app X).homCongr (Iso.refl _))).trans yonedaEquiv))
      (fun f ↦ by
        ext g
        simp [yonedaEquiv_comp])
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso e.symm⟩

/-- Representable ind-objects form an `ℵ₀`-filtered generator of `Ind C`. -/
theorem isCardinalFilteredGenerator_ofObj_yoneda :
    (ObjectProperty.ofObj (Ind.yoneda (C := C)).obj).IsCardinalFilteredGenerator
      (ℵ₀ : Cardinal.{v}) where
  le_isCardinalPresentable := by
    rintro X ⟨Y⟩
    exact inferInstanceAs (IsFinitelyPresentable.{v} (Ind.yoneda.obj Y))
  exists_colimitsOfShape X :=
    ⟨X.presentation.I, inferInstance, (isCardinalFiltered_aleph0_iff _).mpr inferInstance,
      (ObjectProperty.ColimitOfShape.colimit (X.presentation.F ⋙ Ind.yoneda)
        fun i ↦ ⟨X.presentation.F.obj i⟩).ofIso (Ind.colimitPresentationCompYoneda X)
        |>.colimitsOfShape⟩

/-- An ind-object is finitely presentable if and only if it is a retract of a representable
ind-object. -/
theorem isFinitelyPresentable_iff (X : Ind C) :
    IsFinitelyPresentable.{v} X ↔ ∃ Y : C, Nonempty (Retract X (Ind.yoneda.obj Y)) := by
  rw [(isCardinalFilteredGenerator_ofObj_yoneda (C := C)).isFinitelyPresentable_iff_retractClosure]
  constructor
  · rintro ⟨_, ⟨Y⟩, ⟨r⟩⟩
    exact ⟨Y, ⟨r⟩⟩
  · rintro ⟨Y, ⟨r⟩⟩
    exact ⟨_, ⟨Y⟩, ⟨r⟩⟩

/-- When `C` is essentially small, the class of representable ind-objects is essentially small. -/
instance instEssentiallySmallOfObjYoneda [EssentiallySmall.{v} C] :
    ObjectProperty.EssentiallySmall.{v} (ObjectProperty.ofObj (Ind.yoneda (C := C)).obj) :=
  ObjectProperty.EssentiallySmall.of_le (Q := (Ind.yoneda (C := C)).essImage) (by
    rintro _ ⟨Y⟩
    exact ⟨Y, ⟨Iso.refl _⟩⟩)

/-- The category of ind-objects of an essentially small category is finitely accessible. -/
instance instIsFinitelyAccessibleCategory [EssentiallySmall.{v} C] :
    IsFinitelyAccessibleCategory.{v} (Ind C) where
  toHasCardinalFilteredGenerator :=
    (isCardinalFilteredGenerator_ofObj_yoneda (C := C)).hasCardinalFilteredGenerator
  toHasCardinalFilteredColimits :=
    HasCardinalFilteredColimits_iff_hasFilteredColimits.mpr inferInstance

end Ind

end CategoryTheory
