/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Closed monoidal structures on coreflective monoidal subcategories

Let `i : D ⥤ C` be a fully faithful strong monoidal functor with a right adjoint `r`. If tensoring
on the left with `i.obj X` has a right adjoint in `C`, then tensoring on the left with `X` has a
right adjoint in `D`: it sends `Y` to `r.obj ((ihom (i.obj X)).obj (i.obj Y))`. In particular `D`
is closed monoidal if `C` is. The subcategory need not be closed under the internal Homs of `C`,
in contrast to `CategoryTheory.ObjectProperty.fullMonoidalClosedSubcategory`.

The construction parallels `CategoryTheory.Monoidal.Reflective.monoidalClosed` in
`Mathlib.CategoryTheory.Monoidal.Braided.Reflection`, which treats reflective subcategories with a
strong monoidal reflector.

This is how the internal Hom of lisse sheaves is defined: it is the coreflection of the internal
Hom of solid sheaves.

## Main definitions

* `CategoryTheory.Adjunction.tensorLeftAdjunctionOfCoreflective`: for `i ⊣ r` with `i` fully
  faithful and strong monoidal, and `i.obj X` closed, the adjunction
  `tensorLeft X ⊣ i ⋙ ihom (i.obj X) ⋙ r`.
* `CategoryTheory.Adjunction.monoidalClosedOfCoreflective`: under the same hypotheses on `i ⊣ r`,
  the closed monoidal structure on `D` when `C` is closed monoidal.

## Main results

* `CategoryTheory.Adjunction.map_tensorLeftAdjunctionOfCoreflective_counit_app` and
  `CategoryTheory.Adjunction.tensorLeftAdjunctionOfCoreflective_unit_app`: the evaluation and
  the coevaluation in terms of those of `C`, under the hypotheses of
  `tensorLeftAdjunctionOfCoreflective`.
* `CategoryTheory.Adjunction.map_ihom_ev_app_monoidalClosedOfCoreflective` and
  `CategoryTheory.Adjunction.ihom_coev_app_monoidalClosedOfCoreflective`: the same formulas for
  `ihom.ev` and `ihom.coev` of the closed structure `monoidalClosedOfCoreflective`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VII.6](https://arxiv.org/abs/2102.13459)
-/

public section

namespace CategoryTheory.Adjunction

open MonoidalCategory CategoryTheory.Functor

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {i : D ⥤ C} [i.Monoidal] [i.Full] [i.Faithful] {r : C ⥤ D} (adj : i ⊣ r)

section Closed

variable (X : D) [Closed (i.obj X)]

/-- Let `i ⊣ r` with `i` fully faithful and strong monoidal, and let `i.obj X` be closed. Then
tensoring on the left with `X` is left adjoint to the coreflection `i ⋙ ihom (i.obj X) ⋙ r` of the
ambient internal Hom. -/
noncomputable def tensorLeftAdjunctionOfCoreflective : tensorLeft X ⊣ i ⋙ ihom (i.obj X) ⋙ r :=
  (adj.comp (ihom.adjunction (i.obj X))).restrictFullyFaithful (.id D) (.ofFullyFaithful i)
    (Functor.leftUnitor _ ≪≫ Monoidal.commTensorLeft i X) (Functor.rightUnitor _).symm

/-- The image under `i` of the counit of `tensorLeftAdjunctionOfCoreflective` is the counit of
`i ⊣ r` followed by the evaluation of `C`. -/
@[simp]
theorem map_tensorLeftAdjunctionOfCoreflective_counit_app (Y : D) :
    i.map ((adj.tensorLeftAdjunctionOfCoreflective X).counit.app Y) =
      OplaxMonoidal.δ i X (r.obj ((ihom (i.obj X)).obj (i.obj Y))) ≫
        i.obj X ◁ adj.counit.app ((ihom (i.obj X)).obj (i.obj Y)) ≫
          (ihom.ev (i.obj X)).app (i.obj Y) := by
  simp [tensorLeftAdjunctionOfCoreflective]

/-- The unit of `tensorLeftAdjunctionOfCoreflective` is the unit of `i ⊣ r` followed by the
coreflection of the coevaluation of `C`. -/
theorem tensorLeftAdjunctionOfCoreflective_unit_app (Y : D) :
    (adj.tensorLeftAdjunctionOfCoreflective X).unit.app Y =
      adj.unit.app Y ≫ r.map ((ihom.coev (i.obj X)).app (i.obj Y) ≫
        (ihom (i.obj X)).map (LaxMonoidal.μ i X Y)) := by
  rw [← Functor.id_map ((adj.tensorLeftAdjunctionOfCoreflective X).unit.app Y),
    tensorLeftAdjunctionOfCoreflective, map_restrictFullyFaithful_unit_app]
  simp

end Closed

/-- Let `i ⊣ r` with `i : D ⥤ C` fully faithful and strong monoidal, and let `C` be closed monoidal.
Then `D` is closed monoidal, and its internal Hom is the coreflection of the internal Hom of `C`. -/
-- The body is exposed so that `ihom X` and its adjunction unfold to
-- `tensorLeftAdjunctionOfCoreflective`.
@[expose, implicit_reducible]
noncomputable def monoidalClosedOfCoreflective [MonoidalClosed C] : MonoidalClosed D where
  closed X :=
    { rightAdj := i ⋙ ihom (i.obj X) ⋙ r
      adj := adj.tensorLeftAdjunctionOfCoreflective X }

section MonoidalClosed

variable [MonoidalClosed C]

/-- The internal Hom functor of `monoidalClosedOfCoreflective` is the coreflection of that of
`C`. -/
theorem ihom_monoidalClosedOfCoreflective (X : D) :
    letI := adj.monoidalClosedOfCoreflective
    ihom X = i ⋙ ihom (i.obj X) ⋙ r := (rfl)

/-- The tensor-Hom adjunction of `monoidalClosedOfCoreflective` is
`tensorLeftAdjunctionOfCoreflective`. -/
theorem ihom_adjunction_monoidalClosedOfCoreflective (X : D) :
    letI := adj.monoidalClosedOfCoreflective
    ihom.adjunction X = adj.tensorLeftAdjunctionOfCoreflective X := (rfl)

/-- The image under `i` of the evaluation of `monoidalClosedOfCoreflective` is the counit of `i ⊣ r`
followed by the evaluation of `C`. -/
@[simp]
theorem map_ihom_ev_app_monoidalClosedOfCoreflective (X Y : D) :
    letI := adj.monoidalClosedOfCoreflective
    i.map ((ihom.ev X).app Y) =
      OplaxMonoidal.δ i X (r.obj ((ihom (i.obj X)).obj (i.obj Y))) ≫
        i.obj X ◁ adj.counit.app ((ihom (i.obj X)).obj (i.obj Y)) ≫
          (ihom.ev (i.obj X)).app (i.obj Y) :=
  adj.map_tensorLeftAdjunctionOfCoreflective_counit_app X Y

/-- The coevaluation of `monoidalClosedOfCoreflective` is the unit of `i ⊣ r` followed by the
coreflection of the coevaluation of `C`. -/
theorem ihom_coev_app_monoidalClosedOfCoreflective (X Y : D) :
    letI := adj.monoidalClosedOfCoreflective
    (ihom.coev X).app Y =
      adj.unit.app Y ≫ r.map ((ihom.coev (i.obj X)).app (i.obj Y) ≫
        (ihom (i.obj X)).map (LaxMonoidal.μ i X Y)) :=
  adj.tensorLeftAdjunctionOfCoreflective_unit_app X Y

end MonoidalClosed

end CategoryTheory.Adjunction
