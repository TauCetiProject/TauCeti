/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import TauCeti.CategoryTheory.Pi.Basic
public import TauCeti.CategoryTheory.Products.Basic

/-!
# Epimorphisms, limits and colimits in indexed product categories

The evaluation functor `Pi.eval C i : (∀ j, C j) ⥤ C i` is a composite of equivalences and
`Prod.fst` (`CategoryTheory.Pi.evalIso`). Consequently, each `Pi.eval C i` preserves epimorphisms,
limits and colimits of arbitrary size without universe restrictions on the index type or diagram
category (complementing `Mathlib.CategoryTheory.Limits.Pi`), the evaluation functors are jointly
faithful (`CategoryTheory.Pi.jointlyFaithful_eval`), and epimorphisms in `∀ i, C i` are
characterized componentwise (`CategoryTheory.Pi.epi_iff`). The evaluation functors also jointly
reflect limits and colimits without universe restrictions
(`CategoryTheory.Limits.Cone.isLimitOfPiEval`, `CategoryTheory.Limits.Cocone.isColimitOfPiEval`).
So a diagram in `∀ i, C i` has a colimit when
all its components do (`CategoryTheory.Pi.hasColimit_of_forall_hasColimit_comp_eval`). A functor
into `∀ i, C i` preserves the limits and colimits that all its components preserve
(`CategoryTheory.Functor.preservesLimitsOfShape_pi'`,
`CategoryTheory.Functor.preservesColimitsOfShape_pi'`). The same holds for a product of functors
(`CategoryTheory.Functor.preservesLimitsOfShape_pi`,
`CategoryTheory.Functor.preservesColimitsOfShape_pi`).
-/

public section

universe w v v' u u'

namespace CategoryTheory

open Limits

namespace Pi

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]

variable (C) in
/-- The evaluation functors out of an indexed product of categories are jointly faithful. -/
theorem jointlyFaithful_eval : JointlyFaithful (Pi.eval C) :=
  ⟨fun h ↦ funext h⟩

/-- Every evaluation functor `Pi.eval C i : (∀ i, C i) ⥤ C i` preserves epimorphisms. -/
instance preservesEpimorphisms_eval (i : I) : (Pi.eval C i).PreservesEpimorphisms :=
  Functor.PreservesEpimorphisms.of_iso (evalIso i)

/-- A morphism in an indexed product of categories is an epimorphism if and only if each of its
components is an epimorphism. -/
theorem epi_iff {X Y : ∀ i, C i} (f : X ⟶ Y) : Epi f ↔ ∀ i, Epi (f i) :=
  (jointlyFaithful_eval C).jointlyReflectEpimorphisms.epi_iff f

/-- Every evaluation functor `Pi.eval C i : (∀ i, C i) ⥤ C i` preserves limits of any size, with
no assumption that limits exist in the other factors. -/
instance preservesLimitsOfSize_eval (i : I) : PreservesLimitsOfSize.{v', u'} (Pi.eval C i) :=
  preservesLimits_of_natIso (evalIso i)

/-- Every evaluation functor `Pi.eval C i : (∀ i, C i) ⥤ C i` preserves colimits of any size, with
no assumption that colimits exist in the other factors. -/
instance preservesColimitsOfSize_eval (i : I) : PreservesColimitsOfSize.{v', u'} (Pi.eval C i) :=
  preservesColimits_of_natIso (evalIso i)

end Pi

/-- The evaluation functors `Pi.eval C i` jointly reflect colimits: a cocone in an indexed product
of categories is a colimit as soon as each of its components is.

This follows Mathlib's `CategoryTheory.pi.coconeOfCoconeEvalIsColimit`, which assembles a colimit
cocone from a family of colimit cocones and puts the index type, the diagram category and the
morphisms in one universe. Here these universes are independent, and the hypothesis is about the
components `(Pi.eval C i).mapCocone c` of a given cocone `c`. -/
def Limits.Cocone.isColimitOfPiEval {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    {J : Type*} [Category* J] {F : J ⥤ ∀ i, C i} (c : Cocone F)
    (t : ∀ i, IsColimit ((Pi.eval C i).mapCocone c)) : IsColimit c where
  desc s i := (t i).desc ((Pi.eval C i).mapCocone s)
  fac s j := funext fun i ↦ (t i).fac ((Pi.eval C i).mapCocone s) j
  uniq s m w := funext fun i ↦
    (t i).uniq ((Pi.eval C i).mapCocone s) (m i) fun j ↦ congrFun (w j) i

/-- **Pointwise recognition of limits in product categories**: a cone in an indexed product
of categories is a limit as soon as each of its components is.

This is the dual of `Limits.Cocone.isColimitOfPiEval` and the universe-unrestricted version of
Mathlib's `CategoryTheory.pi.coneOfConeEvalIsLimit`. -/
def Limits.Cone.isLimitOfPiEval {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    {J : Type*} [Category* J] {F : J ⥤ ∀ i, C i} (c : Cone F)
    (t : ∀ i, IsLimit ((Pi.eval C i).mapCone c)) : IsLimit c where
  lift s i := (t i).lift ((Pi.eval C i).mapCone s)
  fac s j := funext fun i ↦ (t i).fac ((Pi.eval C i).mapCone s) j
  uniq s m w := funext fun i ↦
    (t i).uniq ((Pi.eval C i).mapCone s) (m i) fun j ↦ congrFun (w j) i

namespace Pi

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
variable {J : Type*} [Category* J] {F : J ⥤ ∀ i, C i}

/-- Assemble componentwise cocones into a cocone in a product category. This is
`CategoryTheory.pi.coconeOfCoconeCompEval` from `Mathlib.CategoryTheory.Limits.Pi`, with the family
index and the diagram shape in independent universes. -/
@[expose] def coconeOfCoconeCompEval (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) : Cocone F where
  pt i := (c i).pt
  ι :=
    { app := fun j i => (c i).ι.app j
      naturality := fun j j' f => by
        funext i
        exact (c i).ι.naturality f }

@[simp] lemma coconeOfCoconeCompEval_pt (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) (i : I) :
    (coconeOfCoconeCompEval c).pt i = (c i).pt := rfl

@[simp] lemma coconeOfCoconeCompEval_ι_app (c : ∀ i, Cocone (F ⋙ Pi.eval C i)) (j : J) (i : I) :
    (coconeOfCoconeCompEval c).ι.app j i = (c i).ι.app j := rfl

/-- The cocone assembled from colimit cocones of all components is a colimit cocone. -/
def isColimitCoconeOfCoconeCompEval {c : ∀ i, Cocone (F ⋙ Pi.eval C i)}
    (hc : ∀ i, IsColimit (c i)) : IsColimit (coconeOfCoconeCompEval c) :=
  -- The component at `i` of the assembled cocone is by definition `c i`.
  (coconeOfCoconeCompEval c).isColimitOfPiEval hc

/-- A diagram in a product category has a colimit if each of its components does; the colimit is
computed componentwise, see `CategoryTheory.Limits.Cocone.isColimitOfPiEval`. This is
`CategoryTheory.pi.hasColimit_of_hasColimit_comp_eval` from `Mathlib.CategoryTheory.Limits.Pi`, with
the family index and the diagram shape in independent universes. -/
theorem hasColimit_of_forall_hasColimit_comp_eval [∀ i, HasColimit (F ⋙ Pi.eval C i)] :
    HasColimit F :=
  HasColimit.mk
    { cocone := coconeOfCoconeCompEval fun _ => colimit.cocone _
      isColimit := isColimitCoconeOfCoconeCompEval fun _ => colimit.isColimit _ }

/-- A product of categories with colimits of shape `J` has such colimits. -/
instance hasColimitsOfShape {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    (J : Type*) [Category* J] [∀ i, HasColimitsOfShape J (C i)] :
    HasColimitsOfShape J (∀ i, C i) :=
  ⟨fun _ => hasColimit_of_forall_hasColimit_comp_eval⟩

end Pi

/-- A functor into a product category preserves limits of a given shape when every component
does. -/
instance Functor.preservesLimitsOfShape_pi' {I : Type w} {C : I → Type u}
    [∀ i, Category.{v} (C i)] {A : Type*} [Category* A] (F : ∀ i, A ⥤ C i)
    (J : Type*) [Category* J] [∀ i, PreservesLimitsOfShape J (F i)] :
    PreservesLimitsOfShape J (Functor.pi' F) := by
  refine ⟨fun {D} => ⟨fun {c} hc => ?_⟩⟩
  -- By definition of `Functor.pi'`, component `i` of `(Functor.pi' F).mapCone c` is
  -- `(F i).mapCone c`.
  exact ⟨((Functor.pi' F).mapCone c).isLimitOfPiEval fun i => isLimitOfPreserves (F i) hc⟩

/-- A functor into a product category preserves colimits of a given shape when every component
does. -/
instance Functor.preservesColimitsOfShape_pi' {I : Type w} {C : I → Type u}
    [∀ i, Category.{v} (C i)] {A : Type*} [Category* A] (F : ∀ i, A ⥤ C i)
    (J : Type*) [Category* J] [∀ i, PreservesColimitsOfShape J (F i)] :
    PreservesColimitsOfShape J (Functor.pi' F) := by
  refine ⟨fun {D} => ⟨fun {c} hc => ?_⟩⟩
  -- By definition of `Functor.pi'`, component `i` of `(Functor.pi' F).mapCocone c` is
  -- `(F i).mapCocone c`.
  exact ⟨((Functor.pi' F).mapCocone c).isColimitOfPiEval fun i => isColimitOfPreserves (F i) hc⟩

/-- A product of functors that preserve limits of a given shape preserves them as well. -/
instance Functor.preservesLimitsOfShape_pi {I : Type w} {C : I → Type u} {D : I → Type u'}
    [∀ i, Category.{v} (C i)] [∀ i, Category.{v'} (D i)] (F : ∀ i, C i ⥤ D i)
    (J : Type*) [Category* J] [∀ i, PreservesLimitsOfShape J (F i)] :
    PreservesLimitsOfShape J (Functor.pi F) :=
  -- By definition `Functor.pi F` is the functor with components `Pi.eval C i ⋙ F i`.
  inferInstanceAs (PreservesLimitsOfShape J (Functor.pi' fun i => Pi.eval C i ⋙ F i))

/-- A product of functors that preserve colimits of a given shape preserves them as well. -/
instance Functor.preservesColimitsOfShape_pi {I : Type w} {C : I → Type u} {D : I → Type u'}
    [∀ i, Category.{v} (C i)] [∀ i, Category.{v'} (D i)] (F : ∀ i, C i ⥤ D i)
    (J : Type*) [Category* J] [∀ i, PreservesColimitsOfShape J (F i)] :
    PreservesColimitsOfShape J (Functor.pi F) :=
  -- By definition `Functor.pi F` is the functor with components `Pi.eval C i ⋙ F i`.
  inferInstanceAs (PreservesColimitsOfShape J (Functor.pi' fun i => Pi.eval C i ⋙ F i))

end CategoryTheory
